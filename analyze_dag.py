#!/usr/bin/env python3
"""
Stream-analyze the full 175,187-module Lean 4 dependency DAG directly from lean.tar.gz
to estimate parallelism, critical path, per-module memory/import-closure distribution,
multi-machine sharding efficiency, and cheapest GCP Spot execution strategy.
"""
import tarfile
import re
import time
import heapq
from collections import defaultdict, Counter, deque
from pathlib import Path

TAR_PATH = str(Path(__file__).resolve().parent / "lean.tar.gz")
IMPORT_RE = re.compile(rb"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.'-]+)", re.MULTILINE)

t0 = time.time()
print(f"Streaming {TAR_PATH} ...")

modules = {}       # mod_name -> idx
idx_to_mod = []
mod_bytes = []
mod_lines = []
raw_imports = []   # list of list of raw import strings
mathlib_imports_cnt = []

with tarfile.open(TAR_PATH, "r:gz") as tf:
    for m in tf:
        if not m.isfile():
            continue
        name = m.name
        if not name.endswith(".lean"):
            continue
        # Expect lean/src/...
        if "/src/" in name:
            rel = name.split("/src/", 1)[1]
        elif name.startswith("src/"):
            rel = name[4:]
        else:
            continue
        mod = rel[:-5].replace("/", ".")
        f = tf.extractfile(m)
        data = f.read()
        idx = len(idx_to_mod)
        modules[mod] = idx
        idx_to_mod.append(mod)
        mod_bytes.append(len(data))
        mod_lines.append(data.count(b"\n") + (1 if data and not data.endswith(b"\n") else 0))
        # Parse imports (stop scanning after first non-import/non-blank/non-comment-ish section? Lean imports are at top)
        # Scan first 64KB or full file (imports are near top; scanning full file with compiled regex is fast, or header)
        # Actually scanning up to first 16KB is plenty unless huge import list; let's scan full bytes if <64KB else first 64KB
        # Wait: let's just scan lines from top until a line doesn't start with import/blank/comment/module/prelude/--
        imps = []
        ext_cnt = 0
        for line in data.splitlines():
            s = line.strip()
            if not s or s.startswith(b"--"):
                continue
            if s.startswith(b"import ") or s.startswith(b"public import ") or s.startswith(b"private import "):
                toks = s.split()
                imp_name = toks[-1].decode("utf-8", "replace")
                imps.append(imp_name)
            elif s.startswith(b"module") or s.startswith(b"prelude") or s.startswith(b"/-"):
                continue
            else:
                break
        raw_imports.append(imps)

n = len(idx_to_mod)
t1 = time.time()
print(f"Parsed {n:,} .lean modules ({sum(mod_lines):,} lines, {sum(mod_bytes)/1e6:.1f} MB) in {t1-t0:.1f}s")

# Build internal DAG: edge dep -> u (u imports dep)
deps = [[] for _ in range(n)]      # u -> list of internal deps
rdeps = [[] for _ in range(n)]     # dep -> list of users
in_deg = [0] * n
ext_imp_counts = [0] * n
total_edges = 0

for u, imps in enumerate(raw_imports):
    seen = set()
    for imp in imps:
        v = modules.get(imp)
        if v is not None and v != u and v not in seen:
            seen.add(v)
            deps[u].append(v)
            rdeps[v].append(u)
            in_deg[u] += 1
            total_edges += 1
        elif v is None:
            ext_imp_counts[u] += 1

del raw_imports
print(f"Internal DAG edges: {total_edges:,} (avg {total_edges/n:.2f} direct internal imports/file)")

# Check reachability from Main
main_idx = modules.get("Main")
reachable = [False] * n
if main_idx is not None:
    q = deque([main_idx])
    reachable[main_idx] = True
    while q:
        u = q.popleft()
        for v in deps[u]:
            if not reachable[v]:
                reachable[v] = True
                q.append(v)
    reach_cnt = sum(reachable)
    print(f"Reachable from Main: {reach_cnt:,} / {n:,} ({reach_cnt/n*100:.2f}%)")

# Topological sort + levels + critical path (unweighted and weighted by lines/bytes)
indeg_tmp = in_deg[:]
q = deque([i for i in range(n) if indeg_tmp[i] == 0])
topo = []
level = [0] * n
cp_lines = [0] * n
cp_bytes = [0] * n
cp_parent = [-1] * n

while q:
    u = q.popleft()
    topo.append(u)
    best_lvl = 0
    best_l = 0
    best_b = 0
    best_p = -1
    for v in deps[u]:
        if level[v] + 1 > best_lvl:
            best_lvl = level[v] + 1
        if cp_lines[v] > best_l:
            best_l = cp_lines[v]
            best_p = v
        if cp_bytes[v] > best_b:
            best_b = cp_bytes[v]
    level[u] = best_lvl
    cp_lines[u] = best_l + mod_lines[u]
    cp_bytes[u] = best_b + mod_bytes[u]
    cp_parent[u] = best_p
    for w in rdeps[u]:
        indeg_tmp[w] -= 1
        if indeg_tmp[w] == 0:
            q.append(w)

assert len(topo) == n, f"Cycle detected! topo={len(topo)} != {n}"
max_lvl = max(level)
tot_lines = sum(mod_lines)
tot_bytes = sum(mod_bytes)
max_cp_lines = max(cp_lines)
max_cp_bytes = max(cp_bytes)

print("\n=== CRITICAL PATH & PARALLELISM UPPER BOUNDS ===")
print(f"Max DAG depth (longest dependency chain in files): {max_lvl + 1} levels (0..{max_lvl})")
print(f"Total lines (T_1 proxy):         {tot_lines:,}")
print(f"Critical-path lines (T_inf):     {max_cp_lines:,}  => Theoretical max speedup (lines): {tot_lines/max_cp_lines:.1f}x")
print(f"Critical-path bytes (T_inf):     {max_cp_bytes:,} / {tot_bytes:,} => Theoretical max speedup (bytes): {tot_bytes/max_cp_bytes:.1f}x")

# Level width stats
lvl_counts = Counter(level)
lvl_lines = defaultdict(int)
for u in range(n):
    lvl_lines[level[u]] += mod_lines[u]

widths = [lvl_counts[l] for l in range(max_lvl + 1)]
print(f"Level width: max={max(widths):,} (at lvl {widths.index(max(widths))}), "
      f"median={sorted(widths)[len(widths)//2]:,}, mean={sum(widths)/len(widths):.1f}")
print("Top 10 widest levels:")
for l, c in sorted(lvl_counts.items(), key=lambda x: -x[1])[:10]:
    print(f"  level {l:4d}: {c:6,} files, {lvl_lines[l]:9,} lines")

# Tail analysis: levels with < 90 files
narrow_lvls = [l for l in range(max_lvl + 1) if lvl_counts[l] < 90]
narrow_lines = sum(lvl_lines[l] for l in narrow_lvls)
narrow_files = sum(lvl_counts[l] for l in narrow_lvls)
print(f"Levels with <90 files: {len(narrow_lvls)} / {max_lvl+1} levels ({narrow_files:,} files, {narrow_lines/tot_lines*100:.2f}% of lines)")

# Exact transitive closure count |ancestors(u)| using reference-counted bitsets!
print("\nComputing exact transitive import closure sizes for all 175,187 modules...")
t2 = time.time()
rem_users = [len(rdeps[u]) for u in range(n)]
bitsets = {}
trans_cnt = [0] * n
peak_live = 0

for u in topo:
    bs = 1 << u
    for v in deps[u]:
        bs |= bitsets[v]
        rem_users[v] -= 1
        if rem_users[v] == 0:
            del bitsets[v]
    trans_cnt[u] = bs.bit_count() - 1  # excluding self
    if rem_users[u] > 0:
        bitsets[u] = bs
        if len(bitsets) > peak_live:
            peak_live = len(bitsets)

bitsets.clear()
t3 = time.time()
print(f"Transitive closure computed in {t3-t2:.1f}s (peak live bitsets: {peak_live:,})")

sorted_tc = sorted(trans_cnt)
def pct(arr, p):
    return arr[min(len(arr)-1, int(len(arr)*p/100))]

print("\n=== TRANSITIVE IMPORT CLOSURE DISTRIBUTION (Memory Proxy!) ===")
for p in [10, 25, 50, 75, 85, 90, 95, 98, 99, 99.5, 99.9, 100]:
    print(f"  p{p:<4}: {pct(sorted_tc, p):7,} transitive internal modules")

# Bucket work (files & lines) by transitive closure size
buckets = [100, 500, 1000, 2000, 5000, 10000, 25000, 50000, 100000, 200000]
print("\nCumulative work by transitive-import ceiling:")
for b in buckets:
    fc = sum(1 for u in range(n) if trans_cnt[u] <= b)
    lc = sum(mod_lines[u] for u in range(n) if trans_cnt[u] <= b)
    print(f"  <= {b:7,} imports: {fc:7,} files ({fc/n*100:5.1f}%), {lc:10,} lines ({lc/tot_lines*100:5.1f}%)")

# Top-level library breakdown & inter-library edges
lib_of = [m.split(".")[0] for m in idx_to_mod]
sublib_of = [".".join(m.split(".")[:2]) for m in idx_to_mod]
lib_files = Counter(lib_of)
lib_lines = defaultdict(int)
lib_max_tc = defaultdict(int)
lib_med_tc = defaultdict(list)
lib_edges = Counter()

for u in range(n):
    lu = lib_of[u]
    lib_lines[lu] += mod_lines[u]
    lib_med_tc[lu].append(trans_cnt[u])
    if trans_cnt[u] > lib_max_tc[lu]:
        lib_max_tc[lu] = trans_cnt[u]
    for v in deps[u]:
        lv = lib_of[v]
        if lu != lv:
            lib_edges[(lv, lu)] += 1

print("\n=== LIBRARY STATS (with transitive import closure) ===")
for lib, cnt in lib_files.most_common():
    arr = sorted(lib_med_tc[lib])
    med = arr[len(arr)//2]
    p90 = arr[int(len(arr)*0.9)]
    print(f"  {lib:20s}: {cnt:7,} files | {lib_lines[lib]:10,} lines ({lib_lines[lib]/tot_lines*100:5.1f}%) | tc med={med:6,} p90={p90:6,} max={lib_max_tc[lib]:7,}")

print("\n=== INTER-LIBRARY DEPENDENCY EDGES (dep -> user) ===")
for (lv, lu), c in lib_edges.most_common(25):
    print(f"  {lv:20s} -> {lu:20s}: {c:7,} edges")

# Bottom-level priority (critical-path length to sink) for list-scheduling simulation
b_level = [0] * n
for u in reversed(topo):
    mx = 0
    for w in rdeps[u]:
        if b_level[w] > mx:
            mx = b_level[w]
    b_level[u] = mx + mod_lines[u]

# Simulate list scheduling at P cores with realistic per-file cost model:
# cost(u) = base_startup + k * lines(u) + m * trans_cnt(u)
# Calibrate total single-core work to 400 core-hours (Deicyde 48 cores * ~8.3h = ~400 core-hours)
# Model A: pure lines + startup (1.0s startup + proportional to lines)
# Model B: startup (0.8s) + lines + olean-load proportional to trans_cnt
def simulate(P, costs):
    # Event-driven list scheduler using critical-path priority (b_level_cost)
    b_cost = [0.0] * n
    for u in reversed(topo):
        mx = 0.0
        for w in rdeps[u]:
            if b_cost[w] > mx:
                mx = b_cost[w]
        b_cost[u] = mx + costs[u]
    rem = in_deg[:]
    ready = []
    for u in range(n):
        if rem[u] == 0:
            heapq.heappush(ready, (-b_cost[u], u))
    running = []  # (finish_time, u)
    now = 0.0
    busy_time = 0.0
    while ready or running:
        while ready and len(running) < P:
            _, u = heapq.heappop(ready)
            c = costs[u]
            busy_time += c
            heapq.heappush(running, (now + c, u))
        if not running:
            break
        now, u = heapq.heappop(running)
        for w in rdeps[u]:
            rem[w] -= 1
            if rem[w] == 0:
                heapq.heappush(ready, (-b_cost[w], w))
    return now, busy_time / (now * P)

# Calibrate Model B to 400 core-hours (1,440,000 core-seconds)
raw_costs = [0.5 + 0.04 * mod_lines[u] + 0.00015 * trans_cnt[u] for u in range(n)]
scale = (400.0 * 3600.0) / sum(raw_costs)
costs = [c * scale for c in raw_costs]
# Also compute critical path under calibrated costs
cp_cost = [0.0] * n
for u in topo:
    mx = 0.0
    for v in deps[u]:
        if cp_cost[v] > mx:
            mx = cp_cost[v]
    cp_cost[u] = mx + costs[u]
t_inf_sec = max(cp_cost)

print("\n=== PARALLEL SCALING SIMULATION (Calibrated to 400 core-hours total work) ===")
print(f"Estimated critical path lower bound T_inf: {t_inf_sec/3600:.2f} hours ({t_inf_sec/60:.1f} min) => Max speedup ~{400*3600/t_inf_sec:.1f}x")
for P in [16, 32, 48, 60, 90, 128, 150, 180, 192, 360, 512]:
    wall_s, util = simulate(P, costs)
    print(f"  P={P:3d} cores -> wall={wall_s/3600:5.2f}h ({wall_s/60:5.0f}m) | CPU util={util*100:5.1f}% | speedup={400*3600/wall_s:5.1f}x")

# Analyze 2nd-level sublibraries in Development and GroundTheory for independent sharding!
sub_files = Counter(sublib_of)
sub_lines = defaultdict(int)
for u in range(n):
    sub_lines[sublib_of[u]] += mod_lines[u]

print("\n=== TOP 20 SECOND-LEVEL SUBMODULES BY LINES ===")
for sl, l in sorted(sub_lines.items(), key=lambda x: -x[1])[:20]:
    print(f"  {sl:45s}: {sub_files[sl]:6,} files | {l:9,} lines ({l/tot_lines*100:4.1f}%)")
