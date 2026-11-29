#!/usr/bin/env python3
"""Verify GRH_Lean4_Correspondence.md against the pinned lsernau/grh-lean commit.

Read-only verification against ``<commit>:grh/src`` via ``git archive`` (in-memory
``tarfile``) and ``git rev-parse``. Checks:
  (1) Pinned commit & expected file inventory (803 = 495 Lib + 308 Core).
  (2) Backticked ``src/...`` file paths, directory tokens, and brace globs.
  (3) Lean declaration identifier existence and table row file attribution.
  (4) 308/308 core ``.lean`` file coverage.
"""

from __future__ import annotations

import argparse
import io
import json
import pathlib
import re
import subprocess
import sys
import tarfile
import unicodedata
from collections import defaultdict
from dataclasses import dataclass, field

DEFAULT_LEAN_REPO = "/Users/yy/grh-lean-compact"
DEFAULT_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"
DEFAULT_CORRESPONDENCE = "/Users/yy/riemann-hypothesis/GRH_Lean4_Correspondence.md"

EXPECTED_TOTAL_FILES = 803
EXPECTED_LIB_FILES = 495
EXPECTED_NEW_FILES = 306
EXPECTED_TOP_CORE_FILES = ("src/Statements.lean", "src/Main.lean")
EXPECTED_CORE_FILES = EXPECTED_NEW_FILES + len(EXPECTED_TOP_CORE_FILES)

DECL_KEYWORDS = {
    "def",
    "theorem",
    "lemma",
    "structure",
    "class",
    "inductive",
    "abbrev",
    "opaque",
    "axiom",
    "instance",
}
MODIFIERS = {
    "private",
    "protected",
    "noncomputable",
    "unsafe",
    "partial",
    "scoped",
    "local",
}

# Lean core / Mathlib / tactic / type-argument tokens that are not declared inside grh/src.
MATHLIB_OR_CORE_TOKENS = {
    "Mathlib",
    "propext",
    "Classical.choice",
    "Quot.sound",
    "RiemannHypothesis",
    "completedRiemannZeta_one_sub",
    "Polynomial.cyclotomic",
    "Nat.ordCompl",
    "ordCompl",
    "rootDiscr",
    "IsEmpty",
    "Fin",
    "Nat",
    "Polynomial",
    "Real",
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "extern",
    "unsafe",
    "simp",
    "let",
    "re",
    "ne'",
}

# Non-identifier backtick tokens in prose / logs / documentation.
NON_DECL_PROSE_TOKENS = {
    "OK",
    "compare",
    "comparator",
    "nanoda",
    "con-leche",
    "LICENSE",
    "CONTENTS.md",
    "GUIDE.md",
    "INDEX.md",
    "REFERENCES.md",
}


@dataclass
class LeanIndex:
    files: dict[str, str] = field(default_factory=dict)
    dirs: set[str] = field(default_factory=set)
    file_full_decls: dict[str, set[str]] = field(default_factory=lambda: defaultdict(set))
    file_suffix_decls: dict[str, set[str]] = field(default_factory=lambda: defaultdict(set))
    decl_to_files: dict[str, set[str]] = field(default_factory=lambda: defaultdict(set))
    module_names: set[str] = field(default_factory=set)
    lib_short_names: set[str] = field(default_factory=set)
    file_basenames: set[str] = field(default_factory=set)


def is_id_start(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def is_id_cont(ch: str) -> bool:
    if ch in "_'" or ch.isalnum():
        return True
    return unicodedata.category(ch) in ("No", "Lm", "Mn", "Mc")


def read_qual_ident(text: str, pos: int = 0) -> tuple[str | None, int]:
    parts: list[str] = []
    n = len(text)
    i = pos
    while i < n:
        if text[i] == "«":
            end = text.find("»", i + 1)
            if end == -1:
                break
            parts.append(text[i + 1 : end])
            i = end + 1
        elif is_id_start(text[i]):
            j = i + 1
            while j < n and is_id_cont(text[j]):
                j += 1
            parts.append(text[i:j])
            i = j
        else:
            break
        if i + 1 < n and text[i] == "." and (text[i + 1] == "«" or is_id_start(text[i + 1])):
            i += 1
            continue
        break
    return (".".join(parts), i) if parts else (None, pos)


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean line/nested-block comments and string literals while keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def _add_decl(index: LeanIndex, path: str, fq: str) -> None:
    index.file_full_decls[path].add(fq)
    parts = fq.split(".")
    for k in range(len(parts)):
        suf = ".".join(parts[k:])
        index.file_suffix_decls[path].add(suf)
        index.decl_to_files[suf].add(path)


def _pop_namespace(ns_stack: list[tuple[str, list[str]]], target: str | None) -> None:
    if not target:
        if ns_stack:
            ns_stack.pop()
        return
    tparts = target.split(".")
    while ns_stack:
        kind, parts = ns_stack.pop()
        if parts == tparts:
            break
        if len(tparts) > len(parts) and parts and tparts[-len(parts) :] == parts:
            tparts = tparts[: -len(parts)]
        elif parts and len(parts) > len(tparts) and parts[-len(tparts) :] == tparts:
            ns_stack.append((kind, parts[: -len(tparts)]))
            break
        elif not parts:
            continue
        else:
            break


def parse_lean_declarations(index: LeanIndex) -> None:
    """Extract declarations, structure/class fields, constructors, aliases, and exports."""
    struct_fields: dict[str, set[str]] = defaultdict(set)
    struct_parents: list[tuple[str, str, list[str], list[str]]] = []

    for path, raw_src in index.files.items():
        src = strip_lean_comments_and_strings(raw_src)
        lines = src.splitlines()
        ns_stack: list[tuple[str, list[str]]] = []
        in_attr = 0
        in_struct = False
        struct_indent = 0
        struct_name: str | None = None
        in_ind = False
        ind_indent = 0
        ind_name: str | None = None

        i = 0
        while i < len(lines):
            line = lines[i]
            stripped = line.strip()
            i += 1
            if not stripped:
                continue
            indent = len(line) - len(line.lstrip(" "))

            if stripped.startswith("namespace ") or stripped.startswith("scoped namespace "):
                qname, _ = read_qual_ident(stripped.split("namespace ", 1)[1].strip())
                if qname:
                    ns_stack.append(("ns", qname.split(".")))
                    in_struct = False
                    in_ind = False
                continue

            if stripped == "section" or stripped.startswith("section "):
                qname, _ = read_qual_ident(stripped[7:].strip())
                ns_stack.append(("sec", qname.split(".") if qname else []))
                in_struct = False
                in_ind = False
                continue

            if stripped == "end" or stripped.startswith("end "):
                qname, _ = read_qual_ident(stripped[3:].strip())
                in_struct = False
                in_ind = False
                _pop_namespace(ns_stack, qname)
                continue

            if in_struct and indent > struct_indent:
                qname, ep = read_qual_ident(stripped)
                if qname and "." not in qname and qname not in ("where", "deriving", "extends"):
                    after = stripped[ep:].lstrip()
                    if after[:1] in (":", "(", "{", "["):
                        assert struct_name is not None
                        _add_decl(index, path, f"{struct_name}.{qname}")
                        struct_fields[struct_name].add(qname)
                continue
            if in_struct and indent <= struct_indent:
                in_struct = False

            if in_ind and indent > ind_indent:
                if stripped.startswith("| "):
                    qname, _ = read_qual_ident(stripped[2:].lstrip())
                    if qname and "." not in qname:
                        assert ind_name is not None
                        _add_decl(index, path, f"{ind_name}.{qname}")
                continue
            if in_ind and indent <= ind_indent:
                in_ind = False

            s = stripped
            while s.startswith("@["):
                depth = 0
                idx = 0
                found = False
                while idx < len(s):
                    if s[idx] == "[":
                        depth += 1
                    elif s[idx] == "]":
                        depth -= 1
                        if depth == 0:
                            s = s[idx + 1 :].strip()
                            found = True
                            break
                    idx += 1
                if not found:
                    in_attr = 1
                    s = ""
                    break
            if in_attr:
                for ch in stripped:
                    if ch == "[":
                        in_attr += 1
                    elif ch == "]":
                        in_attr -= 1
                if in_attr <= 0:
                    in_attr = 0
                continue
            if not s:
                continue

            while True:
                for mod in MODIFIERS:
                    if s.startswith(mod + " ") or s == mod:
                        s = s[len(mod) :].lstrip()
                        break
                else:
                    break

            tok = s.split(None, 1)[0] if s else ""
            ns_prefix = [p for k, pts in ns_stack if k == "ns" for p in pts]

            if tok in DECL_KEYWORDS:
                rest = s[len(tok) :].lstrip()
                dname, ep = read_qual_ident(rest)
                if not dname:
                    continue
                if tok == "instance":
                    after = rest[ep:].lstrip()
                    if not after or after[0] not in ":({[":
                        continue
                fq = dname[len("_root_.") :] if dname.startswith("_root_.") else ".".join(ns_prefix + dname.split("."))
                _add_decl(index, path, fq)
                if tok in ("structure", "class"):
                    in_struct = True
                    struct_indent = indent
                    struct_name = fq
                    # Capture `extends A, B, ...` header (single or up to `where`)
                    header_buf = rest[ep:]
                    j = i
                    while " where" not in header_buf and not header_buf.rstrip().endswith("where") and j < min(len(lines), i + 5):
                        if ":" in header_buf and "extends" not in header_buf:
                            break
                        nxt = lines[j].strip()
                        if not nxt or nxt.startswith("--"):
                            break
                        header_buf += " " + nxt
                        if " where" in nxt or nxt.endswith("where"):
                            break
                        j += 1
                    m_ext = re.search(r"\bextends\b(.+?)(?:\bwhere\b|$)", header_buf)
                    if m_ext:
                        parents: list[str] = []
                        for seg in m_ext.group(1).split(","):
                            pname, _ = read_qual_ident(seg.strip())
                            if pname:
                                parents.append(pname)
                        if parents:
                            struct_parents.append((path, fq, ns_prefix, parents))
                elif tok == "inductive":
                    in_ind = True
                    ind_indent = indent
                    ind_name = fq
            elif tok == "alias":
                rest = s[len("alias") :].lstrip()
                if rest.startswith("⟨"):
                    end_ang = rest.find("⟩")
                    if end_ang != -1:
                        for item in rest[1:end_ang].split(","):
                            aname, _ = read_qual_ident(item.strip())
                            if aname and aname != "_":
                                fq = (
                                    aname[len("_root_.") :]
                                    if aname.startswith("_root_.")
                                    else ".".join(ns_prefix + aname.split("."))
                                )
                                _add_decl(index, path, fq)
                else:
                    dname, _ = read_qual_ident(rest)
                    if dname:
                        fq = (
                            dname[len("_root_.") :]
                            if dname.startswith("_root_.")
                            else ".".join(ns_prefix + dname.split("."))
                        )
                        _add_decl(index, path, fq)
            elif tok == "export":
                exp_buf = s[len("export") :].lstrip()
                j = i
                while ")" not in exp_buf and j < min(len(lines), i + 10):
                    exp_buf += " " + lines[j].strip()
                    j += 1
                m_exp = re.match(r"^([^\s(]+)\s*\(([^)]*)\)", exp_buf)
                if m_exp:
                    src_ns = m_exp.group(1)
                    for item in m_exp.group(2).split():
                        ename, _ = read_qual_ident(item.strip())
                        if ename:
                            fq = ".".join(ns_prefix + [ename])
                            _add_decl(index, path, fq)
                            if src_ns:
                                _add_decl(index, path, f"{src_ns}.{ename}")

    # Propagate structure/class inherited fields (e.g., CMType extends PlaceEmbedding -> CMType.Φ)
    by_suffix_fields: dict[str, set[str]] = defaultdict(set)
    for fq, flds in struct_fields.items():
        parts = fq.split(".")
        for k in range(len(parts)):
            by_suffix_fields[".".join(parts[k:])].update(flds)
    for path, fq, ns_prefix, parents in struct_parents:
        for parent in parents:
            cand_keys = [".".join(ns_prefix + [parent]), parent]
            for ck in cand_keys:
                for fld in by_suffix_fields.get(ck, ()):
                    _add_decl(index, path, f"{fq}.{fld}")
                    struct_fields[fq].add(fld)


def load_lean_tree(repo: str, commit: str) -> tuple[str, LeanIndex, list[str]]:
    errors: list[str] = []
    res = subprocess.run(
        ["git", "-C", repo, "rev-parse", "--verify", f"{commit}^{{commit}}"],
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        errors.append(f"Check 1: Failed to resolve commit '{commit}' in '{repo}': {res.stderr.strip()}")
        return "", LeanIndex(), errors
    resolved_commit = res.stdout.strip()

    proc = subprocess.Popen(
        ["git", "-C", repo, "archive", resolved_commit, "grh/src"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    raw, err = proc.communicate()
    if proc.returncode != 0:
        errors.append(f"Check 1: Failed to read archive '{resolved_commit}:grh/src': {err.decode('utf-8', 'replace').strip()}")
        return resolved_commit, LeanIndex(), errors

    index = LeanIndex()
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r|*") as tf:
        for member in tf:
            if not member.isfile() or not member.name.endswith(".lean"):
                continue
            if not member.name.startswith("grh/src/"):
                continue
            rel = member.name[len("grh/") :]
            data = tf.extractfile(member)
            assert data is not None
            index.files[rel] = data.read().decode("utf-8", "replace")
            parts = rel.split("/")
            for k in range(1, len(parts)):
                index.dirs.add("/".join(parts[:k]))
            index.module_names.add(rel[len("src/") : -len(".lean")].replace("/", "."))
            index.file_basenames.add(parts[-1])
            if rel.startswith("src/Lib/"):
                no_ext = rel[len("src/Lib/") : -len(".lean")]
                segs = no_ext.split("/")
                for k in range(len(segs)):
                    index.lib_short_names.add("/".join(segs[k:]))

    parse_lean_declarations(index)
    return resolved_commit, index, errors


def expand_braces(pattern: str) -> tuple[list[str], str | None]:
    """Expand `{a,b,c}` brace globs recursively (supports multiple/nested groups)."""
    # Find innermost `{...}` with no nested braces inside
    m = re.search(r"\{([^{}]+)\}", pattern)
    if not m:
        if "{" in pattern or "}" in pattern:
            return [], f"Unbalanced braces in path pattern `{pattern}`"
        return [pattern], None
    pre, inner, post = pattern[: m.start()], m.group(1), pattern[m.end() :]
    results: list[str] = []
    for option in inner.split(","):
        expanded, err = expand_braces(pre + option + post)
        if err:
            return [], err
        results.extend(expanded)
    return results, None


def split_md_row(row: str) -> list[str]:
    """Split a Markdown table row on `|` outside `$...$` math and escaped `\\|`."""
    cells: list[str] = []
    cur: list[str] = []
    in_math = False
    i = 0
    s = row.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s) and s[i + 1] == "|":
            cur.append("\\|")
            i += 2
            continue
        if ch == "$":
            in_math = not in_math
        if ch == "|" and not in_math:
            cells.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def extract_front_matter(text: str) -> str:
    lines = text.splitlines()
    for idx, line in enumerate(lines):
        if idx > 0 and line.strip() == "---":
            return "\n".join(lines[:idx])
    return "\n".join(lines[:30])


def normalize_ident_candidates(raw_tok: str) -> list[list[str]]:
    """Return lists of candidate Lean declaration names represented by a backticked expression."""
    ident_re = re.compile(
        r"[A-Za-z_α-ωΑ-Ωϱϑϕϵ][A-Za-z0-9_'₀-₉ₐ-ₜα-ωΑ-Ωϱϑϕϵ]*"
        r"(?:\.[A-Za-z_α-ωΑ-Ωϱϑϕϵ][A-Za-z0-9_'₀-₉ₐ-ₜα-ωΑ-Ωϱϑϕϵ]*)*"
    )
    groups: list[list[str]] = []
    for m in ident_re.finditer(raw_tok):
        part = m.group(0)
        # Skip single-letter bound argument placeholders unless qualified
        if len(part) == 1 and "." not in part and part in {
            "D",
            "P",
            "s",
            "j",
            "l",
            "q",
            "d",
            "v",
            "ϑ",
            "Ψ",
            "ι",
            "n",
            "x",
            "ℓ",
            "θ",
        }:
            continue
        if part.startswith("P."):
            sub = part[2:]
            groups.append([f"New.Parameters.{sub}", f"Parameters.{sub}"])
        elif part.startswith("D."):
            sub = part[2:]
            groups.append([f"New.Data.{sub}", f"Data.{sub}"])
        else:
            groups.append([part])
    return groups


def verify_correspondence(repo: str, commit: str, corr_path: pathlib.Path) -> dict:
    errors: list[str] = []
    if not corr_path.is_file():
        return {
            "ok": False,
            "errors": [f"Correspondence file not found: {corr_path}"],
        }

    text = corr_path.read_text(encoding="utf-8")
    lines = text.splitlines()

    # Check (1): Pinned Commit & Inventory
    resolved_commit, index, load_errors = load_lean_tree(repo, commit)
    errors.extend(load_errors)

    total_lean = len(index.files)
    lib_files = {f for f in index.files if f.startswith("src/Lib/")}
    new_files = {f for f in index.files if f.startswith("src/New/")}
    top_core = {f for f in index.files if f in EXPECTED_TOP_CORE_FILES}
    core_files = new_files | top_core

    if not load_errors:
        if total_lean != EXPECTED_TOTAL_FILES:
            errors.append(f"Check 1: Expected {EXPECTED_TOTAL_FILES} .lean files in grh/src, found {total_lean}")
        if len(lib_files) != EXPECTED_LIB_FILES:
            errors.append(f"Check 1: Expected {EXPECTED_LIB_FILES} files in src/Lib/, found {len(lib_files)}")
        if len(new_files) != EXPECTED_NEW_FILES:
            errors.append(f"Check 1: Expected {EXPECTED_NEW_FILES} files in src/New/, found {len(new_files)}")
        if len(core_files) != EXPECTED_CORE_FILES:
            errors.append(f"Check 1: Expected {EXPECTED_CORE_FILES} core files, found {len(core_files)}")

        front_matter = extract_front_matter(text)
        has_full = resolved_commit in front_matter
        has_short = resolved_commit[:8] in front_matter
        if not (has_full or has_short):
            errors.append(
                f"Check 1: Front matter does not pin commit {resolved_commit} (or {resolved_commit[:8]})"
            )
    else:
        has_full = False
        has_short = False

    # Check (2): File Paths & Brace Globs
    referenced_lean_files: set[str] = set()
    checked_path_tokens = 0
    expanded_path_count = 0
    missing_paths: list[str] = []
    bare_paths: list[str] = []

    for ln, line in enumerate(lines, 1):
        for m in re.finditer(r"`([^`]+)`", line):
            tok = m.group(1)
            if not tok.startswith("src/"):
                continue
            if "..." in tok:
                continue
            checked_path_tokens += 1
            expanded, brace_err = expand_braces(tok)
            if brace_err:
                errors.append(f"Check 2 (L{ln}): {brace_err}")
                continue
            for ep in expanded:
                expanded_path_count += 1
                if ep.endswith("/*"):
                    d = ep[:-2]
                    if d != "src" and d not in index.dirs:
                        msg = f"L{ln}: `{tok}` -> missing directory `{ep}`"
                        missing_paths.append(msg)
                        errors.append(f"Check 2: {msg}")
                elif ep.endswith("/"):
                    d = ep[:-1]
                    if d != "src" and d not in index.dirs:
                        msg = f"L{ln}: `{tok}` -> missing directory `{ep}`"
                        missing_paths.append(msg)
                        errors.append(f"Check 2: {msg}")
                elif ep.endswith(".lean"):
                    if ep not in index.files:
                        msg = f"L{ln}: `{tok}` -> missing file `{ep}`"
                        missing_paths.append(msg)
                        errors.append(f"Check 2: {msg}")
                    else:
                        referenced_lean_files.add(ep)
                else:
                    msg = f"L{ln}: `{tok}` -> bare src path without '.lean' or '/'"
                    bare_paths.append(msg)
                    errors.append(f"Check 2: {msg}")

    # Check (3): Declaration Identifiers & Row Attribution
    checked_decl_tokens = 0
    missing_identifiers: list[str] = []
    row_attribution_errors: list[str] = []
    paired_table_spans: list[tuple[int, int]] = []

    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("|") and i + 1 < len(lines) and lines[i + 1].startswith("|---"):
            headers = split_md_row(line)
            file_col: int | None = None
            decl_col: int | None = None
            for idx, h in enumerate(headers):
                if "File Path" in h:
                    file_col = idx
                if "Exact Lean 4" in h or "Verified Key Declarations" in h:
                    decl_col = idx
            if file_col is not None and decl_col is not None:
                start_row = i + 2
                j = start_row
                while j < len(lines) and lines[j].startswith("|"):
                    ln = j + 1
                    cells = split_md_row(lines[j])
                    if len(cells) > max(file_col, decl_col):
                        fcell = cells[file_col]
                        dcell = cells[decl_col]
                        row_files: list[str] = []
                        for fm in re.finditer(r"`([^`]+)`", fcell):
                            ft = fm.group(1)
                            if ft.startswith("src/"):
                                exp, b_err = expand_braces(ft)
                                if not b_err:
                                    for e in exp:
                                        if e.endswith(".lean") and e in index.files:
                                            row_files.append(e)

                        is_local_let_context = "local `let`-bindings" in dcell
                        for dm in re.finditer(r"`([^`]+)`", dcell):
                            dt = dm.group(1)
                            checked_decl_tokens += 1
                            cand_groups = normalize_ident_candidates(dt)
                            if not cand_groups:
                                # e.g. `θ ι` where single-letter `θ` is a parameter variable
                                if dt == "θ ι":
                                    continue
                                msg = f"L{ln}: `{dt}` contains no recognizable Lean identifier"
                                missing_identifiers.append(msg)
                                errors.append(f"Check 3: {msg}")
                                continue

                            for cands in cand_groups:
                                if any(c in MATHLIB_OR_CORE_TOKENS for c in cands):
                                    continue
                                if is_local_let_context and dt in ("let", "loss", "indexPerDim"):
                                    # Verify local binding name literally occurs in row_files
                                    if not any(
                                        re.search(rf"\b{re.escape(dt)}\b", index.files[rf])
                                        for rf in row_files
                                    ):
                                        msg = f"L{ln}: local binding `{dt}` not found in {row_files}"
                                        row_attribution_errors.append(msg)
                                        errors.append(f"Check 3: {msg}")
                                    continue

                                exists_anywhere = any(c in index.decl_to_files for c in cands)
                                if not exists_anywhere:
                                    msg = f"L{ln}: `{dt}` (`{'/'.join(cands)}`) not declared in grh/src"
                                    missing_identifiers.append(msg)
                                    errors.append(f"Check 3: {msg}")
                                    continue

                                exists_in_row = any(
                                    any(c in index.file_suffix_decls[rf] for c in cands)
                                    for rf in row_files
                                )
                                if not exists_in_row:
                                    actual = sorted(
                                        set().union(*(index.decl_to_files.get(c, set()) for c in cands))
                                    )[:4]
                                    msg = (
                                        f"L{ln}: `{dt}` (`{'/'.join(cands)}`) not declared in row files "
                                        f"{row_files} (declared in {actual})"
                                    )
                                    row_attribution_errors.append(msg)
                                    errors.append(f"Check 3 (row attribution): {msg}")
                    j += 1
                paired_table_spans.append((start_row, j))
                i = j
                continue
        i += 1

    # Also verify Lean-identifier-looking backticks outside Lean Declarations columns
    # (e.g., Role in Proof, Audit Scope, Part 1 Coverage, and prose) exist in grh/src.
    in_section_3 = False
    for ln, line in enumerate(lines, 1):
        if line.startswith("## 3."):
            in_section_3 = True
        elif line.startswith("## 4."):
            in_section_3 = False

        # Determine if line is inside a paired table (skip file_col & decl_col already checked)
        if line.startswith("|") and not line.startswith("|---"):
            cells = split_md_row(line)
        else:
            cells = [line]

        # Skip table header lines
        if ln < len(lines) and lines[ln].startswith("|---"):
            continue

        # Check all backticked tokens on the line, skipping tokens inside File Path or Decl cols
        # when on a paired-table row (already checked above).
        skip_tokens: set[str] = set()
        row_files_ctx: list[str] = []
        for span_start, span_end in paired_table_spans:
            if span_start <= (ln - 1) < span_end:
                hdr = split_md_row(lines[span_start - 2])
                for idx, h in enumerate(hdr):
                    if idx < len(cells):
                        if "File Path" in h:
                            for fm in re.finditer(r"`([^`]+)`", cells[idx]):
                                ft = fm.group(1)
                                if ft.startswith("src/"):
                                    exp, b_err = expand_braces(ft)
                                    if not b_err:
                                        for e in exp:
                                            if e.endswith(".lean") and e in index.files:
                                                row_files_ctx.append(e)
                            for xm in re.finditer(r"`([^`]+)`", cells[idx]):
                                skip_tokens.add(xm.group(1))
                        elif "Exact Lean 4" in h or "Verified Key Declarations" in h:
                            for xm in re.finditer(r"`([^`]+)`", cells[idx]):
                                skip_tokens.add(xm.group(1))
                break

        for m in re.finditer(r"`([^`]+)`", line):
            tok = m.group(1)
            if tok in skip_tokens:
                continue
            if tok.startswith(("src/", "grh_src/", "--", "#")):
                continue
            if tok in MATHLIB_OR_CORE_TOKENS or tok in NON_DECL_PROSE_TOKENS:
                continue
            if any(tok.endswith(ext) for ext in (".md", ".pdf", ".lean", ".log", ".gz", ".zst", ".ndjson")):
                continue
            if "/" in tok:
                # Repo slug (`lsernau/grh-lean`) or Lib subpath (`Lib/...`, `FormalGroup/*`, etc.)
                continue
            if " " in tok or any(ch in tok for ch in "():*[]→") or re.fullmatch(r"[0-9.,:+-]+", tok):
                # Expressions, timestamps, numbers, CLI commands
                continue
            if re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", tok):
                continue
            # Check if it's a Lean-identifier-looking token
            if not re.fullmatch(
                r"[A-Za-z_α-ωΑ-Ωϱϑϕϵ][A-Za-z0-9_'₀-₉ₐ-ₜα-ωΑ-Ωϱϑϕϵ]*"
                r"(?:\.[A-Za-z_α-ωΑ-Ωϱϑϕϵ][A-Za-z0-9_'₀-₉ₐ-ₜα-ωΑ-Ωϱϑϕϵ]*)*",
                tok,
            ):
                continue
            # Dotted module names after `Imports` (e.g., `New.Main`, `New.Reduction.OneSidedBound`)
            if tok in index.module_names and "Imports" in line:
                continue
            # Short Lib module names inside §3 (`src/Lib/` domain overview)
            if in_section_3 and tok in index.lib_short_names:
                continue
            # Single-letter symbol
            if len(tok) == 1:
                continue
            # Local proof hypothesis in a table row (e.g., `h_pos.ne'`) verified to appear in row files
            if tok.startswith("h_") and row_files_ctx:
                if any(tok in index.files[rf] for rf in row_files_ctx):
                    checked_decl_tokens += 1
                    continue

            checked_decl_tokens += 1
            cands = [tok]
            if tok.startswith("P."):
                cands.extend([f"New.Parameters.{tok[2:]}", f"Parameters.{tok[2:]}"])
            elif tok.startswith("D."):
                cands.extend([f"New.Data.{tok[2:]}", f"Data.{tok[2:]}"])
            if not any(c in index.decl_to_files for c in cands):
                msg = f"L{ln}: `{tok}` not declared in grh/src"
                missing_identifiers.append(msg)
                errors.append(f"Check 3: {msg}")

    # Check (4): Core Coverage (308/308)
    missing_core = sorted(core_files - referenced_lean_files)
    for mc in missing_core:
        errors.append(f"Check 4: Core file `{mc}` is not referenced in {corr_path.name}")

    return {
        "ok": len(errors) == 0,
        "lean_repo": repo,
        "commit_requested": commit,
        "commit_resolved": resolved_commit,
        "correspondence": str(corr_path),
        "checks": {
            "pinned_commit": {
                "full_sha_in_front_matter": has_full,
                "short_sha_in_front_matter": has_short,
                "inventory": {
                    "total_lean_files": total_lean,
                    "lib_files": len(lib_files),
                    "new_files": len(new_files),
                    "top_core_files": len(top_core),
                    "core_files": len(core_files),
                },
            },
            "file_paths": {
                "backticked_src_tokens": checked_path_tokens,
                "expanded_paths_checked": expanded_path_count,
                "missing_paths": len(missing_paths),
                "bare_paths": len(bare_paths),
            },
            "declarations": {
                "tokens_checked": checked_decl_tokens,
                "extracted_unique_symbols": len(index.decl_to_files),
                "missing_identifiers": len(missing_identifiers),
                "row_attribution_errors": len(row_attribution_errors),
            },
            "core_coverage": {
                "covered": len(core_files) - len(missing_core),
                "total": len(core_files),
                "missing_core_files": missing_core,
            },
        },
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify GRH_Lean4_Correspondence.md against pinned lsernau/grh-lean commit."
    )
    parser.add_argument("--lean-repo", default=DEFAULT_LEAN_REPO, help="Path to read-only Lean git repository")
    parser.add_argument("--commit", default=DEFAULT_COMMIT, help="Pinned upstream commit hash")
    parser.add_argument("--correspondence", default=DEFAULT_CORRESPONDENCE, help="Path to correspondence Markdown file")
    parser.add_argument("--json", action="store_true", help="Print JSON summary output")
    args = parser.parse_args()

    report = verify_correspondence(args.lean_repo, args.commit, pathlib.Path(args.correspondence))

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        chk = report["checks"]
        inv = chk["pinned_commit"]["inventory"]
        fp = chk["file_paths"]
        dc = chk["declarations"]
        cc = chk["core_coverage"]
        status = "PASS" if report["ok"] else "FAIL"
        print(f"Correspondence verification [{status}]")
        print(
            f"  Commit: {report['commit_resolved']} "
            f"(pinned full={chk['pinned_commit']['full_sha_in_front_matter']}, "
            f"short={chk['pinned_commit']['short_sha_in_front_matter']})"
        )
        print(
            f"  Inventory: {inv['total_lean_files']} .lean files "
            f"({inv['lib_files']} src/Lib, {inv['core_files']} core = "
            f"{inv['top_core_files']} top + {inv['new_files']} src/New)"
        )
        print(
            f"  Paths & globs: {fp['expanded_paths_checked']} expanded from "
            f"{fp['backticked_src_tokens']} tokens "
            f"(missing={fp['missing_paths']}, bare={fp['bare_paths']})"
        )
        print(
            f"  Declarations: {dc['tokens_checked']} tokens checked against "
            f"{dc['extracted_unique_symbols']} Lean symbols "
            f"(missing_identifiers={dc['missing_identifiers']}, "
            f"row_attribution_errors={dc['row_attribution_errors']})"
        )
        print(f"  Core coverage: {cc['covered']}/{cc['total']} core files")
        if report["errors"]:
            print(f"\nDiagnostics ({len(report['errors'])} errors):")
            for err in report["errors"]:
                print(f"  - {err}")

    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
