#!/usr/bin/env bash
set -euo pipefail

LOG="/tmp/option_a_verify.log"
exec > >(tee -a "$LOG") 2>&1

echo "============================================================"
echo "[START] $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
echo "Host: $(hostname) | CPUs: $(nproc) | RAM: $(free -h | awk '/^Mem:/{print $2}')"
echo "============================================================"

WORKDIR="/tmp/rh_verify"
mkdir -p "$WORKDIR"
cd "$WORKDIR"

echo "[1/6] Installing dependencies (zstd, git, curl, time, build-essential)..."
sudo apt-get update -qq
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq zstd git curl time build-essential ca-certificates

echo "[2/6] Installing elan & Lean v4.36.0 in parallel with downloading exports..."
# Start downloads in background while installing Lean and building con-leche
(
  echo "[DL] Downloading challenge.ndjson.zst (47 MB)..."
  curl -fsSL -o "$WORKDIR/challenge.ndjson.zst" https://math.mit.edu/~drew/grh/challenge.ndjson.zst
  echo "[DL] challenge.ndjson.zst done."
  echo "[DL] Downloading solution.ndjson.zst (7.7 GB)..."
  curl -fsSL -o "$WORKDIR/solution.ndjson.zst" https://math.mit.edu/~drew/grh/solution.ndjson.zst
  echo "[DL] solution.ndjson.zst done."
) &
DL_PID=$!

# Install elan with lean v4.36.0
curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
export PATH="$HOME/.elan/bin:$PATH"
lean --version

echo "[3/6] Cloning and building leanprover/con-leche (branch: compare)..."
git clone -q https://github.com/leanprover/con-leche "$WORKDIR/con-leche"
cd "$WORKDIR/con-leche"
git checkout -q compare
git log -1 --oneline
lake build con-leche

echo "[4/6] Waiting for downloads to finish..."
wait "$DL_PID"
cd "$WORKDIR"
ls -lh solution.ndjson.zst challenge.ndjson.zst

echo "[5/6] Verifying compressed SHA-256 and decompressing..."
echo "61a8938ad5f5e57397c1c0e3b954916af546d9004ade01c3555744a681b05381  solution.ndjson.zst" | sha256sum -c -
zstd -d -T0 --long=27 -f challenge.ndjson.zst -o challenge.ndjson
zstd -d -T0 --long=30 -f solution.ndjson.zst -o solution.ndjson
rm -f solution.ndjson.zst challenge.ndjson.zst

echo "Verifying unpacked SHA-256 against MIT & leanprover-community CI hashes..."
echo "bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9  challenge.ndjson" | sha256sum -c -
echo "5ea74b912147c5c93cc2b6d70cc727cf908df2f62ac6a20480a3fa02f6be244e  solution.ndjson" | sha256sum -c -

echo "[6/6] Running independent kernel con-leche --compare (all 1,468,418 declarations)..."
NPROC=$(nproc)
/usr/bin/time -v "$WORKDIR/con-leche/.lake/build/bin/con-leche" \
  --jobs="$NPROC" \
  --progress=5% \
  --compare "$WORKDIR/challenge.ndjson" "$WORKDIR/solution.ndjson"

echo "============================================================"
echo "[SUCCESS] $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
echo "============================================================"
