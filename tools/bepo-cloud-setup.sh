#!/usr/bin/env bash
# bepolabs fork only: sets up Lean for tools/oma.sh inside a claude.ai cloud session (run from the repo root).
# Why not `tools/oma.sh setup`: in the cloud, elan's own downloader is refused by the proxy and gh is not signed in,
# so the toolchain is fetched with curl and linked, and formal-conjectures is fetched at the pinned commit by hand.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
WANT="$(python3 -I -c 'import json;print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')"
FC=".oma/formal-conjectures"
if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none >/dev/null
fi
command -v zstd >/dev/null || { apt-get update -q >/dev/null; apt-get install -y -q zstd >/dev/null; }
mkdir -p .oma
if [ ! -d "$FC/.git" ]; then
  git init -q "$FC"
  git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures
fi
git -C "$FC" fetch -q --depth 1 origin "$WANT"
git -C "$FC" checkout -q FETCH_HEAD
TC="$(cut -d: -f2 "$FC/lean-toolchain")"   # e.g. v4.33.1
V="${TC#v}"
if [ ! -d "$HOME/.elan/toolchains/lean-$V-linux" ]; then
  curl -sSfL "https://releases.lean-lang.org/lean4/$TC/lean-$V-linux.tar.zst" -o /tmp/lean.tar.zst
  mkdir -p "$HOME/.elan/toolchains"
  tar --zstd -xf /tmp/lean.tar.zst -C "$HOME/.elan/toolchains"
  rm -f /tmp/lean.tar.zst
fi
elan toolchain link "$(cat "$FC/lean-toolchain")" "$HOME/.elan/toolchains/lean-$V-linux" 2>/dev/null || true
(cd "$FC" && lake exe cache get >/dev/null)
echo "ready: Lean $V, formal-conjectures ${WANT:0:12}"
