#!/usr/bin/env bash
# Setup script for a Claude Code cloud environment (untested starting point; adjust on first use).
# Installs elan and the pinned Lean toolchain. Fetch Mathlib's prebuilt files in the session with
# `lake exe cache get` (needs network access to Mathlib's cache server).
set -euo pipefail
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.28.0
