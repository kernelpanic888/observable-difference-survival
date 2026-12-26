#!/usr/bin/env bash
# Clean build: all Lean products and regenerated reports stay in a temp dir.
set -euo pipefail
unset PYTHONOPTIMIZE LEAN_SRC_PATH
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
python3 verify.py
