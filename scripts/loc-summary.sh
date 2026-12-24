#!/usr/bin/env bash
# Count Lean sources from any working directory. No Lake build is required.
set -euo pipefail
exec python3 "$(dirname "${BASH_SOURCE[0]}")/loc-summary.py" "$@"
