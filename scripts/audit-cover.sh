#!/usr/bin/env bash
# Run one Cover search per query and check the evidence it produces.
set -euo pipefail

usage() {
  echo "usage: scripts/audit-cover.sh [--steps N] [--trace] [FILE|-]"
  echo "Read SMT-LIB from FILE or stdin. Use Cover's first round budget by default."
  echo "Add --trace to list nodes, models and steps. Exit 3 means at least one query was unknown."
}

steps=default
trace=no
while (( $# )); do
  case "$1" in
    -h|--help) usage; exit 0 ;;
    --trace) trace=yes; shift ;;
    --steps)
      if [[ ! ${2-} =~ ^[0-9]+$ ]]; then usage >&2; exit 2; fi
      steps=$2
      shift 2 ;;
    -) break ;;
    -*) usage >&2; exit 2 ;;
    *) break ;;
  esac
done
if (( $# > 1 )); then usage >&2; exit 2; fi
if (( $# )) && [[ $1 != - ]]; then exec < "$1"; fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export LEAN_ABORT_ON_PANIC=1
lake -q build Eremos.Script </dev/null >&2
exec lake env lean --run scripts/AuditCover.lean "$steps" "$trace"
