#!/usr/bin/env bash
#
# Run the checks that CI runs. With no arguments, run all of them. Otherwise run
# the groups named:
#
#   pins    both Lake projects pin the same Logos and the same Lean
#   solver  the solver and its tests build
#   proofs  the soundness proofs and their audit build (run
#           scripts/cache-mathlib.sh once first)

set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# The revision that a lakefile ($1) or a Lake manifest ($1) gives for Logos.
logos_revs() {
  grep -A 6 -F 'https://github.com/cvc5/logos' "$1" \
    | grep -oE '\brev"? ?[=:] ?"[0-9a-f]{40}"' | grep -oE '[0-9a-f]{40}'
}

pins() {
  local revs file
  revs="$(for file in lakefile.toml lake-manifest.json \
                      verification/lakefile.toml verification/lake-manifest.json; do
    logos_revs "${file}" || echo "none:${file}"
  done | sort -u)"
  if [ "$(wc -l <<< "${revs}")" -ne 1 ] || [[ "${revs}" == none:* ]]; then
    echo "error: the Lake projects do not pin one Logos revision:" >&2
    echo "${revs}" >&2
    return 1
  fi
  if ! cmp -s lean-toolchain verification/lean-toolchain; then
    echo "error: lean-toolchain and verification/lean-toolchain differ" >&2
    return 1
  fi
  echo "Logos ${revs}, $(cat lean-toolchain)"
}

solver() { lake build; }

proofs() { lake -d verification build; }

groups=("$@")
[ "${#groups[@]}" -gt 0 ] || groups=(pins solver proofs)
for group in "${groups[@]}"; do
  case "${group}" in
    pins | solver | proofs)
      echo "== ${group}"
      "${group}"
      ;;
    *)
      echo "error: unknown group '${group}' (pins, solver, proofs)" >&2
      exit 2
      ;;
  esac
done
