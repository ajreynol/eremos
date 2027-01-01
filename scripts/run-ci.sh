#!/usr/bin/env bash
#
# Run the checks that CI runs. With no arguments, run all of them. Otherwise run
# the groups named:
#
#   pins    the Lake files agree on the revision of Logos and the version of Lean
#   solver  the solver and its tests build
#   tools   the reports that scripts/README.md describes work
#   eunoia  Ethos accepts the calculus in proofs/eo/ and the proofs that the solver
#           prints with it (needs scripts/get-ethos.sh, which it runs)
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
  revs="$(for file in verification/lakefile.toml verification/lake-manifest.json; do
    logos_revs "${file}" || echo "none:${file}"
  done | sort -u)"
  if [ "$(wc -l <<< "${revs}")" -ne 1 ] || [[ "${revs}" == none:* ]]; then
    echo "error: verification/ does not pin one Logos revision:" >&2
    echo "${revs}" >&2
    return 1
  fi
  if ! cmp -s lean-toolchain verification/lean-toolchain; then
    echo "error: lean-toolchain and verification/lean-toolchain differ" >&2
    return 1
  fi
  echo "Logos ${revs}, $(cat lean-toolchain)"
}

# An access out of bounds only prints a message and goes on, so tests would pass with it.
solver() { LEAN_ABORT_ON_PANIC=1 lake build; }

tools() {
  scripts/loc-summary.py > /dev/null
  scripts/audit-cover.sh <<'EOF'
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (>= (f x) 0)))
(check-sat)
(check-sat-assuming ((< (f 7) 0)))
EOF
}

eunoia() {
  scripts/get-ethos.sh
  lake build eremos
  python3 -B scripts/check-proofs.py
  python3 -B scripts/check-proofs.py --random 20
}

proofs() { lake -d verification build; }

groups=("$@")
[ "${#groups[@]}" -gt 0 ] || groups=(pins solver tools eunoia proofs)
for group in "${groups[@]}"; do
  case "${group}" in
    pins | solver | tools | eunoia | proofs)
      echo "== ${group}"
      "${group}"
      ;;
    *)
      echo "error: unknown group '${group}' (pins, solver, tools, eunoia, proofs)" >&2
      exit 2
      ;;
  esac
done
