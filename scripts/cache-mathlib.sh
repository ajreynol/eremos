#!/usr/bin/env bash
#
# Download the precompiled Mathlib modules that the proofs import, directly or
# through Logos. Run it once before the first build of verification/, and again
# after changing a Mathlib import or the pinned versions.

set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# The first three are imported by Logos's model semantics, and the last by
# Eremos's proofs about intervals. The rest are imported by Logos's lemmas about
# real arithmetic (Cpc/Proofs/RealBridge.lean).
modules=(
  Mathlib.Algebra.Order.Archimedean.Real.Basic
  Mathlib.Analysis.Real.Cardinality
  Mathlib.Data.Rat.Floor
  Mathlib.Data.Set.Finite.Basic
  Mathlib.Tactic.Ring
  Mathlib.Tactic.Linarith
  Mathlib.Tactic.FieldSimp
  Mathlib.Tactic.NormNum
  Mathlib.Tactic.Positivity
  Mathlib.Algebra.Order.Ring.Int
)
lake -d verification exe cache get "${modules[@]}"
# The cache omits some modules of the packages that Mathlib depends on.
lake -d verification build "${modules[@]}"
