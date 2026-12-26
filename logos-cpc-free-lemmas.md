# A change to Logos: type preservation without CPC

**The request:** let other projects import Logos's type-preservation proofs
without importing CPC. It takes one import change, plus small repairs. The
[patch](#the-patch) is below, against Logos `3f0b4a6`.

**Logos has this change** since revision `0f94118`, *Improvement to modularity (#575)*. It leaves the seven
modules that define the semantics as they are, and also the other seven that Eremos uses today. What is left
is to move the pin, for which a [person has to be asked](docs/maintenance.md#rules).

*Remove this file once Eremos pins a Logos revision that has the change.*

## Why

Eremos uses Logos's lemmas about its semantics, but only those that do not import
CPC. Two general results are out of reach today, though neither proof mentions
CPC. Eremos proves the cases it needs itself, so nothing
is blocked. The general results would save repeating that for each new sort:

- `Smtm.type_preservation`: evaluating a well-typed term gives a value of its
  type.
- `Smtm.model_wf_nonvacuous`: a well-formed model exists.

Both reach `Cpc/Logos.lean` through one line. `TypePreservation/Common.lean`
imports `TermCompat.lean`, and uses nothing from it.

With the change, 25 more modules are free of CPC, 43 in all counting the
semantics. That covers everything in `Cpc/Proofs/TypePreservation/` and
`Cpc/Proofs/Canonical/`.

## What changes

1. **`TypePreservation/Common.lean`** imports `ModelEval` instead of
   `TermCompat`. This is the whole point. The rest repairs what relied on it.
2. **`TypePreservation/Full.lean`** adds `native_Teq` to four `simpa` calls. They
   used the simp lemma `native_Teq_self`, which lives in `TermCompat.lean`. The
   neighbouring cases already pass `native_Teq`.
3. **Four files in `Translation/`** add `import all Cpc.Proofs.TermCompat`:
   `Apply`, `EoTypeofCore`, `Full` and `Special`. `import all` passes on private
   visibility, so they were seeing the private scope of `Cpc/Logos.lean` through
   `Common.lean`. Naming it restores exactly what they saw.
4. **`docs/modularity.md`** describes this import as a trap. The patch updates
   that note.

No theorem statement changes, and no lemma moves. Moving `native_Teq_self` into
`ModelEval.lean` looks simpler, but that file must match CpcMini's copy, so
`check-proof-modularity.sh` rejects it.

## What was checked

On the patched tree:

- All 43 modules build, and importing the two theorems above loads neither
  `Cpc.Logos` nor `Cpc.LogosTerm`. Both theorems use only the three standard
  axioms.
- `Cpc.Proofs.CheckerCore` builds, which includes everything in `Translation/`
  that changed.
- `check-checker-soundness.sh`, `check-proof-modularity.sh`,
  `check-proof-hygiene.sh` and `check-rule-style.sh` pass.
- A script that follows `import`, `public import` and `import all` finds that
  every module outside the 25 sees exactly the modules it saw before.

**Not checked:** the individual rule proofs in `Cpc/Proofs/Rules/`, which take
about an hour to build. The last point above is the reason to expect no change
there. Logos's CI builds them on a pull request.

## To apply it

From a Logos checkout, with `NOTE` set to the path of this file:

```sh
sed -n '/^```diff$/,/^```$/p' "$NOTE" | sed '1d;$d' | git apply
```

Then tell Eremos the new revision, or move its pin as its
[maintenance guide](docs/maintenance.md#checks) describes.

**A separate thing noticed on the way.** On a freshly built tree, the first run of
`check-checker-soundness.sh` fails with "the soundness proof does not typecheck".
The script treats any output as an error, including Lake's line saying that it
built `Cpc.ApiChecks`. A second run passes. Building `Cpc.ApiChecks` before that
step should fix it.

## The patch

```diff
diff --git a/Cpc/Proofs/Translation/Apply.lean b/Cpc/Proofs/Translation/Apply.lean
index f435cd1..12f4785 100644
--- a/Cpc/Proofs/Translation/Apply.lean
+++ b/Cpc/Proofs/Translation/Apply.lean
@@ -10,6 +10,7 @@ public import Cpc.Proofs.Translation.Lambda
 public import Cpc.Proofs.TypePreservation.Full
 import all Cpc.Spec
 import all Cpc.Proofs.TypePreservation.Datatypes
+import all Cpc.Proofs.TermCompat
 
 public section
 
diff --git a/Cpc/Proofs/Translation/EoTypeofCore.lean b/Cpc/Proofs/Translation/EoTypeofCore.lean
index 1fb5a51..9867df0 100644
--- a/Cpc/Proofs/Translation/EoTypeofCore.lean
+++ b/Cpc/Proofs/Translation/EoTypeofCore.lean
@@ -7,6 +7,7 @@ import all Cpc.Proofs.Translation.Inversions
 public import Cpc.Proofs.TypePreservation.BitVecPrep
 public import Cpc.Proofs.TypePreservation.Common
 import all Cpc.Proofs.TypePreservation.Common
+import all Cpc.Proofs.TermCompat
 public import Cpc.Proofs.TypePreservation.CoreArith
 public import Cpc.Proofs.TypePreservation.Datatypes
 public import Cpc.Proofs.TypePreservation.SeqStringRegex
diff --git a/Cpc/Proofs/Translation/Full.lean b/Cpc/Proofs/Translation/Full.lean
index 68934af..c076546 100644
--- a/Cpc/Proofs/Translation/Full.lean
+++ b/Cpc/Proofs/Translation/Full.lean
@@ -2,6 +2,7 @@ module
 
 public import Cpc.Proofs.Translation.Apply
 import all Cpc.Proofs.TypePreservation.Common
+import all Cpc.Proofs.TermCompat
 
 public section
 
diff --git a/Cpc/Proofs/Translation/Special.lean b/Cpc/Proofs/Translation/Special.lean
index 9dcf1b9..f0e685d 100644
--- a/Cpc/Proofs/Translation/Special.lean
+++ b/Cpc/Proofs/Translation/Special.lean
@@ -2,6 +2,7 @@ module
 
 public import Cpc.Proofs.Translation.EoTypeofCore
 import all Cpc.Proofs.TypePreservation.Common
+import all Cpc.Proofs.TermCompat
 
 public section
 
diff --git a/Cpc/Proofs/TypePreservation/Common.lean b/Cpc/Proofs/TypePreservation/Common.lean
index 158d32a..b0f71c6 100644
--- a/Cpc/Proofs/TypePreservation/Common.lean
+++ b/Cpc/Proofs/TypePreservation/Common.lean
@@ -1,7 +1,7 @@
 module
 
-public import Cpc.Proofs.TermCompat
-import all Cpc.Proofs.TermCompat
+public import Cpc.Proofs.ModelEval
+import all Cpc.Proofs.ModelEval
 public import Cpc.Proofs.TypePreservation.Predicates
 import all Cpc.Proofs.TypePreservation.Predicates
 public import Cpc.Proofs.Canonical.TypeDefaultBasic
diff --git a/Cpc/Proofs/TypePreservation/Full.lean b/Cpc/Proofs/TypePreservation/Full.lean
index 50ede36..8b70eb9 100644
--- a/Cpc/Proofs/TypePreservation/Full.lean
+++ b/Cpc/Proofs/TypePreservation/Full.lean
@@ -516,13 +516,13 @@ private theorem tp_smt_term_result_seq_components_wf_of_non_none
         seq_char_arg_of_non_none (op := SmtTerm.str_to_lower)
           (typeof_str_to_lower_eq t) hxNN
       rw [typeof_str_to_lower_eq, ht]
-      simpa [tp_result_seq_components_wf, native_ite] using tp_seq_char_wf
+      simpa [tp_result_seq_components_wf, native_ite, native_Teq] using tp_seq_char_wf
     case str_to_upper t =>
       have ht : __smtx_typeof t = SmtType.Seq SmtType.Char :=
         seq_char_arg_of_non_none (op := SmtTerm.str_to_upper)
           (typeof_str_to_upper_eq t) hxNN
       rw [typeof_str_to_upper_eq, ht]
-      simpa [tp_result_seq_components_wf, native_ite] using tp_seq_char_wf
+      simpa [tp_result_seq_components_wf, native_ite, native_Teq] using tp_seq_char_wf
     case str_from_code t =>
       rw [typeof_str_from_code_eq]
       cases h : __smtx_typeof t <;>
@@ -537,12 +537,12 @@ private theorem tp_smt_term_result_seq_components_wf_of_non_none
       rw [typeof_str_replace_re_eq x y z]
       rcases str_replace_re_args_of_non_none (op := SmtTerm.str_replace_re)
           (typeof_str_replace_re_eq x y z) hxNN with ⟨hx, hy, hz⟩
-      simpa [hx, hy, hz, tp_result_seq_components_wf, native_ite] using tp_seq_char_wf
+      simpa [hx, hy, hz, tp_result_seq_components_wf, native_ite, native_Teq] using tp_seq_char_wf
     case str_replace_re_all x y z =>
       rw [typeof_str_replace_re_all_eq x y z]
       rcases str_replace_re_args_of_non_none (op := SmtTerm.str_replace_re_all)
           (typeof_str_replace_re_all_eq x y z) hxNN with ⟨hx, hy, hz⟩
-      simpa [hx, hy, hz, tp_result_seq_components_wf, native_ite] using tp_seq_char_wf
+      simpa [hx, hy, hz, tp_result_seq_components_wf, native_ite, native_Teq] using tp_seq_char_wf
     case seq_nth x y =>
       rcases seq_nth_args_of_non_none hxNN with ⟨T, hxT, hy⟩
       have hGuardNN : __smtx_typeof_guard_wf T T ≠ SmtType.None := by
diff --git a/docs/modularity.md b/docs/modularity.md
index 63e71a1..cfe7e3b 100644
--- a/docs/modularity.md
+++ b/docs/modularity.md
@@ -280,15 +280,17 @@ The rest, roughly in order of value:
   needing two must conjoin them by hand. Cheap, and low value until somebody
   hits it.
 
-**One trap worth knowing about.** `TypePreservation/Common.lean` differs between
-the packages by exactly one import — Cpc pulls `TermCompat.lean`, CpcMini pulls
-`CanonicalAssumptions.lean` — and neither is used by the body, which makes it
-look like a five-second unfork. Cpc's is load-bearing *transitively*:
-`TermCompat.lean` is where a `@[simp]` lemma lives that two other modules reach
-only through this file. Naming `TermCompat` directly in those two changes which
-definitions are exposed and breaks `simp` in `Translation/Apply.lean` under
-Lean's `import all` visibility rules. It needs the module-visibility question
-settled first, and a full build to validate.
+**One trap worth knowing about.** `import all` passes on private visibility: a
+module that says `import all X` also sees the private scope of whatever `X`
+itself imports with `import all`. So an import that a module's own body never
+uses can still be load-bearing for its importers. Two consequences here:
+
+- `TypePreservation/Common.lean` must not import `TermCompat.lean`, or anything
+  else that reaches `Cpc/Logos.lean`. That keeps the type-preservation proofs
+  free of the calculus, so other projects can import them without it.
+- The files in `Translation/` that need the private scope of `Cpc/Logos.lean`
+  name `import all Cpc.Proofs.TermCompat` themselves. These imports look unused,
+  and without them `change` steps in `Translation/Special.lean` fail.
 
 ## A note on mechanical file splitting
 
```
