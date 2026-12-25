import Lean
import Eremos
import EremosProofs

/-!
# Audit of the proofs

This module fails to build if a proof rests on something Eremos does not allow.
It checks every declaration of the modules named `Eremos` or `EremosProofs`:

- **Axioms.** Only Lean's three standard ones. This rejects `sorry` and
  `native_decide`.
- **Imports.** Nothing from CPC, Logos's proof calculus. Eremos uses Logos's
  semantics and the lemmas about it that do not import the calculus.
- **Compiled code.** No `@[implemented_by]` or `@[extern]`, which make the
  executable run code that the theorems are not about. There are two exceptions.
  The definitions of `partial` functions are opaque, so no theorem can depend on
  what they compute. And Lean itself gives every inductive type `T` a function
  `T.ctorIdx`, which is compiled to read the constructor's tag. `@[csimp]` is allowed,
  because it needs a theorem that says that both functions are equal.
-/

open Lean

namespace EremosAudit

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The CPC term language and calculus. Every module of Logos about CPC imports
one of them. -/
def forbiddenImports : List Name := [`Cpc.LogosTerm, `Cpc.Logos]

/-- Whether the audit covers the declarations of a module. -/
def isAudited (module : Name) : Bool :=
  module.getRoot == `Eremos || module.getRoot == `EremosProofs

/-- Whether `impl` is the code that Lean generates for `name`, the function that
returns the index of a value's constructor. -/
def isGeneratedCtorIdx (env : Environment) (name impl : Name) : Bool :=
  (isCtorIdxCore? env name).isSome && impl == name.str "_impl"

run_cmd do
  let env ← getEnv
  let mut errors : Array MessageData := #[]
  for module in forbiddenImports do
    if env.header.moduleNames.contains module then
      errors := errors.push m!"the proofs import {module}"
  let mut audited := 0
  let mut theorems := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless isAudited module do continue
    for name in data.constNames, info in data.constants do
      audited := audited + 1
      if info matches .thmInfo _ then theorems := theorems + 1
      for ax in ← collectAxioms name do
        unless allowedAxioms.contains ax do
          errors := errors.push m!"{name} depends on the axiom {ax}"
      if isExtern env name then
        errors := errors.push m!"{name} is @[extern]"
      if let some impl := Compiler.getImplementedBy? env name then
        unless info matches .opaqueInfo _ || isGeneratedCtorIdx env name impl do
          errors := errors.push m!"{name} is @[implemented_by {impl}]"
  if audited == 0 then
    errors := errors.push m!"no declarations were found to audit"
  unless errors.isEmpty do
    throwError m!"the audit failed:{indentD (.joinSep errors.toList "\n")}"
  logInfo m!"audited {audited} declarations, {theorems} of them theorems"

end EremosAudit
