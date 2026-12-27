import Eremos.ProofPrinter
import Eremos.Script
import Eremos.Statistics
import Std.Async.Signal

/-!
# The command line

`eremos [OPTION]... [FILE]` runs an SMT-LIB script from a file or from standard input.
-/

def usage : String := s!"usage: eremos [OPTION]... [FILE]

Run the SMT-LIB script in FILE, or in standard input if there is no FILE.

  --steps N      give up on a problem after N steps (default {({} : Eremos.Limits).steps})
  --engine NAME  use one engine only: {", ".intercalate (Eremos.engines.map (·.name))}
  -o strategy    print a line for each step of the strategy: which engine runs, and what its parts do
  --stats        print statistics to standard error at the end, also when the program is told to stop
  --proof FILE   write a proof of the answer unsat to FILE, for Ethos (see proofs/eo/README.md)"

structure Options where
  limits : Eremos.Limits := {}
  file : Option String := none
  trace : Bool := false
  stats : Bool := false
  proof : Option String := none

def parse : List String → Options → Option Options
  | [], o => some o
  | "--steps" :: n :: rest, o => do parse rest { o with limits.steps := ← n.toNat? }
  | "--engine" :: name :: rest, o =>
    if Eremos.engines.any (·.name == name) then parse rest { o with limits.engine := some name }
    else none
  | "-o" :: "strategy" :: rest, o | "--output" :: "strategy" :: rest, o => parse rest { o with trace := true }
  | "--stats" :: rest, o => parse rest { o with stats := true }
  | "--proof" :: file :: rest, o => parse rest { o with proof := some file }
  | arg :: rest, o =>
    if o.file.isSome || (arg.startsWith "-" && arg != "-") then none
    else parse rest { o with file := some arg }

def readInput (file : String) : IO ByteArray := do
  if file == "-" then
    let stdin ← IO.getStdin
    let mut input := ByteArray.empty
    repeat
      let chunk ← stdin.read 65536
      if chunk.isEmpty then break
      input := input ++ chunk
    return input
  IO.FS.readBinFile file

/-- Do something when the program is told to stop, for example by `timeout`. The computation has a thread of its
own, so it does not have to notice that. The program then ends as if nothing had been done. -/
def whenStopped (act : IO Unit) : IO Unit := do
  for (signal, code) in [(Std.Async.Signal.sigterm, (143 : UInt8)), (.sigint, 130)] do
    let waiter ← Std.Async.Signal.Waiter.mk signal false
    let _ ← IO.mapTask (t := ← waiter.wait) fun _ => do
      act
      (IO.Process.exit code : IO Unit)

/-- Write a proof to a file. If the engine that refuted the problem does not say why, then the proof has one step
that says so. -/
def writeProof (file : String) (input : ByteArray) (proof : Option (Unit → Eremos.Proof)) : IO Unit := do
  let proof := (proof.map (· ())).getD (.todo {} "engine")
  match Eremos.ProofPrinter.print input proof with
  | .ok lines => IO.FS.withFile file .write fun h => do for line in lines do h.putStrLn line
  | .error e => IO.eprintln s!"eremos: no proof: {e}"

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoNanosNow
  if args == ["--help"] then
    IO.println usage
    return 0
  let some options := parse args {}
    | IO.eprintln usage
      return 2
  let input ← try readInput (options.file.getD "-") catch e =>
    IO.eprintln s!"eremos: {e}"
    return 2
  let stdout ← IO.getStdout
  let proof ← IO.mkRef (none : Option (Unit → Eremos.Proof))
  let print (line : String) : IO Unit := do
    stdout.putStrLn line
    stdout.flush
    if line == "unsat" then
      if let some file := options.proof then writeProof file input (← proof.get)
  let statistics ← IO.mkRef { file := options.file, start : Eremos.Statistics }
  let printStatistics (stopped : Bool) : IO Unit := do
    for line in (← statistics.get).lines (← IO.monoNanosNow) stopped do IO.eprintln line
  if options.stats then whenStopped (printStatistics true)
  let tell (e : Eremos.Event) : IO Unit := do
    if options.proof.isSome && e.proof.isSome then proof.set e.proof
    if options.trace || options.stats then
      let now ← IO.monoNanosNow
      if options.trace then
        if let some line := (← statistics.get).line e now then print line
      statistics.modify (·.add e now)
  let ok ← Eremos.Script.run input options.limits print (fun reason => IO.eprintln s!"eremos: {reason}") tell
  if options.stats then printStatistics false
  return if ok then 0 else 1
