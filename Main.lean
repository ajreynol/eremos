import Eremos.Script

/-!
# The command line

`eremos [--steps N] [--engine NAME] [FILE]` runs an SMT-LIB script from a file or from standard
input.
-/

def usage : String := s!"usage: eremos [--steps N] [--engine NAME] [FILE]

Run the SMT-LIB script in FILE, or in standard input if there is no FILE.

  --steps N      give up on a problem after N steps (default {({} : Eremos.Limits).steps})
  --engine NAME  use one engine only: {", ".intercalate (Eremos.engines.map (·.name))}"

structure Options where
  limits : Eremos.Limits := {}
  file : Option String := none

def parse : List String → Options → Option Options
  | [], o => some o
  | "--steps" :: n :: rest, o => do parse rest { o with limits.steps := ← n.toNat? }
  | "--engine" :: name :: rest, o =>
    if Eremos.engines.any (·.name == name) then parse rest { o with limits.engine := some name }
    else none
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

def main (args : List String) : IO UInt32 := do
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
  let print (line : String) : IO Unit := do
    stdout.putStrLn line
    stdout.flush
  let ok ← Eremos.Script.run input options.limits print fun reason =>
    IO.eprintln s!"eremos: {reason}"
  return if ok then 0 else 1
