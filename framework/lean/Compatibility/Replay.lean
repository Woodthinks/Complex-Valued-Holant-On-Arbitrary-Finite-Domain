import Lean.CoreM
import Lean.Replay

open Lean

/-- Replay the project's checked declarations using a single environment containing
only external imports. The source module list is in topological order. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [dir] := args | throw <| IO.userError "expected manifest directory"
  let ext ← IO.FS.lines (dir ++ "/external.txt")
  let mods ← IO.FS.lines (dir ++ "/modules.txt")
  let imp := ext.map fun n => ({module := n.toName} : Import)
  let (_, st) ← importModulesCore imp |>.run
  let base ← finalizeImport st imp {} 0 false false (isModule := true)
  let mut env := base.toKernelEnv
  let mut count := 0
  let mut finished := 0
  let out ← IO.getStdout
  for m in mods do
    let file ← findOLean m.toName
    if ← (System.FilePath.mk (file.toString ++ ".private")).pathExists then
      throw <| IO.userError s!"expected an ordinary single-part olean for {m}"
    let parts ← readModuleDataParts #[file]
    if h : parts.size = 0 then throw <| IO.userError "missing olean" else
    let data := parts[0].1
    if data.constNames.size != data.constants.size then
      throw <| IO.userError s!"inconsistent constant names in {m}"
    let mut next : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"unexpected axiom: {n}"
      if ci.isUnsafe || ci.isPartial then continue
      next := next.insert n ci
    try
      env ← env.replay next
    catch e =>
      IO.eprintln s!"failed on {m}"
      throw e
    count := count + next.size
    finished := finished + 1
    if finished % 250 == 0 then
      out.putStrLn s!"{finished}/{mods.size} modules, {count} declarations"
      out.flush
  if finished != mods.size || count == 0 then
    throw <| IO.userError "empty or incomplete replay"
  out.putStrLn s!"PASS {finished} modules, {count} kernel declarations"
  out.flush
