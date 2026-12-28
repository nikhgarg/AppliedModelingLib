import Lake
import Lake.Load.Toml
import Lean.Elab.ParseImportsFast

/-!
# Select CI builds from committed module headers

Use Lake's configuration, module ownership and import reader. This schedules
builds only. The evidence checks still use elaborated modules.
-/

open Lean Lake System

private def owner? (pkg : Package) (path : String) : IO (Option Lake.Module) := do
  let mut found := none
  for lib in pkg.leanLibs do
    let dir := lib.config.srcDir.normalize.toString
    let some rel := if dir == "." then some path else
      (path.dropPrefix? (dir ++ "/")).map (·.toString) | continue
    if let some mod := lib.findModuleBySrc? (lib.srcDir / rel) then
      if found.isSome || mod.leanFile != lib.srcDir / rel then
        throw <| IO.userError s!"Ambiguous Lake source: {path}"
      found := some mod
  return found

private structure Route where
  path : String
  blob : String
  target : String
  imports : Array String
  deriving ToJson

def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "Expected a snapshot directory"
  let dir : FilePath := root
  let some pkg ← (loadTomlConfig {
      lakeEnv := default, wsDir := dir, relConfigFile := "lakefile.toml"
    }).toBaseIO | throw <| IO.userError "Cannot load Lake configuration"
  unless pkg.config.srcDir.normalize.toString == "." do
    throw <| IO.userError "Expected the default package source directory"
  let input ← IO.FS.readFile (dir / "sources.json")
  let .ok sources := Json.parse input >>= fromJson? (α := Array (String × String))
    | throw <| IO.userError "Invalid source inventory"
  let mut routes : Array Route := #[]
  for (path, blob) in sources do
    let mod ← owner? pkg path
    let target := mod.map (·.lib.name.toString) |>.getD ""
    let header ← parseImports' (← IO.FS.readFile (dir / blob)) path
    let mut imports := #[]
    for dep in header.imports do
      let libs := pkg.leanLibs.filter (·.isBuildableModule dep.module)
      if libs.size > 1 then
        throw <| IO.userError s!"Ambiguous Lake import: {dep.module}"
      if let some lib := libs[0]? then
        imports := imports.push lib.name.toString
    routes := routes.push {path, blob, target, imports}
  IO.println (toJson routes).compress
