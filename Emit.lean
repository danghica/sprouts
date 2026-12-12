import Sprouts.Cjr.Records

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def main (args : List String) : IO Unit := do
  let [output, entry] := args | throw (IO.userError "usage: emit-sprouts OUTPUT.cj ENTRY")
  let program := { Sprouts.Cjr.Records.program with
    main := Cjr.Expr.app (.var entry) (.struct [] []) }
  match Cjr.Cangjie.emit program with
  | .ok source => IO.FS.writeFile output source
  | .error errors => throw (IO.userError (String.intercalate "\n" errors))
