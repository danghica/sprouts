import Sprouts
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if (env.header.moduleNames[index.toNat]!).toString.startsWith "Sprouts" then
        match info with
        | .axiomInfo _ => throwError "Project-defined axiom: {name}"
        | .thmInfo _ => roots := roots.push name
        | _ => pure ()
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let extra := result.axioms.filter (fun a => !#[``propext, ``Quot.sound, ``Classical.choice].contains a)
  unless extra.isEmpty do throwError "Unexpected theorem dependencies: {extra}"
  logInfo m!"Audited {roots.size} Sprouts theorems; only standard Lean axioms are used."
