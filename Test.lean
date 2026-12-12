import Sprouts

open Cjr

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def invoke (name : String) (args : List Expr) : Expr := Id.run do
  let some f := Sprouts.Cjr.Engine.functions.find? (·.name == name)
    | return .val (.lit .unit)
  let argument := if f.tys.length = 1 then args.headD (.val (.lit .unit)) else .struct [] args
  return .app (.val (.recE (some name) f.arg f.body)) argument

def readInts : Nat → State → Val → Except String (List Int)
  | 0,_,_ => .error "Cyclic or oversized represented list"
  | fuel+1,s,.lit (.obj p) => do
    let some (.lit (.bool present)) := s.obj.lookup (⟨p⟩,0) | throw "Missing list tag"
    if !present then return []
    let some (.lit (.int x)) := s.obj.lookup (⟨p⟩,1) | throw "Missing list value"
    let some tail := s.obj.lookup (⟨p⟩,2) | throw "Missing list tail"
    return x :: (← readInts fuel s tail)
  | _,_,_ => .error "Expected list reference"

def check (ok : Bool) (description : String) : IO Unit :=
  unless ok do throw (IO.userError description)

def main : IO Unit := do
  let n := fun x => Expr.val (.lit (.int x))
  for u in [0,1] do
    for v in [0,1] do
      for du in List.range 5 do
        for dv in List.range 5 do
          let xs := [u,v,Int.ofNat du,Int.ofNat dv]
          let expected := decide (Sprouts.Cjr.Capacity u v du dv)
          match run 10000 (Sprouts.Cjr.capacity.call xs) stateInit with
          | .done (.lit (.bool actual)) t =>
            check (actual == expected) "Capacity interpreter/reference mismatch"
            check (t.next == stateInit.next) "Scalar predicate allocated memory"
          | _ => throw (IO.userError "Capacity interpreter stuck or timed out")
  let identity := Cjr.LinkedList.ofList (List.replicate 32 1)
  let game := invoke "createGame" [n 1,identity]
  let moves := Expr.letE (some "g") game
    (invoke "enumerateMoves" [.var "g",n (-1),n (-1)])
  match run 1000000 moves stateInit with
  | .done value state =>
    let values ← match readInts 100 state value with
      | .ok xs => pure xs
      | .error message => throw (IO.userError message)
    check (values == [0,0,0,0,0,0,0,0,0,0,0,0,0,1]) "One-spot move enumeration mismatch"
  | .stuck _ _ => throw (IO.userError "CJR enumerator got stuck")
  | .timeout _ _ => throw (IO.userError "CJR enumerator exhausted test fuel")
  IO.println "CJR interpreter checks passed: 100 capacity cases and a heap-allocated game with complete one-spot move enumeration."
