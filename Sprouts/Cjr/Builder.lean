import Sprouts.Cjr.Predicates
import Cjr.LinkedList.Export

/-! Convenience constructors only: all loops, allocations and decisions built
here become CJR AST nodes. No host-language gameplay computation is hidden here. -/
namespace Sprouts.Cjr.Build
open _root_.Cjr

def v := Expr.var
def n (i : Int) : Expr := .val (.lit (.int i))
def b (x : Bool) : Expr := .val (.lit (.bool x))
def unit : Expr := .val (.lit .unit)
def get (o : Expr) (i : Nat) : Expr := .fieldLoad o i
def set (o : Expr) (i : Nat) (x : Expr) : Expr := .fieldStore o i x
def call (f : String) (args : List Expr) : Expr :=
  .app (v f) (match args with | [arg] => arg | _ => .struct [] args)
def add (a b : Expr) := Expr.binOp .plus a b
def sub (a b : Expr) := Expr.binOp .minus a b
def mul (a b : Expr) := Expr.binOp .mul a b
def div (a b : Expr) := Expr.binOp .div a b
def rem (a b : Expr) := Expr.binOp .rem a b
def le (a b : Expr) := Expr.binOp .le a b
def eq (a b : Expr) := Expr.binOp .eq a b
def neg (x : Expr) : Expr := .ifE x (b false) (b true)
def lt (a b : Expr) := neg (le b a)
def and (a b : Expr) := Expr.binOp .and a b
def or (a b : Expr) : Expr := .ifE a (Build.b true) b
def all : List Expr → Expr
  | [] => b true
  | x :: xs => and x (all xs)
def seqs : List Expr → Expr
  | [] => unit
  | [x] => x
  | x :: xs => .seq x (seqs xs)
def bind (name : String) (value body : Expr) := Expr.letE (some name) value body
def scope (name : String) (value body : Expr) := Expr.varBind name value body
def binds (xs : List (String × Expr)) (body : Expr) : Expr :=
  xs.foldr (fun (name,value) rest => bind name value rest) body
def scopes (xs : List (String × Expr)) (body : Expr) : Expr :=
  xs.foldr (fun (name,value) rest => scope name value rest) body
def assign := Expr.assign
def loop := Expr.whileE
def cond := Expr.ifE
def node (xs : List Expr) : Expr := .new [] xs
def nil : Expr := call "empty" []
def cons (x xs : Expr) : Expr := call "cons" [x,xs]
def singleton (x : Expr) : Expr := cons x nil
def append (xs ys : Expr) : Expr := call "append" [xs,ys]
def item (xs i : Expr) : Expr := call "listAt" [xs,i]
def len (xs : Expr) : Expr := call "length" [xs]
def fn (name : String) (args : List (String × String)) (ret : String) (body : Expr) : Cangjie.Fn :=
  match args with
  | [] => {name, ret, body}
  | [(arg,ty)] => {name, ret, body, arg := some arg, tys := [ty]}
  | _ => {
      name, ret, arg := some "args", tys := args.map Prod.snd
      body := (args.zipIdx).foldr (fun ((arg,_),i) e =>
        bind arg (.structLoad (v "args") i) e) body }

end Sprouts.Cjr.Build
