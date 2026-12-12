import Cjr.Execution
import Cjr.Cangjie.Emit
import Mathlib.Tactic

/-! A small proof-producing frontend for *actual* CJR scalar expressions. The
induction below establishes a small-step evaluation derivation for every compiled
expression, in an arbitrary caller heap, without assuming interpreter fuel. -/
namespace Sprouts.Cjr
open _root_.Cjr

inductive Num where
  | arg (index : Nat)
  | int (value : Int)
  | add (a b : Num)
  | sub (a b : Num)
  | mul (a b : Num)
  deriving Repr

inductive Test where
  | le (a b : Num)
  | eq (a b : Num)
  | both (a b : Test)
  | either (a b : Test)
  | neg (a : Test)
  deriving Repr

def Num.eval (xs : List Int) : Num → Int
  | .arg i => xs.getD i 0
  | .int x => x
  | .add a b => a.eval xs + b.eval xs
  | .sub a b => a.eval xs - b.eval xs
  | .mul a b => a.eval xs * b.eval xs

def Num.Valid (n : Nat) : Num → Prop
  | .arg i => i < n
  | .int _ => True
  | .add a b | .sub a b | .mul a b => a.Valid n ∧ b.Valid n

def Test.eval (xs : List Int) : Test → Bool
  | .le a b => decide (a.eval xs ≤ b.eval xs)
  | .eq a b => decide (a.eval xs = b.eval xs)
  | .both a b => a.eval xs && b.eval xs
  | .either a b => a.eval xs || b.eval xs
  | .neg a => !(a.eval xs)

def Test.Valid (n : Nat) : Test → Prop
  | .le a b | .eq a b => a.Valid n ∧ b.Valid n
  | .both a b | .either a b => a.Valid n ∧ b.Valid n
  | .neg a => a.Valid n

def iv (x : Int) : Val := .lit (.int x)
def bv (x : Bool) : Val := .lit (.bool x)
def pack (xs : List Int) : Val := .struct (xs.map iv)

def Num.code (args : Expr) : Num → Expr
  | .arg i => .structLoad args i
  | .int x => .val (iv x)
  | .add a b => .binOp .plus (a.code args) (b.code args)
  | .sub a b => .binOp .minus (a.code args) (b.code args)
  | .mul a b => .binOp .mul (a.code args) (b.code args)

def Test.code (args : Expr) : Test → Expr
  | .le a b => .binOp .le (a.code args) (b.code args)
  | .eq a b => .binOp .eq (a.code args) (b.code args)
  | .both a b => .binOp .and (a.code args) (b.code args)
  | .either a b => .ifE (a.code args) (.val (bv true)) (b.code args)
  | .neg a => .ifE (a.code args) (.val (bv false)) (.val (bv true))

theorem Num.code_correct (e : Num) (xs : List Int) (h : e.Valid xs.length) (s : State) :
    Evaluates (e.code (.val (pack xs))) s (iv (e.eval xs)) s := by
  induction e with
  | arg i =>
    apply Evaluates.struct_field
    simp only [List.getElem?_map]
    rw [List.getElem?_eq_getElem (show i < xs.length from h)]
    simp [Num.eval, List.getD, List.getElem?_eq_getElem (show i < xs.length from h)]
  | int x => exact Evaluates.value _ _
  | add a b ha hb => exact Evaluates.binop (ha h.1) (hb h.2) (by rfl)
  | sub a b ha hb => exact Evaluates.binop (ha h.1) (hb h.2) (by rfl)
  | mul a b ha hb => exact Evaluates.binop (ha h.1) (hb h.2) (by rfl)

theorem Test.code_correct (e : Test) (xs : List Int) (h : e.Valid xs.length) (s : State) :
    Evaluates (e.code (.val (pack xs))) s (bv (e.eval xs)) s := by
  induction e with
  | le a b => exact Evaluates.binop (a.code_correct xs h.1 s) (b.code_correct xs h.2 s) (by rfl)
  | eq a b => exact Evaluates.binop (a.code_correct xs h.1 s) (b.code_correct xs h.2 s) (by rfl)
  | both a b ha hb => exact Evaluates.binop (ha h.1) (hb h.2) (by rfl)
  | either a b ha hb =>
    cases he : a.eval xs
    · exact Evaluates.if_false (by simpa [he] using ha h.1) (by simpa [Test.eval, he] using hb h.2)
    · exact Evaluates.if_true (by simpa [he] using ha h.1) (by simpa [Test.eval, he] using Evaluates.value (bv true) s)
  | neg a ha =>
    cases he : a.eval xs
    · exact Evaluates.if_false (by simpa [he] using ha h) (by simpa [Test.eval, he] using Evaluates.value (bv true) s)
    · exact Evaluates.if_true (by simpa [he] using ha h) (by simpa [Test.eval, he] using Evaluates.value (bv false) s)

theorem Num.code_subst (e : Num) (v : Val) :
    substitute "args" (.immutable v) (e.code (.var "args")) = e.code (.val v) := by
  induction e <;> simp_all [Num.code, substitute, iv, substituteVal, replacementExpr]

theorem Test.code_subst (e : Test) (v : Val) :
    substitute "args" (.immutable v) (e.code (.var "args")) = e.code (.val v) := by
  induction e <;> simp_all [Test.code, substitute, bv, substituteVal, Num.code_subst]

def Test.fn (e : Test) : Val := .recE none (some "args") (e.code (.var "args"))
def Test.call (e : Test) (xs : List Int) : Expr := .app (.val e.fn) (.val (pack xs))

theorem Test.call_correct (e : Test) (xs : List Int) (h : e.Valid xs.length) (s : State) :
    Evaluates (e.call xs) s (bv (e.eval xs)) s := by
  apply Steps.cons (show Step (e.call xs) s
    (subst "args" (pack xs) (e.code (.var "args"))) s from rfl)
  change Evaluates (substitute "args" (.immutable (pack xs)) (e.code (.var "args"))) s _ s
  rw [e.code_subst]
  exact e.code_correct xs h s

theorem Test.call_terminates (e : Test) (xs : List Int) (h : e.Valid xs.length) (s : State) :
    ∃ fuel, run fuel (e.call xs) s = .done (bv (e.eval xs)) s :=
  evaluates_run (e.call_correct xs h s)

theorem Test.call_all_results (e : Test) (xs : List Int) (h : e.Valid xs.length)
    (he : Evaluates (e.call xs) s v t) : v = bv (e.eval xs) ∧ t = s := by
  obtain ⟨hv, ht⟩ := evaluates_unique he (e.call_correct xs h s)
  exact ⟨hv, ht⟩

theorem Test.call_no_stuck (e : Test) (xs : List Int) (h : e.Valid xs.length)
    (he : Steps (e.call xs) s rest t) (hn : step rest t = none) :
    rest = .val (bv (e.eval xs)) ∧ t = s := by
  have hc := e.call_correct xs h s
  obtain ⟨he', ht⟩ := steps_terminal_unique he hn _ _ hc (value_stuck _ _)
  exact ⟨he', ht⟩

theorem Num.code_correct_with_args (e : Num) (xs : List Int) (h : e.Valid xs.length)
    (ha : Evaluates args s (pack xs) s) :
    Evaluates (e.code args) s (iv (e.eval xs)) s := by
  induction e with
  | arg i =>
    apply steps_trans (steps_under (.structLoadCtx i) ha)
    exact Num.code_correct (.arg i) xs h s
  | int x => exact Evaluates.value _ _
  | add a b ha' hb' => exact Evaluates.binop (ha' h.1) (hb' h.2) (by rfl)
  | sub a b ha' hb' => exact Evaluates.binop (ha' h.1) (hb' h.2) (by rfl)
  | mul a b ha' hb' => exact Evaluates.binop (ha' h.1) (hb' h.2) (by rfl)

theorem Test.code_correct_with_args (e : Test) (xs : List Int) (h : e.Valid xs.length)
    (ha : Evaluates args s (pack xs) s) :
    Evaluates (e.code args) s (bv (e.eval xs)) s := by
  induction e with
  | le a b => exact Evaluates.binop (a.code_correct_with_args xs h.1 ha) (b.code_correct_with_args xs h.2 ha) (by rfl)
  | eq a b => exact Evaluates.binop (a.code_correct_with_args xs h.1 ha) (b.code_correct_with_args xs h.2 ha) (by rfl)
  | both a b ha' hb' => exact Evaluates.binop (ha' h.1) (hb' h.2) (by rfl)
  | either a b ha' hb' =>
    cases he : a.eval xs
    · exact Evaluates.if_false (by simpa [he] using ha' h.1) (by simpa [Test.eval,he] using hb' h.2)
    · exact Evaluates.if_true (by simpa [he] using ha' h.1) (by simpa [Test.eval,he] using Evaluates.value (bv true) s)
  | neg a ha' =>
    cases he : a.eval xs
    · exact Evaluates.if_false (by simpa [he] using ha' h) (by simpa [Test.eval,he] using Evaluates.value (bv true) s)
    · exact Evaluates.if_true (by simpa [he] using ha' h) (by simpa [Test.eval,he] using Evaluates.value (bv false) s)

theorem literal_struct (vs todo : List Val) (s : State) :
    Evaluates (.struct vs (todo.map Expr.val)) s (.struct (vs ++ todo)) s := by
  induction todo generalizing vs with
  | nil => simpa using Evaluates.struct_nil vs s
  | cons x xs ih =>
    apply Evaluates.struct_cons (Evaluates.value x s)
    simpa [List.append_assoc] using ih (vs ++ [x])

theorem literal_pack (xs : List Int) (s : State) :
    Evaluates (.struct [] (xs.map (fun x => Expr.val (iv x)))) s (pack xs) s := by
  simpa [pack,List.map_map,Function.comp_def] using literal_struct [] (xs.map iv) s

theorem unpack_step (vs : List Val) (i : Nat) (x : String) (body : Expr) (s : State)
    (h : vs[i]? = some value) :
    Steps (.letE (some x) (.structLoad (.val (.struct vs)) i) body) s
      (subst x value body) s := by
  apply steps_trans (steps_under (.letCtx (some x) body) (Evaluates.struct_field vs h s))
  exact .cons (by rfl) .refl

end Sprouts.Cjr
