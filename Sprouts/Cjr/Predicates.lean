import Sprouts.Cjr.Pure
import Sprouts.Rules

namespace Sprouts.Cjr
open _root_.Cjr

instance : Add Num := ⟨Num.add⟩
instance : Sub Num := ⟨Num.sub⟩
instance : Mul Num := ⟨Num.mul⟩
instance (n : Nat) : OfNat Num n := ⟨.int n⟩

def arg := Num.arg
def eq := Test.eq
def le := Test.le
def both := Test.both
def either := Test.either
def lt (a b : Num) : Test := .neg (le b a)
def ne (a b : Num) : Test := .neg (eq a b)
def all : List Test → Test
  | [] => eq 0 0
  | x :: xs => both x (all xs)

/-- u, v, degree(u), degree(v). Bounds also reject malformed degrees. -/
def capacity : Test := all [
  le 0 (arg 2), le (arg 2) 3, le 0 (arg 3), le (arg 3) 3,
  either (both (eq (arg 0) (arg 1)) (all [eq (arg 2) (arg 3), le (arg 2) 1]))
    (both (ne (arg 0) (arg 1)) (both (le (arg 2) 2) (le (arg 3) 2)))]

/-- An independent arithmetic statement, counting a loop twice. -/
def Capacity (u v du dv : Int) : Prop :=
  0 ≤ du ∧ du ≤ 3 ∧ 0 ≤ dv ∧ dv ≤ 3 ∧
  (if u = v then du = dv ∧ du + 2 ≤ 3 else du + 1 ≤ 3 ∧ dv + 1 ≤ 3)

instance (u v du dv : Int) : Decidable (Capacity u v du dv) := by
  unfold Capacity
  infer_instance

theorem capacity_spec (u v du dv : Int) :
    capacity.eval [u,v,du,dv] = true ↔ Capacity u v du dv := by
  by_cases h : u = v <;>
    simp [capacity, Test.eval, Num.eval, all, both, either, eq, le, ne, arg, Capacity, h] <;> omega

theorem capacity_valid : capacity.Valid 4 := by
  simp [capacity, all, both, either, eq, le, ne, arg, Test.Valid, Num.Valid]

theorem capacity_operational (u v du dv : Int) (s : State) :
    Evaluates (capacity.call [u,v,du,dv]) s
      (bv (decide (Capacity u v du dv))) s := by
  have hh := capacity_spec u v du dv
  have he : capacity.eval [u,v,du,dv] = decide (Capacity u v du dv) := by
    exact Bool.eq_iff_iff.mpr (by simpa using hh)
  simpa [he] using capacity.call_correct [u,v,du,dv] capacity_valid s

/-- Connect the production scalar test to the independent whole-board rule.
All unselected spots retain their degree; a repeated endpoint is counted twice. -/
theorem capacity_board_rule (hb : BoardWF b) (he : EndpointsExist b m) :
    capacity.eval [(m.source : Int),(m.target : Int),
      (degree b m.source : Int),(degree b m.target : Int)] = true ↔ HasCapacity b m := by
  rw [capacity_spec]
  have hs := hb.2.2.1 m.source he.1
  have ht := hb.2.2.1 m.target he.2
  constructor
  · intro h v hv
    have hd := hb.2.2.1 v hv
    unfold Capacity at h
    by_cases hsame : m.source = m.target
    · simp only [hsame, ↓reduceIte] at h
      by_cases hs' : m.target = v
      · subst v
        simp only [hsame, ↓reduceIte]
        omega
      · simpa [hsame, hs'] using hd
    · have hne : (m.source : Int) ≠ (m.target : Int) := by exact_mod_cast hsame
      simp only [if_neg hne] at h
      by_cases hs' : m.source = v
      · subst v
        simp only [↓reduceIte, if_neg (Ne.symm hsame), Nat.add_zero]
        omega
      · by_cases ht' : m.target = v
        · subst v
          simp only [if_neg hsame, Nat.add_zero, ↓reduceIte]
          omega
        · simpa [hs', ht'] using hd
  · intro h
    have h₁ := h m.source he.1
    have h₂ := h m.target he.2
    unfold Capacity
    by_cases hsame : m.source = m.target
    · simp only [hsame, ↓reduceIte] at h₁ h₂ hs ht ⊢
      exact ⟨by omega, by omega, by omega, by omega, trivial, by omega⟩
    · have hne : (m.source : Int) ≠ (m.target : Int) := by exact_mod_cast hsame
      simp only [if_neg hne]
      simp only [if_neg hsame, if_neg (Ne.symm hsame), ↓reduceIte, Nat.add_zero] at h₁ h₂
      omega

/-- phase, current turn, actor seat, expected revision, current revision. -/
def mayPlay : Test := all [eq (arg 0) 1, le 0 (arg 1), le (arg 1) 1,
  eq (arg 1) (arg 2), eq (arg 3) (arg 4)]

def MayPlay (phase turn actor expected revision : Int) : Prop :=
  phase = 1 ∧ 0 ≤ turn ∧ turn ≤ 1 ∧ actor = turn ∧ expected = revision

theorem mayPlay_spec (phase turn actor expected revision : Int) :
    mayPlay.eval [phase,turn,actor,expected,revision] = true ↔
      MayPlay phase turn actor expected revision := by
  simp only [mayPlay, Test.eval, Num.eval, all, both, eq, le, arg, MayPlay,
    Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ]
  tauto

theorem mayPlay_valid : mayPlay.Valid 5 := by
  simp [mayPlay, all, both, eq, le, arg, Test.Valid, Num.Valid]

def cross (ax ay bx by_ px py : Num) : Num :=
  (bx-ax)*(py-ay) - (by_-ay)*(px-ax)

def between (a b p : Num) : Test :=
  either (both (le a p) (le p b)) (both (le b p) (le p a))

/-- ax, ay, bx, by, px, py. Uses no division or floating arithmetic. -/
def pointOnSegment : Test := all [
  eq (cross (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)) 0,
  between (arg 0) (arg 2) (arg 4), between (arg 1) (arg 3) (arg 5)]

theorem pointOnSegment_valid : pointOnSegment.Valid 6 := by
  simp [pointOnSegment, all, eq, le, between, both, either, cross, arg, Test.Valid, Num.Valid, HSub.hSub, HMul.hMul, OfNat.ofNat]

def gridPoint (x y : Int) : Geometry.Point := ((x : ℚ), (y : ℚ))

theorem between_spec (a b p : Int) :
    ((a ≤ p ∧ p ≤ b) ∨ (b ≤ p ∧ p ≤ a)) ↔ min a b ≤ p ∧ p ≤ max a b := by
  omega

theorem pointOnSegment_spec (ax ay bx by_ px py : Int) :
    pointOnSegment.eval [ax,ay,bx,by_,px,py] = true ↔
      Geometry.OnSegment (gridPoint ax ay) (gridPoint bx by_) (gridPoint px py) := by
  rw [Geometry.onSegment_iff]
  simp only [pointOnSegment, all, eq, le, between, both, either, cross, arg,
    Test.eval, Num.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [between_spec, between_spec]
  dsimp [Geometry.orient, Geometry.InBox, gridPoint]
  norm_cast
  tauto

theorem pointOnSegment_operational (ax ay bx by_ px py : Int) (s : State) :
    ∃ result : Bool,
      Evaluates (pointOnSegment.call [ax,ay,bx,by_,px,py]) s (bv result) s ∧
      (result = true ↔ Geometry.OnSegment (gridPoint ax ay) (gridPoint bx by_) (gridPoint px py)) :=
  ⟨_, pointOnSegment.call_correct [ax,ay,bx,by_,px,py] pointOnSegment_valid s,
    pointOnSegment_spec ax ay bx by_ px py⟩

def segmentBefore (a b c d : Num) : Test := all [lt a c,lt a d,lt b c,lt b d]
def sameSide (a b : Num) : Test := either (both (lt 0 a) (lt 0 b)) (both (lt a 0) (lt b 0))

/-- ax,ay,bx,by,cx,cy,dx,dy. A strict separating-axis certificate. -/
def segmentsSeparated : Test :=
  either (segmentBefore (arg 0) (arg 2) (arg 4) (arg 6))
    (either (segmentBefore (arg 4) (arg 6) (arg 0) (arg 2))
    (either (segmentBefore (arg 1) (arg 3) (arg 5) (arg 7))
    (either (segmentBefore (arg 5) (arg 7) (arg 1) (arg 3))
      (either (sameSide (cross (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5))
                       (cross (arg 0) (arg 1) (arg 2) (arg 3) (arg 6) (arg 7)))
              (sameSide (cross (arg 4) (arg 5) (arg 6) (arg 7) (arg 0) (arg 1))
                       (cross (arg 4) (arg 5) (arg 6) (arg 7) (arg 2) (arg 3)))))))

def raysSafe : Test := either
  (ne (cross (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)) 0)
  (lt (((arg 2)-(arg 0))*((arg 4)-(arg 0)) + ((arg 3)-(arg 1))*((arg 5)-(arg 1))) 0)

theorem segmentsSeparated_valid : segmentsSeparated.Valid 8 := by
  simp [segmentsSeparated, segmentBefore, sameSide, all, both, either, eq, lt, le, cross, arg, Test.Valid, Num.Valid,
    HSub.hSub, HMul.hMul, OfNat.ofNat]

theorem raysSafe_valid : raysSafe.Valid 6 := by
  simp [raysSafe, either, ne, eq, lt, le, cross, arg, Test.Valid, Num.Valid,
    HAdd.hAdd, HSub.hSub, HMul.hMul, OfNat.ofNat]

theorem segmentBefore_spec (a b c d : Num) (xs : List Int) :
    (segmentBefore a b c d).eval xs = true ↔
      max (a.eval xs) (b.eval xs) < min (c.eval xs) (d.eval xs) := by
  simp [segmentBefore,all,both,lt,le,eq,Test.eval,Num.eval]
  tauto

theorem sameSide_spec (a b : Num) (xs : List Int) :
    (sameSide a b).eval xs = true ↔
      (0 < a.eval xs ∧ 0 < b.eval xs) ∨ (a.eval xs < 0 ∧ b.eval xs < 0) := by
  simp [sameSide,both,either,lt,le,Test.eval,Num.eval]

theorem segmentsSeparated_spec (ax ay bx by_ cx cy dx dy : Int) :
    segmentsSeparated.eval [ax,ay,bx,by_,cx,cy,dx,dy] = true ↔
      Geometry.Separated (gridPoint ax ay) (gridPoint bx by_) (gridPoint cx cy) (gridPoint dx dy) := by
  simp only [segmentsSeparated,either,Test.eval,Bool.or_eq_true,segmentBefore_spec,sameSide_spec]
  simp only [cross,arg,Num.eval,List.getD_cons_zero,List.getD_cons_succ]
  dsimp [Geometry.Separated,Geometry.orient,gridPoint]
  norm_cast
  tauto

theorem segmentsSeparated_sound (ax ay bx by_ cx cy dx dy : Int)
    (h : segmentsSeparated.eval [ax,ay,bx,by_,cx,cy,dx,dy] = true) :
    ¬ ∃ p, Geometry.OnSegment (gridPoint ax ay) (gridPoint bx by_) p ∧
      Geometry.OnSegment (gridPoint cx cy) (gridPoint dx dy) p :=
  Geometry.separated_sound ((segmentsSeparated_spec ax ay bx by_ cx cy dx dy).mp h)

theorem raysSafe_spec (ox oy ax ay bx by_ : Int) :
    raysSafe.eval [ox,oy,ax,ay,bx,by_] = true ↔
      Geometry.orient (gridPoint ox oy) (gridPoint ax ay) (gridPoint bx by_) ≠ 0 ∨
      Geometry.dot (gridPoint ox oy) (gridPoint ax ay) (gridPoint bx by_) < 0 := by
  simp only [raysSafe,either,ne,eq,lt,le,cross,arg,Test.eval,Num.eval,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,List.getD_cons_zero,
    List.getD_cons_succ,not_le]
  dsimp [Geometry.orient,Geometry.dot,gridPoint]
  norm_cast

theorem raysSafe_sound (ox oy ax ay bx by_ : Int)
    (h : raysSafe.eval [ox,oy,ax,ay,bx,by_] = true)
    (hp : Geometry.OnSegment (gridPoint ox oy) (gridPoint ax ay) p)
    (hq : Geometry.OnSegment (gridPoint ox oy) (gridPoint bx by_) p) : p = gridPoint ox oy := by
  have hc := (raysSafe_spec ox oy ax ay bx by_).mp h
  rcases hc with hc | hc
  · exact Geometry.independent_rays_meet_only_at_origin hc hp hq
  · exact Geometry.opposite_rays_meet_only_at_origin hc hp hq

end Sprouts.Cjr
