import Sprouts.Preservation

/-! Concrete witnesses ensure that the geometric rules admit both loops and
connections between distinct spots. These use the independent definitions. -/
namespace Sprouts.Examples
open Geometry

def diamond : Polyline := [(0,0),(1,1),(2,0),(1,-1),(0,0)]

theorem diamond_simple : SimpleCurve diamond := by
  constructor
  · intro s hs
    simp [segments, diamond] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  · intro i j s t hi hj hij p hp hq
    have hi' := List.getElem?_eq_some_iff.mp hi |>.1
    have hj' := List.getElem?_eq_some_iff.mp hj |>.1
    norm_num [segments, diamond] at hi' hj'
    interval_cases i <;> interval_cases j <;> norm_num at hij
    all_goals
      norm_num [segments, diamond] at hi hj
      subst s; subst t
      have hh := (onSegment_iff _ _ _).mp hp
      have hh' := (onSegment_iff _ _ _).mp hq
      norm_num [orient, InBox] at hh hh'
      norm_num [segments, diamond]
    all_goals first
      | apply Prod.ext <;> dsimp <;> linarith
      | exfalso; linarith

def loopBoard : Board := ⟨[(0,0)], []⟩
def loopMove : Move := ⟨0, 0, diamond, 2⟩

theorem loop_legal : LegalMove loopBoard loopMove := by
  constructor
  · norm_num [EndpointsExist, loopBoard, loopMove]
  · intro v hv
    have he : v = 0 := by norm_num [loopBoard] at hv; omega
    subst v
    norm_num [degree, loopBoard, loopMove]
  · norm_num [MarkerInterior, Move.newSpot, loopBoard, loopMove, diamond]
  · norm_num [CurveEndpoints, loopBoard, loopMove, diamond]
  · exact diamond_simple
  · simp [AvoidsOldLines, loopBoard]
  · intro p hp _
    simp only [loopBoard, List.mem_singleton] at hp
    subst p
    exact Or.inl rfl

theorem loop_result_well_formed : BoardWF (insertMove loopBoard loopMove) := by
  apply legal_insert_preserves_board _ loop_legal
  simp [BoardWF, loopBoard, degree]

def joiningBoard : Board := ⟨[(0,0),(2,0)], []⟩
def joiningMove : Move := ⟨0, 1, diamond.take 3, 1⟩

theorem joining_legal : LegalMove joiningBoard joiningMove := by
  constructor
  · norm_num [EndpointsExist, joiningBoard, joiningMove]
  · intro v hv
    norm_num [joiningBoard] at hv
    interval_cases v <;> norm_num [degree, joiningBoard, joiningMove]
  · norm_num [MarkerInterior, Move.newSpot, joiningBoard, joiningMove, diamond]
  · norm_num [CurveEndpoints, joiningBoard, joiningMove, diamond]
  · exact simple_take diamond_simple (k := 2) (by norm_num [diamond])
  · simp [AvoidsOldLines, joiningBoard]
  · intro p hp _
    simp [joiningBoard] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem joining_result_well_formed : BoardWF (insertMove joiningBoard joiningMove) := by
  apply legal_insert_preserves_board _ joining_legal
  norm_num [BoardWF, joiningBoard, degree]

end Sprouts.Examples
