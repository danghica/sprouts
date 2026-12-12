import Sprouts.Termination

namespace Sprouts

theorem edgeless_board_wf (spots : List Geometry.Point) (h : spots.Nodup) :
    BoardWF ⟨spots, []⟩ := by
  simp [BoardWF, degree, h]

theorem play_spot_count (h : Play count initial final) :
    final.spots.length = initial.spots.length + count := by
  induction h with
  | zero => simp
  | step _ _ ih => rw [insert_spot_count, ih]; omega

theorem play_edge_count (h : Play count initial final) :
    final.edges.length = initial.edges.length + 2*count := by
  induction h with
  | zero => simp
  | step _ _ ih => rw [insert_edge_count, ih]; omega

/-- These are mathematical play bounds, independent of the game's stored
`count` field and of the terminal detector. -/
theorem supported_play_bounds (h : Play count initial final) (hb : BoardWF initial)
    (he : initial.edges = []) (hn : 1 ≤ initial.spots.length)
    (hmax : initial.spots.length ≤ 6) :
    count ≤ 17 ∧ final.spots.length ≤ 23 ∧ final.edges.length ≤ 34 := by
  have hm := play_bound h hb he hn
  have hs := play_spot_count h
  have hedges := play_edge_count h
  simp only [he, List.length_nil, Nat.zero_add] at hedges
  omega

/-- Size arithmetic for the subdivision/frame construction, provided its bridge
count is bounded by the initial number of components. This does not assert that
the implementation satisfies that representation invariant. -/
theorem layout_size_bound (initial moves bridges : Nat)
    (hi : 1 ≤ initial) (hn : initial ≤ 6) (hm : moves ≤ 3*initial-1)
    (hb : bridges ≤ initial) : initial + 3*moves + 3 + bridges ≤ 66 := by omega

namespace NativeBounds

variable {a b c d x : Int}

def Coordinate (x : Int) : Prop := 0 ≤ x ∧ x ≤ 256
def Signed64 (x : Int) : Prop := -(2^63) ≤ x ∧ x < 2^63

theorem difference (ha : Coordinate a) (hb : Coordinate b) : |a-b| ≤ 256 := by
  unfold Coordinate at ha hb
  rw [abs_le]; omega

theorem product (ha : |a| ≤ 256) (hb : |b| ≤ 256) : |a*b| ≤ 65536 := by
  rw [abs_mul]
  calc
    |a| * |b| ≤ 256*256 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    _ = 65536 := by norm_num

theorem determinant (ha : |a| ≤ 256) (hb : |b| ≤ 256)
    (hc : |c| ≤ 256) (hd : |d| ≤ 256) : |a*b-c*d| ≤ 131072 := by
  calc
    |a*b-c*d| ≤ |a*b|+|c*d| := abs_sub _ _
    _ ≤ 131072 := by linarith [product ha hb, product hc hd]

theorem dot (ha : |a| ≤ 256) (hb : |b| ≤ 256)
    (hc : |c| ≤ 256) (hd : |d| ≤ 256) : |a*b+c*d| ≤ 131072 := by
  calc
    |a*b+c*d| ≤ |a*b|+|c*d| := abs_add_le _ _
    _ ≤ 131072 := by linarith [product ha hb, product hc hd]

theorem scalar_signed64 (h : |x| ≤ 131072) : Signed64 x := by
  have := abs_le.mp h
  norm_num [Signed64]
  omega

/-- Every subtraction, multiplication and final sum/subtraction used by the
scalar geometry predicates fits in native signed 64-bit arithmetic, once all
input coordinates have passed the grid range check. -/
theorem geometry_arithmetic (ha : Coordinate ax) (ha' : Coordinate ay)
    (hb : Coordinate bx) (hb' : Coordinate by_)
    (hp : Coordinate px) (hp' : Coordinate py) :
    Signed64 (bx-ax) ∧ Signed64 (by_-ay) ∧
    Signed64 (px-ax) ∧ Signed64 (py-ay) ∧
    Signed64 ((bx-ax)*(py-ay)) ∧ Signed64 ((by_-ay)*(px-ax)) ∧
    Signed64 ((bx-ax)*(py-ay)-(by_-ay)*(px-ax)) ∧
    Signed64 ((bx-ax)*(px-ax)) ∧ Signed64 ((by_-ay)*(py-ay)) ∧
    Signed64 ((bx-ax)*(px-ax)+(by_-ay)*(py-ay)) := by
  have h₁ := difference hb ha
  have h₂ := difference hb' ha'
  have h₃ := difference hp ha
  have h₄ := difference hp' ha'
  refine ⟨scalar_signed64 (by omega), scalar_signed64 (by omega),
    scalar_signed64 (by omega), scalar_signed64 (by omega),
    scalar_signed64 (by linarith [product h₁ h₄]),
    scalar_signed64 (by linarith [product h₂ h₃]),
    scalar_signed64 (determinant h₁ h₄ h₂ h₃),
    scalar_signed64 (by linarith [product h₁ h₃]),
    scalar_signed64 (by linarith [product h₂ h₄]),
    scalar_signed64 (dot h₁ h₃ h₂ h₄)⟩

end NativeBounds
end Sprouts
