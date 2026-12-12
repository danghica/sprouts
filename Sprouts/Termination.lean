import Sprouts.Preservation

namespace Sprouts

theorem incidence_sum (es : List Edge) (size : Nat)
    (h : ∀ e ∈ es, e.source < size ∧ e.target < size) :
    (∑ v ∈ Finset.range size, (es.map (·.incidence v)).sum) = 2*es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have he := h e (by simp)
    have hi : (∑ v ∈ Finset.range size, e.incidence v) = 2 := by
      simp [Edge.incidence, Finset.sum_add_distrib,he.1,he.2]
    rw [hi,ih (fun e he => h e (by simp [he]))]
    simp; omega

def remainingLives (b : Board) : Nat := ∑ v ∈ Finset.range b.spots.length, (3 - degree b v)

theorem remainingLives_eq (hends : ∀ e ∈ b.edges,
    e.source < b.spots.length ∧ e.target < b.spots.length)
    (hdegrees : ∀ v < b.spots.length, degree b v ≤ 3) :
    (remainingLives b : Int) = lives b := by
  have hterm : ∀ v ∈ Finset.range b.spots.length,
      ((3-degree b v : Nat) : Int) = 3-(degree b v : Int) := by
    intro v hv
    exact_mod_cast Nat.cast_sub (hdegrees v (Finset.mem_range.mp hv))
  have hdNat : (∑ v ∈ Finset.range b.spots.length, degree b v) = 2*b.edges.length :=
    incidence_sum b.edges b.spots.length hends
  have hd : (∑ v ∈ Finset.range b.spots.length, (degree b v : Int)) = 2*(b.edges.length : Int) := by
    exact_mod_cast hdNat
  unfold remainingLives
  rw [Nat.cast_sum,Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,hd]
  simp [lives]
  ring

theorem insert_valid_endpoints (hb : BoardWF b) (h : LegalMove b m) :
    ∀ e ∈ (insertMove b m).edges,
      e.source < (insertMove b m).spots.length ∧ e.target < (insertMove b m).spots.length := by
  intro e he
  rw [insert_spot_count]
  simp only [insertMove, List.mem_append, List.mem_cons, List.not_mem_nil,or_false] at he
  rcases he with he | rfl | rfl
  · have hh := hb.2.1 e he
    have hu := hh.1
    have hv := hh.2.1
    exact ⟨by omega,by omega⟩
  · exact ⟨by simpa using Nat.lt.step h.endpoints.1,by simp⟩
  · exact ⟨by simp,by simpa using Nat.lt.step h.endpoints.2⟩

theorem legal_successor_has_a_life (hb : BoardWF b) (h : LegalMove b m) :
    1 ≤ lives (insertMove b m) := by
  have hle : 1 ≤ remainingLives (insertMove b m) := by
    have hh := Finset.single_le_sum (f := fun v => 3-degree (insertMove b m) v)
      (fun v (_ : v ∈ Finset.range (insertMove b m).spots.length) => Nat.zero_le _)
      (show b.spots.length ∈ Finset.range (insertMove b m).spots.length by simp [insert_spot_count])
    dsimp only at hh
    rw [new_spot_degree hb h] at hh
    exact hh
  rw [← remainingLives_eq (insert_valid_endpoints hb h) (all_degrees_bounded hb h)]
  exact_mod_cast hle

/-- A play requires only legal moves. Intermediate well-formedness follows from
the initial board and geometric preservation; it is not an extra premise. -/
inductive Play : Nat → Board → Board → Prop where
  | zero (b : Board) : Play 0 b b
  | step : Play count initial b → LegalMove b m →
      Play (count+1) initial (insertMove b m)

theorem play_preserves_board (h : Play count initial final) (hb : BoardWF initial) :
    BoardWF final := by
  induction h with
  | zero => exact hb
  | step _ hm ih => exact legal_insert_preserves_board (ih hb) hm

theorem play_lives (h : Play count initial final) :
    lives final = lives initial - (count : Int) := by
  induction h with
  | zero => simp
  | step _ _ ih => rw [lives_decrease,ih]; push_cast; ring

theorem play_bound (h : Play count initial final) (hb : BoardWF initial)
    (he : initial.edges = [])
    (hn : 0 < initial.spots.length) : count ≤ 3*initial.spots.length-1 := by
  cases h with
  | zero => omega
  | @step n _ b m history hm =>
    have hl := legal_successor_has_a_life (play_preserves_board history hb) hm
    have ht : lives (insertMove b m) = 3*(initial.spots.length : Int)-(n+1 : Nat) := by
      have hh := play_lives (Play.step history hm)
      simpa only [lives,he,List.length_nil,Nat.cast_zero,mul_zero,sub_zero] using hh
    rw [ht] at hl
    omega

theorem no_infinite_legal_play (boards : Nat → Board) (moves : Nat → Move)
    (hb : BoardWF (boards 0))
    (he : (boards 0).edges = []) (hn : 0 < (boards 0).spots.length)
    (hstep : ∀ k, LegalMove (boards k) (moves k) ∧
      boards (k+1) = insertMove (boards k) (moves k)) : False := by
  have history : ∀ k, Play k (boards 0) (boards k) := by
    intro k
    induction k with
    | zero => exact .zero _
    | succ k ih =>
      have hh := hstep k
      rw [hh.2]
      exact .step ih hh.1
  have bound := play_bound (history (3*(boards 0).spots.length)) hb he hn
  omega

end Sprouts
