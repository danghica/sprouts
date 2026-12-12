import Sprouts.Rules

/-! Geometric preservation for the independent paper rules. These proofs reason
about every point on every segment, rather than just stored vertices. -/
namespace Sprouts
open Geometry

theorem segment_at {path : Polyline} {i : Nat} {s : Point × Point} :
    (segments path)[i]? = some s ↔
      path[i]? = some s.1 ∧ path[i+1]? = some s.2 := by
  simp only [segments, List.getElem?_zip_eq_some, List.getElem?_tail]

theorem segments_length (path : Polyline) :
    (segments path).length = path.length - 1 := by
  simp [segments]

theorem segment_take {path : Polyline} {k i : Nat} {s : Point × Point}
    (h : (segments (path.take (k+1)))[i]? = some s) :
    i < k ∧ (segments path)[i]? = some s := by
  have hh := segment_at.mp h
  have hi := List.getElem?_eq_some_iff.mp hh.2 |>.1
  simp only [List.length_take] at hi
  have hik : i < k := by omega
  refine ⟨hik, segment_at.mpr ?_⟩
  simpa only [List.getElem?_take_of_lt (by omega : i < k+1),
    List.getElem?_take_of_lt (by omega : i+1 < k+1)] using hh

theorem segment_drop {path : Polyline} {k i : Nat} {s : Point × Point}
    (h : (segments (path.drop k))[i]? = some s) :
    (segments path)[k+i]? = some s := by
  apply segment_at.mpr
  simpa only [List.getElem?_drop, Nat.add_assoc] using segment_at.mp h

theorem onCurve_take {path : Polyline} {k : Nat} {p : Point}
    (h : OnCurve (path.take (k+1)) p) : OnCurve path p := by
  obtain ⟨s, hs, hp⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  exact ⟨s, List.mem_of_getElem? (segment_take hi).2, hp⟩

theorem onCurve_drop {path : Polyline} {k : Nat} {p : Point}
    (h : OnCurve (path.drop k) p) : OnCurve path p := by
  obtain ⟨s, hs, hp⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  exact ⟨s, List.mem_of_getElem? (segment_drop hi), hp⟩

theorem simple_take {path : Polyline} {k : Nat}
    (h : SimpleCurve path) (hk : k+1 < path.length) :
    SimpleCurve (path.take (k+1)) := by
  constructor
  · intro s hs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact h.1 s (List.mem_of_getElem? (segment_take hi).2)
  · intro i j s t hi hj hij p hp hq
    have hi' := segment_take hi
    have hj' := segment_take hj
    rcases h.2 i j s t hi'.2 hj'.2 hij p hp hq with hh | hh
    · exact Or.inl hh
    · have hl := segments_length path
      omega

theorem simple_drop {path : Polyline} {k : Nat}
    (h : SimpleCurve path) (hk : 0 < k) : SimpleCurve (path.drop k) := by
  constructor
  · intro s hs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact h.1 s (List.mem_of_getElem? (segment_drop hi))
  · intro i j s t hi hj hij p hp hq
    rcases h.2 (k+i) (k+j) s t (segment_drop hi) (segment_drop hj)
      (by omega) p hp hq with hh | hh
    · exact Or.inl ⟨by omega, hh.2⟩
    · omega

/-- The two pieces can meet only at the new marker or at the original loop
endpoint. This includes touches and overlap at non-vertex points. -/
theorem split_contacts {path : Polyline} {k : Nat} {p : Point}
    (h : SimpleCurve path) (hp : OnCurve (path.take (k+1)) p)
    (hq : OnCurve (path.drop k) p) :
    some p = path[k]? ∨ (some p = path.head? ∧ path.head? = path.getLast?) := by
  obtain ⟨s, hs, hps⟩ := hp
  obtain ⟨t, ht, hpt⟩ := hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
  have hi' := segment_take hi
  have hj' := segment_drop hj
  rcases h.2 i (k+j) s t hi'.2 hj' (by omega) p hps hpt with hh | hh
  · left
    have he : i+1 = k := by omega
    have hv := segment_at.mp hi'.2 |>.2
    simpa only [he, hh.2] using hv.symm
  · exact Or.inr ⟨hh.2.2.2, hh.2.2.1⟩

theorem curve_head {path : Polyline} (hl : 2 ≤ path.length)
    (hp : path.head? = some p) : OnCurve path p := by
  have h0 : 0 < path.length := by omega
  have h1 : 1 < path.length := by omega
  refine ⟨(path[0], path[1]), List.mem_of_getElem? ((segment_at (i := 0)).mpr ?_), ?_⟩
  · simp
  · have he : path[0] = p := by simpa [List.head?_eq_getElem?, h0] using hp
    rw [← he]; exact onSegment_start _ _

theorem curve_last {path : Polyline} (hl : 2 ≤ path.length)
    (hp : path.getLast? = some p) : OnCurve path p := by
  have h0 : path.length-2 < path.length := by omega
  have h1 : path.length-1 < path.length := by omega
  have he : path.length-2+1 = path.length-1 := by omega
  refine ⟨(path[path.length-2], path[path.length-1]),
    List.mem_of_getElem? ((segment_at (i := path.length-2)).mpr ?_), ?_⟩
  · simp [he]
  · have hv : path[path.length-1] = p := by
      simpa [List.getLast?_eq_getElem?, h1] using hp
    rw [← hv]; exact onSegment_end _ _

theorem move_piece_endpoints (h : LegalMove b m) :
    (m.line.take (m.split+1)).head? = b.spots[m.source]? ∧
    (m.line.take (m.split+1)).getLast? = some m.newSpot ∧
    (m.line.drop m.split).head? = some m.newSpot ∧
    (m.line.drop m.split).getLast? = b.spots[m.target]? := by
  have hk : 0 < m.split ∧ m.split+1 < m.line.length ∧ m.newSpot ∉ b.spots := h.marker
  have hv : m.line[m.split]? = some m.newSpot := by
    simp [Move.newSpot, List.getD, List.getElem?_eq_getElem (by omega : m.split < m.line.length)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [List.head?_take] using h.curveEndpoints.1
  · simp [List.getLast?_take, hv]
  · simpa using hv
  · simpa [List.getLast?_drop, show ¬ m.line.length ≤ m.split by omega] using h.curveEndpoints.2

theorem marker_on_pieces (h : LegalMove b m) :
    OnCurve (m.line.take (m.split+1)) m.newSpot ∧
    OnCurve (m.line.drop m.split) m.newSpot := by
  have hk : 0 < m.split ∧ m.split+1 < m.line.length ∧ m.newSpot ∉ b.spots := h.marker
  have he := move_piece_endpoints h
  constructor
  · apply curve_last _ he.2.1
    simp only [List.length_take]; omega
  · apply curve_head _ he.2.2.1
    simp only [List.length_drop]; omega

def Move.leftEdge (b : Board) (m : Move) : Edge :=
  ⟨m.source, b.spots.length, m.line.take (m.split+1)⟩

def Move.rightEdge (b : Board) (m : Move) : Edge :=
  ⟨b.spots.length, m.target, m.line.drop m.split⟩

theorem old_spot_lookup (b : Board) (m : Move) (hv : v < b.spots.length) :
    (insertMove b m).spots[v]? = b.spots[v]? := by
  exact List.getElem?_append_left hv

theorem new_spot_lookup (b : Board) (m : Move) :
    (insertMove b m).spots[b.spots.length]? = some m.newSpot := by
  simp [insertMove]

theorem inserted_spot_cases (hp : (insertMove b m).spots[v]? = some p) :
    (v < b.spots.length ∧ b.spots[v]? = some p) ∨
    (v = b.spots.length ∧ p = m.newSpot) := by
  have hv := List.getElem?_eq_some_iff.mp hp |>.1
  rw [insert_spot_count] at hv
  by_cases ho : v < b.spots.length
  · exact Or.inl ⟨ho, (old_spot_lookup b m ho).symm.trans hp⟩
  · have he : v = b.spots.length := by omega
    subst v
    exact Or.inr ⟨rfl, Option.some.inj (hp.symm.trans (new_spot_lookup b m))⟩

theorem legal_old_contacts_left (hb : BoardWF b) (h : LegalMove b m)
    (hp : b.spots[v]? = some p) (hc : OnCurve (m.leftEdge b).line p) :
    v = m.source := by
  have hep := move_piece_endpoints h
  have hv := List.getElem?_eq_some_iff.mp hp |>.1
  have hid (i : Nat) (hi : b.spots[i]? = some p) : v = i := by
    exact List.getElem?_inj hv hb.1 (by rw [hp, hi])
  rcases h.oldSpots p (List.mem_of_getElem? hp) (onCurve_take hc) with hs | ht
  · exact hid _ hs
  · have hlen : 2 ≤ (m.line.drop m.split).length := by
      have hk := h.marker.2.1
      simp only [List.length_drop]; omega
    have hlast := curve_last hlen (hep.2.2.2.trans ht)
    rcases split_contacts h.simple hc hlast with hm | he
    · have hh : p = m.newSpot := by
        have hv := hep.2.2.1
        simp only [List.head?_drop] at hv
        exact Option.some.inj (hm.trans hv)
      exact False.elim (h.marker.2.2 (hh ▸ List.mem_of_getElem? hp))
    · exact hid _ (h.curveEndpoints.1.symm.trans he.1.symm)

theorem legal_old_contacts_right (hb : BoardWF b) (h : LegalMove b m)
    (hp : b.spots[v]? = some p) (hc : OnCurve (m.rightEdge b).line p) :
    v = m.target := by
  have hep := move_piece_endpoints h
  have hv := List.getElem?_eq_some_iff.mp hp |>.1
  have hid (i : Nat) (hi : b.spots[i]? = some p) : v = i := by
    exact List.getElem?_inj hv hb.1 (by rw [hp, hi])
  rcases h.oldSpots p (List.mem_of_getElem? hp) (onCurve_drop hc) with hs | ht
  · have hlen : 2 ≤ (m.line.take (m.split+1)).length := by
      have hk := h.marker
      simp only [MarkerInterior] at hk
      simp only [List.length_take]; omega
    have hfirst := curve_head hlen (hep.1.trans hs)
    rcases split_contacts h.simple hfirst hc with hm | he
    · have hh : p = m.newSpot := by
        have hv := hep.2.2.1
        simp only [List.head?_drop] at hv
        exact Option.some.inj (hm.trans hv)
      exact False.elim (h.marker.2.2 (hh ▸ List.mem_of_getElem? hp))
    · exact hid _ (h.curveEndpoints.2.symm.trans (he.1.trans he.2).symm)
  · exact hid _ ht

theorem marker_avoids_old_edges (h : LegalMove b m)
    (he : e ∈ b.edges) : ¬ OnCurve e.line m.newSpot := by
  intro hc
  have hm := onCurve_take (marker_on_pieces h).1
  rcases h.oldLines e he m.newSpot hm hc with hs | ht
  · exact (marker_distinct_from_endpoints h).1 hs
  · exact (marker_distinct_from_endpoints h).2 ht

theorem valid_old_edge_insert (hb : BoardWF b) (he : e ∈ b.edges) :
    ValidEdge (insertMove b m) e := by
  have hh := hb.2.1 e he
  refine ⟨?_, ?_, hh.2.2.1, hh.2.2.2.1, ?_, ?_, hh.2.2.2.2.2.2⟩
  · rw [insert_spot_count]; exact Nat.lt.step hh.1
  · rw [insert_spot_count]; exact Nat.lt.step hh.2.1
  · rw [old_spot_lookup b m hh.1]; exact hh.2.2.2.2.1
  · rw [old_spot_lookup b m hh.2.1]; exact hh.2.2.2.2.2.1

theorem valid_new_edges (h : LegalMove b m) :
    ValidEdge (insertMove b m) (m.leftEdge b) ∧
    ValidEdge (insertMove b m) (m.rightEdge b) := by
  have he := move_piece_endpoints h
  have hk : 0 < m.split ∧ m.split+1 < m.line.length := ⟨h.marker.1, h.marker.2.1⟩
  have hs := h.endpoints.1
  have ht := h.endpoints.2
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change m.source < _; rw [insert_spot_count]; omega
    · change b.spots.length < _; rw [insert_spot_count]; omega
    · exact ne_of_lt hs
    · change 2 ≤ (m.line.take (m.split+1)).length
      simp only [List.length_take]; omega
    · change (m.line.take (m.split+1)).head? = (insertMove b m).spots[m.source]?
      rw [old_spot_lookup b m hs]; exact he.1
    · change (m.line.take (m.split+1)).getLast? = (insertMove b m).spots[b.spots.length]?
      rw [new_spot_lookup]; exact he.2.1
    · exact simple_take h.simple hk.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change b.spots.length < _; rw [insert_spot_count]; omega
    · change m.target < _; rw [insert_spot_count]; omega
    · exact (ne_of_lt ht).symm
    · change 2 ≤ (m.line.drop m.split).length
      simp only [List.length_drop]; omega
    · change (m.line.drop m.split).head? = (insertMove b m).spots[b.spots.length]?
      rw [new_spot_lookup]; exact he.2.2.1
    · change (m.line.drop m.split).getLast? = (insertMove b m).spots[m.target]?
      rw [old_spot_lookup b m ht]; exact he.2.2.2
    · exact simple_drop h.simple hk.1

theorem SharedEndpoint.symm (h : SharedEndpoint b e f p) : SharedEndpoint b f e p := by
  obtain ⟨v, he, hf, hp⟩ := h
  exact ⟨v, hf, he, hp⟩

theorem SharedEndpoint.insert (hs : SharedEndpoint b e f p) :
    SharedEndpoint (insertMove b m) e f p := by
  obtain ⟨v, he, hf, hp⟩ := hs
  have hv := List.getElem?_eq_some_iff.mp hp |>.1
  exact ⟨v, he, hf, (old_spot_lookup b m hv).trans hp⟩

theorem old_left_shared (hb : BoardWF b) (h : LegalMove b m)
    (he : e ∈ b.edges) (hp : OnCurve e.line p) (hq : OnCurve (m.leftEdge b).line p) :
    SharedEndpoint (insertMove b m) e (m.leftEdge b) p := by
  have hh := h.oldLines e he p (onCurve_take hq) hp
  have contact (v : Nat) (hv : b.spots[v]? = some p) :
      SharedEndpoint (insertMove b m) e (m.leftEdge b) p := by
    have hleft := legal_old_contacts_left hb h hv hq
    have hedge := hb.2.2.2.2 e he v p hv hp
    refine ⟨v, hedge, Or.inl hleft, ?_⟩
    exact (old_spot_lookup b m (List.getElem?_eq_some_iff.mp hv).1).trans hv
  rcases hh with hs | ht
  · exact contact m.source hs
  · exact contact m.target ht

theorem old_right_shared (hb : BoardWF b) (h : LegalMove b m)
    (he : e ∈ b.edges) (hp : OnCurve e.line p) (hq : OnCurve (m.rightEdge b).line p) :
    SharedEndpoint (insertMove b m) e (m.rightEdge b) p := by
  have hh := h.oldLines e he p (onCurve_drop hq) hp
  have contact (v : Nat) (hv : b.spots[v]? = some p) :
      SharedEndpoint (insertMove b m) e (m.rightEdge b) p := by
    have hright := legal_old_contacts_right hb h hv hq
    have hedge := hb.2.2.2.2 e he v p hv hp
    refine ⟨v, hedge, Or.inr hright, ?_⟩
    exact (old_spot_lookup b m (List.getElem?_eq_some_iff.mp hv).1).trans hv
  rcases hh with hs | ht
  · exact contact m.source hs
  · exact contact m.target ht

theorem new_edges_shared (hb : BoardWF b) (h : LegalMove b m)
    (hp : OnCurve (m.leftEdge b).line p) (hq : OnCurve (m.rightEdge b).line p) :
    SharedEndpoint (insertMove b m) (m.leftEdge b) (m.rightEdge b) p := by
  rcases split_contacts h.simple hp hq with hm | he
  · have hv := (move_piece_endpoints h).2.2.1
    simp only [List.head?_drop] at hv
    have heq := Option.some.inj (hm.trans hv)
    exact ⟨b.spots.length, Or.inr rfl, Or.inl rfl, heq ▸ new_spot_lookup b m⟩
  · have hs := h.curveEndpoints.1.symm.trans he.1.symm
    have ht := h.curveEndpoints.2.symm.trans (he.1.trans he.2).symm
    have heq := List.getElem?_inj h.endpoints.1 hb.1 (hs.trans ht.symm)
    exact ⟨m.source, Or.inl rfl, Or.inr heq,
      (old_spot_lookup b m h.endpoints.1).trans hs⟩

/-- Every independent legal insertion preserves the complete geometric board
invariant: valid edges, degree bounds, permitted contacts and no hidden spots. -/
theorem legal_insert_preserves_board (hb : BoardWF b) (h : LegalMove b m) :
    BoardWF (insertMove b m) := by
  have edge_cases : ∀ e ∈ (insertMove b m).edges,
      e ∈ b.edges ∨ e = m.leftEdge b ∨ e = m.rightEdge b := by
    intro e he
    simpa only [insertMove, Move.leftEdge, Move.rightEdge, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] using he
  refine ⟨?_, ?_, all_degrees_bounded hb h, ?_, ?_⟩
  · change (b.spots ++ [m.newSpot]).Nodup
    rw [List.nodup_append]
    refine ⟨hb.1, by simp, ?_⟩
    intro p hp q hq
    simp only [List.mem_singleton] at hq
    subst q
    intro heq
    exact h.marker.2.2 (heq ▸ hp)
  · intro e he
    rcases edge_cases e he with he | rfl | rfl
    · exact valid_old_edge_insert hb he
    · exact (valid_new_edges h).1
    · exact (valid_new_edges h).2
  · intro e he f hf hne p hp hq
    rcases edge_cases e he with he | rfl | rfl <;>
      rcases edge_cases f hf with hf | rfl | rfl
    · exact (hb.2.2.2.1 e he f hf hne p hp hq).insert
    · exact old_left_shared hb h he hp hq
    · exact old_right_shared hb h he hp hq
    · exact (old_left_shared hb h hf hq hp).symm
    · exact False.elim (hne rfl)
    · exact new_edges_shared hb h hp hq
    · exact (old_right_shared hb h hf hq hp).symm
    · exact (new_edges_shared hb h hq hp).symm
    · exact False.elim (hne rfl)
  · intro e he v p hv hp
    rcases edge_cases e he with he | rfl | rfl
    · rcases inserted_spot_cases hv with ⟨_, hold⟩ | ⟨_, rfl⟩
      · exact hb.2.2.2.2 e he v p hold hp
      · exact False.elim (marker_avoids_old_edges h he hp)
    · rcases inserted_spot_cases hv with ⟨_, hold⟩ | ⟨rfl, _⟩
      · exact Or.inl (legal_old_contacts_left hb h hold hp)
      · exact Or.inr rfl
    · rcases inserted_spot_cases hv with ⟨_, hold⟩ | ⟨rfl, _⟩
      · exact Or.inr (legal_old_contacts_right hb h hold hp)
      · exact Or.inl rfl

end Sprouts
