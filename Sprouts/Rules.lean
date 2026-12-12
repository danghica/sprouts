import Sprouts.Geometry

/-! Independent rules for drawn Sprouts. No validator or move generator occurs in
these definitions. The geometric conditions quantify over affine segments,
including points between the stored polyline vertices. -/
namespace Sprouts
open Geometry

abbrev Polyline := List Point

def segments (p : Polyline) : List (Point × Point) := p.zip p.tail

def OnCurve (line : Polyline) (p : Point) : Prop :=
  ∃ s ∈ segments line, OnSegment s.1 s.2 p

/-- Only neighboring segments may meet, at their common vertex. A closed arc
additionally permits its first and last segments to meet at the loop endpoint. -/
def SimpleCurve (line : Polyline) : Prop :=
  (∀ s ∈ segments line, s.1 ≠ s.2) ∧
  ∀ i j s t, (segments line)[i]? = some s →
    (segments line)[j]? = some t → i < j →
    ∀ p, OnSegment s.1 s.2 p → OnSegment t.1 t.2 p →
      (j = i + 1 ∧ p = s.2) ∨
      (i = 0 ∧ j + 1 = (segments line).length ∧
       line.head? = line.getLast? ∧ some p = line.head?)

structure Edge where
  source : Nat
  target : Nat
  line : Polyline
  deriving Repr, DecidableEq

structure Board where
  spots : List Point
  edges : List Edge
  deriving Repr, DecidableEq

def Edge.incidence (e : Edge) (v : Nat) : Nat :=
  (if e.source = v then 1 else 0) + (if e.target = v then 1 else 0)

def degree (b : Board) (v : Nat) : Nat := (b.edges.map (·.incidence v)).sum

def ValidEdge (b : Board) (e : Edge) : Prop :=
  e.source < b.spots.length ∧ e.target < b.spots.length ∧
  e.source ≠ e.target ∧ 2 ≤ e.line.length ∧
  e.line.head? = b.spots[e.source]? ∧
  e.line.getLast? = b.spots[e.target]? ∧ SimpleCurve e.line

def SharedEndpoint (b : Board) (e f : Edge) (p : Point) : Prop :=
  ∃ v, (v = e.source ∨ v = e.target) ∧
    (v = f.source ∨ v = f.target) ∧ b.spots[v]? = some p

def BoardWF (b : Board) : Prop :=
  b.spots.Nodup ∧ (∀ e ∈ b.edges, ValidEdge b e) ∧
  (∀ v < b.spots.length, degree b v ≤ 3) ∧
  (∀ e ∈ b.edges, ∀ f ∈ b.edges, e ≠ f →
    ∀ p, OnCurve e.line p → OnCurve f.line p → SharedEndpoint b e f p) ∧
  (∀ e ∈ b.edges, ∀ v p, b.spots[v]? = some p → OnCurve e.line p →
    v = e.source ∨ v = e.target)

structure Move where
  source : Nat
  target : Nat
  line : Polyline
  split : Nat
  deriving Repr, DecidableEq

def Move.newSpot (m : Move) : Point := m.line.getD m.split (0, 0)

def EndpointPoint (b : Board) (m : Move) (p : Point) : Prop :=
  b.spots[m.source]? = some p ∨ b.spots[m.target]? = some p

def EndpointsExist (b : Board) (m : Move) : Prop :=
  m.source < b.spots.length ∧ m.target < b.spots.length

/-- Both occurrences are counted. In particular a loop needs two free lives. -/
def HasCapacity (b : Board) (m : Move) : Prop :=
  ∀ v < b.spots.length,
    degree b v + (if m.source = v then 1 else 0) +
      (if m.target = v then 1 else 0) ≤ 3

def MarkerInterior (b : Board) (m : Move) : Prop :=
  0 < m.split ∧ m.split + 1 < m.line.length ∧ m.newSpot ∉ b.spots

def CurveEndpoints (b : Board) (m : Move) : Prop :=
  m.line.head? = b.spots[m.source]? ∧
  m.line.getLast? = b.spots[m.target]?

def AvoidsOldLines (b : Board) (m : Move) : Prop :=
  ∀ e ∈ b.edges, ∀ p, OnCurve m.line p → OnCurve e.line p →
    EndpointPoint b m p

def AvoidsOldSpots (b : Board) (m : Move) : Prop :=
  ∀ p ∈ b.spots, OnCurve m.line p → EndpointPoint b m p

/-- The complete paper rules, independent of representation and validation.
There is deliberately no premise saying that the implementation accepts m. -/
structure LegalMove (b : Board) (m : Move) : Prop where
  endpoints : EndpointsExist b m
  capacity : HasCapacity b m
  marker : MarkerInterior b m
  curveEndpoints : CurveEndpoints b m
  simple : SimpleCurve m.line
  oldLines : AvoidsOldLines b m
  oldSpots : AvoidsOldSpots b m

def insertMove (b : Board) (m : Move) : Board := {
  spots := b.spots ++ [m.newSpot]
  edges := b.edges ++ [
    ⟨m.source, b.spots.length, m.line.take (m.split + 1)⟩,
    ⟨b.spots.length, m.target, m.line.drop m.split⟩] }

theorem insert_spot_count (b : Board) (m : Move) :
    (insertMove b m).spots.length = b.spots.length + 1 := by simp [insertMove]

theorem insert_edge_count (b : Board) (m : Move) :
    (insertMove b m).edges.length = b.edges.length + 2 := by simp [insertMove]

theorem insert_preserves_spots (b : Board) (m : Move) :
    b.spots <+: (insertMove b m).spots := by exact ⟨_, rfl⟩

theorem insert_preserves_edges (b : Board) (m : Move) :
    b.edges <+: (insertMove b m).edges := by exact ⟨_, rfl⟩

theorem insert_degree (b : Board) (m : Move) (v : Nat) :
    degree (insertMove b m) v = degree b v +
      (if m.source = v then 1 else 0) +
      (if m.target = v then 1 else 0) +
      (if b.spots.length = v then 2 else 0) := by
  simp only [degree, insertMove, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Edge.incidence]
  split_ifs <;> omega

theorem legal_degree_bound (h : LegalMove b m) (hv : v < b.spots.length) :
    degree (insertMove b m) v ≤ 3 := by
  rw [insert_degree, if_neg (by omega : b.spots.length ≠ v), Nat.add_zero]
  exact h.capacity v hv

theorem legal_loop_capacity (h : LegalMove b m) (heq : m.source = m.target) :
    degree b m.source ≤ 1 := by
  have hc := h.capacity m.source h.endpoints.1
  rw [heq] at hc ⊢
  simp only [↓reduceIte] at hc
  omega

theorem degree_of_absent_vertex (h : ∀ e ∈ b.edges, e.source < b.spots.length ∧
    e.target < b.spots.length) : degree b b.spots.length = 0 := by
  unfold degree
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  have he' := h e he
  simp [Edge.incidence, ne_of_lt he'.1, ne_of_lt he'.2]

theorem new_spot_degree (hb : BoardWF b) (h : LegalMove b m) :
    degree (insertMove b m) b.spots.length = 2 := by
  have hd := degree_of_absent_vertex (fun e he => ⟨(hb.2.1 e he).1, (hb.2.1 e he).2.1⟩)
  rw [insert_degree, hd]
  simp [ne_of_lt h.endpoints.1, ne_of_lt h.endpoints.2]

theorem all_degrees_bounded (hb : BoardWF b) (h : LegalMove b m) :
    ∀ v < (insertMove b m).spots.length, degree (insertMove b m) v ≤ 3 := by
  intro v hv
  rw [insert_spot_count] at hv
  by_cases he : v < b.spots.length
  · exact legal_degree_bound h he
  · have : v = b.spots.length := by omega
    subst v
    rw [new_spot_degree hb h]
    decide

theorem marker_distinct_from_endpoints (h : LegalMove b m) :
    b.spots[m.source]? ≠ some m.newSpot ∧ b.spots[m.target]? ≠ some m.newSpot := by
  constructor <;> intro he <;> exact h.marker.2.2 (List.mem_of_getElem? he)

/-- Twice the edge count is the number of incidences, including loop endpoints. -/
def lives (b : Board) : Int := 3 * (b.spots.length : Int) - 2 * (b.edges.length : Int)

theorem lives_decrease (b : Board) (m : Move) :
    lives (insertMove b m) = lives b - 1 := by
  simp only [lives, insert_spot_count, insert_edge_count, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

end Sprouts
