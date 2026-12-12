import Mathlib.Tactic

/-! Exact, closed-segment geometry. Points are mathematical rationals; the
production representation uses integer grid coordinates. In particular, touches
and collinear overlaps are intersections, not just transverse crossings. -/
namespace Sprouts.Geometry

abbrev Point := ℚ × ℚ

def orient (a b p : Point) : ℚ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- Independent affine definition, including both endpoints. -/
def OnSegment (a b p : Point) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
    p.1 = a.1 + t * (b.1 - a.1) ∧
    p.2 = a.2 + t * (b.2 - a.2)

def InBox (a b p : Point) : Prop :=
  min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
  min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

theorem affine_between (a b t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

theorem ratio_between (a b p : ℚ) (hne : b ≠ a)
    (hlo : min a b ≤ p) (hhi : p ≤ max a b) :
    0 ≤ (p-a)/(b-a) ∧ (p-a)/(b-a) ≤ 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_right (le_of_lt h)] at hlo
    rw [max_eq_left (le_of_lt h)] at hhi
    constructor
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · exact (div_le_one_of_neg (by linarith : b-a < 0)).2 (by linarith)
  · rw [min_eq_left (le_of_lt h)] at hlo
    rw [max_eq_right (le_of_lt h)] at hhi
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith : 0 < b-a)).2 (by linarith)

theorem onSegment_iff (a b p : Point) :
    OnSegment a b p ↔ orient a b p = 0 ∧ InBox a b p := by
  constructor
  · rintro ⟨t, ht, ht', hx, hy⟩
    constructor
    · dsimp [orient]; rw [hx, hy]; ring
    · have h₁ := affine_between a.1 b.1 t ht ht'
      have h₂ := affine_between a.2 b.2 t ht ht'
      dsimp [InBox]; rw [hx, hy]
      exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
  · rintro ⟨hc, hxl, hxh, hyl, hyh⟩
    by_cases hx : b.1 = a.1
    · have px : p.1 = a.1 := by
        rw [hx, min_self] at hxl
        rw [hx, max_self] at hxh
        exact le_antisymm hxh hxl
      by_cases hy : b.2 = a.2
      · have py : p.2 = a.2 := by
          rw [hy, min_self] at hyl
          rw [hy, max_self] at hyh
          exact le_antisymm hyh hyl
        exact ⟨0, le_rfl, by norm_num, by simpa using px, by simpa using py⟩
      · have ht := ratio_between a.2 b.2 p.2 hy hyl hyh
        refine ⟨(p.2-a.2)/(b.2-a.2), ht.1, ht.2, ?_, ?_⟩
        · simp [hx, px]
        · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]; ring
    · have ht := ratio_between a.1 b.1 p.1 hx hxl hxh
      have hd : b.1-a.1 ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨(p.1-a.1)/(b.1-a.1), ht.1, ht.2, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hd]; ring
      · field_simp [hd]
        dsimp [orient] at hc
        nlinarith

instance (a b p : Point) : Decidable (InBox a b p) := by
  unfold InBox
  infer_instance

/-- The executable point-membership test is justified by the affine definition. -/
def onSegment (a b p : Point) : Bool := decide (orient a b p = 0 ∧ InBox a b p)

theorem onSegment_correct (a b p : Point) :
    onSegment a b p = true ↔ OnSegment a b p := by
  simp only [onSegment, decide_eq_true_eq, ← onSegment_iff]

theorem onSegment_start (a b : Point) : OnSegment a b a := by
  exact ⟨0, le_rfl, by norm_num, by simp, by simp⟩

theorem onSegment_end (a b : Point) : OnSegment a b b := by
  exact ⟨1, by norm_num, le_rfl, by ring, by ring⟩

theorem onSegment_reverse (a b p : Point) : OnSegment a b p ↔ OnSegment b a p := by
  constructor <;> rintro ⟨t, ht, ht', hx, hy⟩ <;>
    refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

theorem orient_affine (a b c d : Point) (t : ℚ) :
    orient a b (c.1+t*(d.1-c.1),c.2+t*(d.2-c.2)) =
      orient a b c + t*(orient a b d - orient a b c) := by
  dsimp [orient]; ring

/-- Finite separating-axis certificate. Strict inequalities deliberately reject
touches. Horizontal/vertical alternatives also cover collinear segments. -/
def Separated (a b c d : Point) : Prop :=
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2 b.2 < min c.2 d.2 ∨ max c.2 d.2 < min a.2 b.2 ∨
  (0 < orient a b c ∧ 0 < orient a b d) ∨
  (orient a b c < 0 ∧ orient a b d < 0) ∨
  (0 < orient c d a ∧ 0 < orient c d b) ∨
  (orient c d a < 0 ∧ orient c d b < 0)

theorem positive_affine (x y t : ℚ) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < x+t*(y-x) := by
  have hh := affine_between x y t ht ht'
  exact lt_of_lt_of_le (lt_min hx hy) hh.1

theorem side_disjoint (a b c d : Point)
    (h : 0 < orient a b c ∧ 0 < orient a b d) :
    ¬ ∃ p, OnSegment a b p ∧ OnSegment c d p := by
  rintro ⟨p, hp, t, ht, ht', hx, hy⟩
  have hz := (onSegment_iff a b p).mp hp |>.1
  have he : p = (c.1+t*(d.1-c.1),c.2+t*(d.2-c.2)) := Prod.ext hx hy
  rw [he, orient_affine] at hz
  have hpos := positive_affine _ _ t h.1 h.2 ht ht'
  linarith

theorem negative_side_disjoint (a b c d : Point)
    (h : orient a b c < 0 ∧ orient a b d < 0) :
    ¬ ∃ p, OnSegment a b p ∧ OnSegment c d p := by
  have hswap (p : Point) : orient b a p = -orient a b p := by dsimp [orient]; ring
  have hh : 0 < orient b a c ∧ 0 < orient b a d := by
    rw [hswap,hswap]; constructor <;> linarith [h.1,h.2]
  rintro ⟨p, hp, hq⟩
  exact side_disjoint b a c d hh ⟨p,(onSegment_reverse a b p).mp hp,hq⟩

theorem separated_sound (h : Separated a b c d) :
    ¬ ∃ p, OnSegment a b p ∧ OnSegment c d p := by
  rcases h with h | h | h | h | h | h | h | h
  · rintro ⟨p,hp,hq⟩
    have hp' := (onSegment_iff a b p).mp hp |>.2
    have hq' := (onSegment_iff c d p).mp hq |>.2
    dsimp [InBox] at hp' hq'; linarith [hp'.2.1,hq'.1]
  · rintro ⟨p,hp,hq⟩
    have hp' := (onSegment_iff a b p).mp hp |>.2
    have hq' := (onSegment_iff c d p).mp hq |>.2
    dsimp [InBox] at hp' hq'; linarith [hq'.2.1,hp'.1]
  · rintro ⟨p,hp,hq⟩
    have hp' := (onSegment_iff a b p).mp hp |>.2
    have hq' := (onSegment_iff c d p).mp hq |>.2
    dsimp [InBox] at hp' hq'; linarith [hp'.2.2.2,hq'.2.2.1]
  · rintro ⟨p,hp,hq⟩
    have hp' := (onSegment_iff a b p).mp hp |>.2
    have hq' := (onSegment_iff c d p).mp hq |>.2
    dsimp [InBox] at hp' hq'; linarith [hq'.2.2.2,hp'.2.2.1]
  · exact side_disjoint _ _ _ _ h
  · exact negative_side_disjoint _ _ _ _ h
  · rintro ⟨p,hp,hq⟩; exact side_disjoint _ _ _ _ h ⟨p,hq,hp⟩
  · rintro ⟨p,hp,hq⟩; exact negative_side_disjoint _ _ _ _ h ⟨p,hq,hp⟩

theorem independent_rays_meet_only_at_origin (h : orient o a b ≠ 0)
    (hp : OnSegment o a p) (hq : OnSegment o b p) : p = o := by
  obtain ⟨t,_,_,hx,hy⟩ := hp
  obtain ⟨u,_,_,hx',hy'⟩ := hq
  have hX : t*(a.1-o.1) = u*(b.1-o.1) := by linarith
  have hY : t*(a.2-o.2) = u*(b.2-o.2) := by linarith
  have hz : t*orient o a b = 0 := by
    calc
      _ = (t*(a.1-o.1))*(b.2-o.2) - (t*(a.2-o.2))*(b.1-o.1) := by dsimp [orient]; ring
      _ = 0 := by rw [hX,hY]; ring
  have ht : t = 0 := (mul_eq_zero.mp hz).resolve_right h
  apply Prod.ext <;> simp_all

def dot (o a b : Point) : ℚ := (a.1-o.1)*(b.1-o.1)+(a.2-o.2)*(b.2-o.2)

theorem opposite_rays_meet_only_at_origin (h : dot o a b < 0)
    (hp : OnSegment o a p) (hq : OnSegment o b p) : p = o := by
  obtain ⟨t,ht,_,hx,hy⟩ := hp
  obtain ⟨u,hu,_,hx',hy'⟩ := hq
  have hX : t*(a.1-o.1) = u*(b.1-o.1) := by linarith
  have hY : t*(a.2-o.2) = u*(b.2-o.2) := by linarith
  have hz : t*dot o a b = u*((b.1-o.1)^2+(b.2-o.2)^2) := by
    calc
      _ = (t*(a.1-o.1))*(b.1-o.1) + (t*(a.2-o.2))*(b.2-o.2) := by dsimp [dot]; ring
      _ = _ := by rw [hX,hY]; ring
  have hn : 0 ≤ u*((b.1-o.1)^2+(b.2-o.2)^2) :=
    mul_nonneg hu (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht0 : t = 0 := by
    by_contra hh
    have hh' : 0 < t := lt_of_le_of_ne ht (Ne.symm hh)
    have := mul_neg_of_pos_of_neg hh' h
    linarith
  apply Prod.ext <;> simp_all

end Sprouts.Geometry
