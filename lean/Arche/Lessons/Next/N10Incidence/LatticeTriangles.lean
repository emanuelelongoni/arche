import Arche.Lessons.Next.N10Incidence.Triangles
import Arche.Lessons.Triangles.TriangleArea
import Mathlib.Analysis.Convex.Measure

/-! `geo.incidence.lattice-triangles.proof`: a triangle of `ℤ²` without further points of `ℤ²` has
the area `1/2`, and Pick's theorem follows from the number of the triangles of a division. -/

namespace Arche.Lessons.Next.N10Incidence.LatticeTriangles

open Set MeasureTheory SharedA

/-- The points of the plane with integer coordinates. -/
def lat : Set ℂ := {z | ∃ m n : ℤ, z = ⟨m, n⟩}

lemma lat_comb {x y z : ℂ} (hx : x ∈ lat) (hy : y ∈ lat) (hz : z ∈ lat) (m n : ℤ) :
    x + (m : ℝ) • (y - x) + (n : ℝ) • (z - x) ∈ lat := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  obtain ⟨e, f, rfl⟩ := hz
  refine ⟨a + m * (c - a) + n * (e - a), b + m * (d - b) + n * (f - b), ?_⟩
  apply Complex.ext <;> coords <;> push_cast <;> ring

lemma lat_flip {x y z : ℂ} (hx : x ∈ lat) (hy : y ∈ lat) (hz : z ∈ lat) : x + y - z ∈ lat := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  obtain ⟨e, f, rfl⟩ := hz
  exact ⟨a + c - e, b + d - f, by apply Complex.ext <;> coords <;> push_cast <;> ring⟩

section tile

variable {a b c : ℂ} (ha : a ∈ lat) (hb : b ∈ lat) (hc : c ∈ lat) (h : 0 < ori a b c)
  (he : ∀ z ∈ lat, z ∈ hull {a, b, c} → z ∈ ({a, b, c} : Finset ℂ))
include ha hb hc h he

/-- The half open tile with the sides `b - a` and `c - a` contains the one lattice point `a`:
a point of it lies in the triangle, or its image under the half-turn does. -/
lemma tile {z : ℂ} (hz : z ∈ lat) {s t : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (ht : 0 ≤ t)
    (ht1 : t < 1) (e : z = a + s • (b - a) + t • (c - a)) : s = 0 ∧ t = 0 := by
  -- the two weights of a corner are not both positive
  have corner : ∀ w ∈ ({a, b, c} : Finset ℂ), ori a b w = 0 ∨ ori c a w = 0 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have inside : ∀ {w : ℂ} {p q : ℝ}, w ∈ lat → 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      w = a + p • (b - a) + q • (c - a) →
      w ∈ ({a, b, c} : Finset ℂ) ∧ ori a b w = q * ori a b c ∧ ori c a w = p * ori a b c := by
    intro w p q hw hp hq hpq e
    have e1 : ori a b w = q * ori a b c := by rw [e]; coords; ring
    have e2 : ori c a w = p * ori a b c := by rw [e]; coords; ring
    have e3 : ori b c w = (1 - p - q) * ori a b c := by rw [e]; coords; ring
    refine ⟨he w hw ?_, e1, e2⟩
    simp only [hull, coe3]
    exact (mem_tri h w).2 ⟨by rw [e1]; positivity,
      by rw [e3]; exact mul_nonneg (by linarith) h.le, by rw [e2]; positivity⟩
  rcases le_total (s + t) 1 with hst | hst
  · obtain ⟨hw, -, -⟩ := inside hz hs ht hst e
    have hU := sub_ne_zero.2 (ne_of_ori h).1.symm
    have e1 : ori a b z = t * ori a b c := by rw [e]; coords; ring
    have e2 : ori c a z = s * ori a b c := by rw [e]; coords; ring
    have e4 := ori_cyc' a b c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simp only [ori_l, ori_r] at e1 e2
      exact ⟨(mul_eq_zero.1 e2.symm).resolve_right h.ne',
        (mul_eq_zero.1 e1.symm).resolve_right h.ne'⟩
    · rw [e4] at e2; nlinarith
    · nlinarith
  · exfalso
    obtain ⟨hw, e1, e2⟩ := inside (lat_flip hb hc hz) (p := 1 - s) (q := 1 - t) (by linarith)
      (by linarith) (by linarith) (by rw [e]; module)
    rcases corner _ hw with h0 | h0
    · rw [e1] at h0; nlinarith [mul_pos (sub_pos.2 ht1) h]
    · rw [e2] at h0; nlinarith [mul_pos (sub_pos.2 hs1) h]

/-- Each lattice point has whole coordinates with respect to `b - a` and `c - a`. -/
lemma whole {z : ℂ} (hz : z ∈ lat) :
    ∃ m n : ℤ, z = a + (m : ℝ) • (b - a) + (n : ℝ) • (c - a) := by
  set s := ori c a z / ori a b c
  set t := ori a b z / ori a b c
  have hw : z = a + s • (b - a) + t • (c - a) := by
    have h1 := weights h.ne' z
    have h2 : ori b c z / ori a b c = 1 - s - t := by
      have := ori_sum a b c z
      simp only [s, t]; field_simp; linarith
    rw [h2] at h1
    conv_lhs => rw [h1]
    module
  have hz' : a + z - (a + (⌊s⌋ : ℝ) • (b - a) + (⌊t⌋ : ℝ) • (c - a)) ∈ lat :=
    lat_flip ha hz (lat_comb ha hb hc _ _)
  obtain ⟨h1, h2⟩ := tile ha hb hc h he hz' (Int.fract_nonneg s) (Int.fract_lt_one s)
    (Int.fract_nonneg t) (Int.fract_lt_one t) (by
      conv_lhs => rw [hw]
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      module)
  refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
  rw [← Int.self_sub_floor] at h1 h2
  rw [← sub_eq_zero.1 h1, ← sub_eq_zero.1 h2]
  exact hw

/-- The matrix with the columns `b - a`, `c - a` has an inverse with integer entries, so its
determinant is `1`. -/
lemma det_one : ori a b c = 1 := by
  have h1 : a + 1 ∈ lat := by
    obtain ⟨m, n, rfl⟩ := ha
    exact ⟨m + 1, n, by apply Complex.ext <;> simp⟩
  have h2 : a + Complex.I ∈ lat := by
    obtain ⟨m, n, rfl⟩ := ha
    exact ⟨m, n + 1, by apply Complex.ext <;> simp⟩
  obtain ⟨p, q, e1⟩ := whole ha hb hc h he h1
  obtain ⟨p', q', e2⟩ := whole ha hb hc h he h2
  have f1 : (1 : ℂ) = (p : ℝ) • (b - a) + (q : ℝ) • (c - a) := by
    rw [add_assoc] at e1; exact add_left_cancel e1
  have f2 : Complex.I = (p' : ℝ) • (b - a) + (q' : ℝ) • (c - a) := by
    rw [add_assoc] at e2; exact add_left_cancel e2
  have h3 : (1 : ℝ) = (p * q' - p' * q) * ori a b c := by
    have : cr 1 Complex.I = 1 := by simp [cr]
    rw [← this]
    conv_lhs => rw [f1, f2]
    coords; ring
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ori a b c = d := by
    obtain ⟨a1, a2, rfl⟩ := ha
    obtain ⟨b1, b2, rfl⟩ := hb
    obtain ⟨c1, c2, rfl⟩ := hc
    exact ⟨(b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1), by coords; push_cast; ring⟩
  rw [hd] at h3 h ⊢
  have h4 : (p * q' - p' * q) * d = 1 := by exact_mod_cast h3.symm
  have h5 : 0 < d := by exact_mod_cast h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h4 with ⟨-, h6⟩ | ⟨-, h6⟩
  · rw [h6]; simp
  · omega

end tile

/-- A triangle as in part (a), given by the set of its corners: the corners are lattice points
not on one line, and the triangle contains no other lattice point. -/
structure IsSmall (T : Finset ℂ) : Prop where
  corners : (T : Set ℂ) ⊆ lat
  tri : T.card = 3 ∧ ¬ Collinear ℝ (T : Set ℂ)
  empty : ∀ z ∈ lat, z ∈ convexHull ℝ (T : Set ℂ) → z ∈ T

/-- Part (a). -/
theorem small_area {T : Finset ℂ} (hT : IsSmall T) :
    volume.real (convexHull ℝ (T : Set ℂ)) = 1 / 2 := by
  obtain ⟨a, b, c, rfl, h⟩ := IsTri.orient hT.tri
  have h1 := det_one (hT.corners (by simp)) (hT.corners (by simp)) (hT.corners (by simp)) h
    hT.empty
  have h2 := Triangles.TriangleArea.area_eq a b c
  have h3 : Triangles.Centres.det a b c = ori a b c := by
    unfold Triangles.Centres.det; coords
  rw [h3, h1, abs_one] at h2
  rw [coe3]
  exact h2

/-- A division of `P` into triangles as in part (a). -/
structure IsSmallDivision (P : Set ℂ) (D : Finset (Finset ℂ)) : Prop where
  small : ∀ T ∈ D, IsSmall T
  disj : ∀ T ∈ D, ∀ T' ∈ D, T ≠ T' → Disjoint (interior (convexHull ℝ (T : Set ℂ)))
    (interior (convexHull ℝ (T' : Set ℂ)))
  fill : ⋃ T ∈ D, convexHull ℝ (T : Set ℂ) = P

/-- A bounded part of the plane contains finitely many lattice points. -/
lemma lat_finite {P : Set ℂ} (hP : Bornology.IsBounded P) : (P ∩ lat).Finite := by
  obtain ⟨R, hR⟩ := hP.exists_norm_le
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).image
    (fun e : ℤ × ℤ => (⟨e.1, e.2⟩ : ℂ)) |>.subset ?_
  rintro z ⟨hz, m, n, rfl⟩
  have h0 := hR _ hz
  have h1 : |(m : ℝ)| ≤ _ := ((Complex.abs_re_le_norm _).trans (h0.trans (Int.le_ceil R)))
  have h2 : |(n : ℝ)| ≤ _ := ((Complex.abs_im_le_norm _).trans (h0.trans (Int.le_ceil R)))
  have h1' : |m| ≤ ⌈R⌉ := by exact_mod_cast h1
  have h2' : |n| ≤ ⌈R⌉ := by exact_mod_cast h2
  exact ⟨(m, n), ⟨abs_le.1 h1', abs_le.1 h2'⟩, rfl⟩

lemma not_collinear {X : Set ℂ} (h : (interior (convexHull ℝ X)).Nonempty) :
    ¬ Collinear ℝ X := by
  intro hc
  have h1 := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 h
  have h2 : Module.finrank ℝ (vectorSpan ℝ X) ≤ 1 := collinear_iff_finrank_le_one.1 hc
  rw [← direction_affineSpan, h1, AffineSubspace.direction_top, finrank_top,
    Complex.finrank_real_complex] at h2
  omega

/-- `geo.incidence.lattice-triangles.proof`. `P` is the convex hull of a finite set `K` of lattice
points and has inner points; `I` lattice points lie in its interior and `B` on its boundary. -/
theorem lattice_triangles :
    (∀ T, IsSmall T → volume.real (convexHull ℝ (T : Set ℂ)) = 1 / 2) ∧
    ∀ (K : Finset ℂ) (P : Set ℂ) (I B : ℕ), (K : Set ℂ) ⊆ lat → P = convexHull ℝ (K : Set ℂ) →
      (interior P).Nonempty → I = (interior P ∩ lat).ncard → B = (frontier P ∩ lat).ncard →
      ((∃ D, IsSmallDivision P D) ∧
        ∀ D, IsSmallDivision P D → (D.card : ℤ) = 2 * I + B - 2) ∧
      volume.real P = I + B / 2 - 1 := by
  classical
  refine ⟨fun T hT => small_area hT, fun K P I B hK hP hint hI hB => ?_⟩
  have hPc : Convex ℝ P := hP ▸ convex_convexHull ℝ _
  have hPcl : IsClosed P := hP ▸ hull_closed K
  have hfin : (P ∩ lat).Finite :=
    lat_finite (hP ▸ (K.finite_toSet.isCompact_convexHull ℝ).isBounded)
  -- step 2
  set S : Finset ℂ := hfin.toFinset with hSdef
  have memS : ∀ z, z ∈ S ↔ z ∈ P ∧ z ∈ lat := by intro z; simp [hSdef]
  have hSP : convexHull ℝ (S : Set ℂ) = P := by
    apply Subset.antisymm
    · exact convexHull_min (fun z hz => ((memS z).1 hz).1) hPc
    · conv_lhs => rw [hP]
      refine convexHull_mono fun z hz => (memS z).2 ⟨?_, hK hz⟩
      rw [hP]; exact subset_convexHull ℝ _ hz
  have hS : ¬ Collinear ℝ (S : Set ℂ) := not_collinear (by rwa [hSP])
  have hdiv : ∀ D, IsSmallDivision P D ↔ IsDivision S D := by
    intro D
    constructor
    · intro hD
      have hsub : ∀ T ∈ D, convexHull ℝ (T : Set ℂ) ⊆ P := by
        intro T hT
        rw [← hD.fill]
        exact subset_biUnion_of_mem (u := fun T : Finset ℂ => convexHull ℝ (T : Set ℂ)) hT
      exact ⟨fun T hT => ⟨fun z hz => (memS z).2
          ⟨hsub T hT (mem_hull hz), (hD.small T hT).corners hz⟩, (hD.small T hT).tri⟩,
        fun T hT z hz => (hD.small T hT).empty z ((memS z).1 hz).2, hD.disj, hD.fill.trans hSP.symm⟩
    · intro hD
      refine ⟨fun T hT => ⟨fun z hz => ((memS z).1 ((hD.corners T hT).1 hz)).2,
        (hD.corners T hT).2, fun z hz hzT => ?_⟩, hD.disj, hD.fill.trans hSP⟩
      exact hD.empty T hT z ((memS z).2 ⟨hSP ▸ hD.sub hT hzT, hz⟩) hzT
  have hBc : B = (S.filter (· ∈ frontier (convexHull ℝ (S : Set ℂ)))).card := by
    rw [hB, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [hSP, Finset.coe_filter, mem_ofPred_eq, memS, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨hPcl.frontier_subset h1, h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hIc : I = (S.filter (¬ · ∈ frontier (convexHull ℝ (S : Set ℂ)))).card := by
    rw [hI, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [hSP, Finset.coe_filter, mem_ofPred_eq, memS, mem_inter_iff, hPcl.frontier_eq,
      mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨interior_subset h1, h2⟩, fun _ => h1⟩
    · rintro ⟨⟨h0, h2⟩, h1⟩; exact ⟨h1 h0, h2⟩
  have hn : S.card = I + B := by
    rw [hIc, hBc, add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
  obtain ⟨⟨D₀, hD₀⟩, hcount, -⟩ := Triangles.triangles S hS B hBc
  have hcard : ∀ D, IsSmallDivision P D → (D.card : ℤ) = 2 * I + B - 2 := by
    intro D hD
    rw [hcount D ((hdiv D).1 hD), hn]; push_cast; ring
  have hD := (hdiv D₀).2 hD₀
  refine ⟨⟨⟨D₀, hD⟩, hcard⟩, ?_⟩
  -- step 3
  have hvol : volume.real P = D₀.card * (1 / 2) := by
    rw [← hD.fill, measureReal_biUnion_finset₀ (h := fun T _ =>
      ((T.finite_toSet.isCompact_convexHull ℝ).measure_lt_top).ne)]
    · rw [Finset.sum_congr rfl fun T hT => small_area (hD.small T hT)]; simp
    · intro T hT T' hT' hne
      have hz : ∀ T : Finset ℂ, volume (frontier (convexHull ℝ (T : Set ℂ))) = 0 := fun T =>
        (convex_convexHull ℝ _).addHaar_frontier volume
      refine measure_mono_null (t := frontier (convexHull ℝ (T : Set ℂ)) ∪
        frontier (convexHull ℝ (T' : Set ℂ))) ?_ (measure_union_null (hz T) (hz T'))
      rintro z ⟨h1, h2⟩
      by_contra hc
      rw [mem_union, (hull_closed T).frontier_eq, (hull_closed T').frontier_eq] at hc
      simp only [mem_sdiff, not_or, not_and, not_not] at hc
      exact Set.disjoint_left.1 (hD.disj T hT T' hT' hne) (hc.1 h1) (hc.2 h2)
    · exact fun T _ => (hull_closed T).measurableSet.nullMeasurableSet
  have h2 : (D₀.card : ℝ) = 2 * I + B - 2 := by exact_mod_cast hcard D₀ hD
  rw [hvol, h2]; ring

end Arche.Lessons.Next.N10Incidence.LatticeTriangles
