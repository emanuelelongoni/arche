import Arche.Lessons.DiscreteGeometry.SteinerPolytope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Lagrange

/-!
# Steiner's formula

The certificate for `geo.discrete.steiner.proof`. The formula for a polytope is in
`SteinerPolytope.lean`.
-/

namespace Arche.Lessons.DiscreteGeometry.Steiner

open MeasureTheory Set Metric Module Filter Topology Measure
open Arche.Lessons.DiscreteGeometry.SteinerPolytope
open scoped Pointwise

variable {d : ℕ}

/-! ### The coefficient `V_0` of a polytope -/

/-- Up to a set of measure `0`, a vector has different products with different points of `P`. -/
lemma ae_different (P : Finset (E d)) :
    ∀ᵐ u : E d, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → inner ℝ u p ≠ inner ℝ u q := by
  refine (ae_ball_iff P.countable_toSet).2 fun p _ => (ae_ball_iff P.countable_toSet).2 fun q _ => ?_
  by_cases h : p = q
  · exact Eventually.of_forall fun u h' => absurd h h'
  · have := HamSandwich.null_plane (sub_ne_zero.2 h) 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with u hu _ e
    refine hu ?_
    change inner ℝ (p - q) u = 0
    rw [real_inner_comm, inner_sub_right, e, sub_self]

/-- A face of dimension `0` is a vertex. -/
lemma vertex {P T : Finset (E d)} (h0 : dim T = 0) (hc : (cell P T).Nonempty) :
    ∃ p, T = {p} := by
  obtain ⟨z, hz⟩ := hc
  obtain ⟨p, hp⟩ := tight_nonempty hz.1
  rw [hz.2] at hp
  refine ⟨p, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => ?_⟩⟩
  have hb : dirs T = ⊥ := Submodule.finrank_eq_zero.1 h0
  have := vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hp)
  rw [show vectorSpan ℝ (T : Set (E d)) = ⊥ from hb, Submodule.mem_bot, vsub_eq_sub] at this
  exact sub_eq_zero.1 this

/-- The cones of the vertices together cover `ℝ ^ d`, and they overlap only in sets of volume `0`.
So `V_0` is the volume of the unit ball. -/
lemma coeff_zero {P : Finset (E d)} (hP : P.Nonempty) :
    coeff P 0 = volume.real (closedBall (0 : E d) 1) := by
  classical
  let D : Finset (E d) → Set (E d) := fun T => cone P T ∩ closedBall 0 1
  let I := (P.powerset.filter fun T => dim T = 0).filter fun T => (cell P T).Nonempty
  have mD : ∀ T, MeasurableSet (D T) := fun T =>
    (closed_cone P T).measurableSet.inter measurableSet_closedBall
  have hI : ∀ {T}, T ∈ I → T ⊆ P ∧ dim T = 0 ∧ (cell P T).Nonempty := fun h => by
    simpa [I, and_assoc] using h
  -- the piece of a vertex is a translate of its cone in the ball
  have e1 : coeff P 0 = ∑ T ∈ I, volume.real (D T) := by
    unfold coeff
    rw [← Finset.sum_filter_of_ne (p := fun T => (cell P T).Nonempty) fun T _ h => by
      by_contra hc; rw [piece_empty hc] at h; simp at h]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, h0, z, hz⟩ := hI hT
    have hb : dirs T = ⊥ := Submodule.finrank_eq_zero.1 h0
    have : piece P T 1 = (fun u => z + u) '' D T := by
      ext x
      constructor
      · rintro ⟨z', hz', u, hu, h1, rfl⟩
        have := cell_dirs hz hz'
        rw [hb, Submodule.mem_bot, sub_eq_zero] at this
        exact ⟨u, ⟨hu, by simpa using h1⟩, by simp only [this]⟩
      · rintro ⟨u, ⟨hu, h1⟩, rfl⟩
        exact ⟨z, hz, u, hu, by simpa using h1, rfl⟩
    rw [this, Measure.real, Measure.real]
    congr 1
    simp [image_add_left]
  have single : ∀ {T T' : Finset (E d)} {u : E d}, T ∈ I → T' ∈ I →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → inner ℝ u p ≠ inner ℝ u q) → u ∈ D T → u ∈ D T' → T = T' := by
    intro T T' u hT hT' hu h h'
    obtain ⟨p, rfl⟩ := vertex (hI hT).2.1 (hI hT).2.2
    obtain ⟨q, rfl⟩ := vertex (hI hT').2.1 (hI hT').2.2
    have hp : p ∈ P := (hI hT).1 (by simp)
    have hq : q ∈ P := (hI hT').1 (by simp)
    have h1 := h.1 q (subset_convexHull ℝ _ hq) p (by simp)
    have h2 := h'.1 p (subset_convexHull ℝ _ hp) q (by simp)
    by_contra hne
    exact hu p hp q hq (fun e => hne (by rw [e])) (le_antisymm h2 h1)
  rw [e1, ← measureReal_biUnion_finset₀ (h := fun T _ =>
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne)]
  · refine measureReal_congr ?_
    filter_upwards [ae_different P] with u hu
    refine ⟨?_, fun hb => ?_⟩
    · intro h
      simp only [mem_iUnion] at h
      obtain ⟨T, _, h⟩ := h
      exact h.2
    · -- the point of `P` with the greatest product with `u`
      obtain ⟨p, hp, hmax⟩ := P.exists_max_image (fun p => inner ℝ u p) hP
      have hpK : p ∈ hull P := subset_convexHull ℝ _ hp
      have hcone : u ∈ cone P (tight P p) := by
        rw [← normal_iff hpK]
        intro y hy
        have half : Convex ℝ {w : E d | inner ℝ u w ≤ inner ℝ u p} := by
          intro a ha b hb s t hs ht hst
          simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at ha hb ⊢
          calc _ ≤ s * inner ℝ u p + t * inner ℝ u p := by gcongr
            _ = _ := by rw [← add_mul, hst, one_mul]
        have : y ∈ {w : E d | inner ℝ u w ≤ inner ℝ u p} :=
          convexHull_min (fun q hq => hmax q hq) half hy
        rw [inner_sub_right]; have h' : inner ℝ u y ≤ inner ℝ u p := this; linarith
      have pt : p ∈ tight P p := by
        refine Finset.mem_filter.2 ⟨hp, 1, one_pos, ?_⟩
        simpa using hpK
      have one : tight P p = {p} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨pt, fun q hq => ?_⟩
        by_contra hne
        have hqP := tight_subset P p hq
        exact hu q hqP p hp hne (le_antisymm (hmax q hqP) (hcone p hpK q hq))
      simp only [mem_iUnion]
      refine ⟨tight P p, ?_, hcone, hb⟩
      simp only [I, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨tight_subset P p, ?_⟩, p, hpK, rfl⟩
      rw [one]; unfold dim dirs; simp
  · intro T hT T' hT' hne
    refine measure_mono_null (t := {u | ¬ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → inner ℝ u p ≠ inner ℝ u q}) ?_
      (ae_iff.1 (ae_different P))
    rintro u ⟨h, h'⟩ hu
    exact hne (single hT hT' hu h h')
  · exact fun T _ => (mD T).nullMeasurableSet

/-! ### The coefficient `V_1` of a polygon -/

/-- Length: the measures `μHE[1]` and `μH[1]` agree. -/
lemma length_eq {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[1] : Measure X) = μH[1] := by
  have h1 : (μHE[1] : Measure ℝ) = volume := by
    have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
    rwa [finrank_self] at this
  have e1 := euclideanHausdorffMeasure_def (X := ℝ) 1
  have e2 := euclideanHausdorffMeasure_def (X := X) 1
  generalize addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    μH[((1 : ℕ) : ℝ)] = c at e1 e2
  rw [Nat.cast_one] at e1 e2
  rw [h1, hausdorffMeasure_real] at e1
  have h2 : (volume : Measure ℝ) (Icc 0 1) = c * volume (Icc (0 : ℝ) 1) := by
    conv_lhs => rw [e1]
    rfl
  have hc : c = 1 := by simpa using h2.symm
  rw [e2, hc, one_smul]

variable {P : Finset (E 2)}

/-- A point in the interior belongs to the face `K`. -/
lemma dim_interior {z : E 2} (hz : z ∈ interior (hull P)) : dim (tight P z) = 2 := by
  have all : tight P z = P := by
    classical
    refine Finset.filter_true_of_mem fun p _ => ?_
    have c : Continuous fun δ : ℝ => z + δ • (z - p) := by fun_prop
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), z + δ • (z - p) ∈ interior (hull P) :=
      nhdsWithin_le_nhds (c.continuousAt.eventually_mem (by
        simpa using isOpen_interior.mem_nhds hz))
    obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, interior_subset h1⟩
  have top : affineSpan ℝ (P : Set (E 2)) = ⊤ := affineSpan_eq_top_of_nonempty_interior ⟨z, hz⟩
  rw [all]; unfold dim dirs
  rw [← direction_affineSpan, top, AffineSubspace.direction_top, finrank_top]; simp

/-- At a point of the border there is a normal vector. -/
lemma exists_normal (hi : (interior (hull P)).Nonempty) {z : E 2} (hz : z ∈ hull P)
    (hz' : z ∉ interior (hull P)) : ∃ u ∈ cone P (tight P z), u ≠ 0 := by
  obtain ⟨f, f0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (P : Set (E 2))) hz' hi
  obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ (E 2)).surjective f
  refine ⟨u, (normal_iff hz u).1 fun y hy => ?_, fun h => f0 (by rw [h, map_zero])⟩
  have := hf y hy
  simp only [InnerProductSpace.toDual_apply_apply] at this
  rw [inner_sub_right]; linarith

/-- The border consists of the faces of dimension at most `1`. -/
lemma border_dim (hi : (interior (hull P)).Nonempty) {z : E 2} (hz : z ∈ hull P) :
    z ∈ frontier (hull P) ↔ dim (tight P z) ≤ 1 := by
  rw [(compact_hull P).isClosed.frontier_eq]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨u, hu, u0⟩ := exists_normal hi hz h
    have ho := cone_orthogonal (tight_subset P z) hu
    have h1 := (dirs (tight P z)).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : finrank ℝ (dirs (tight P z))ᗮ ≠ 0 := by
      intro h0
      rw [Submodule.finrank_eq_zero] at h0
      rw [h0, Submodule.mem_bot] at ho
      exact u0 ho
    unfold dim; omega
  · intro h
    refine ⟨hz, fun h' => ?_⟩
    rw [dim_interior h'] at h; omega

/-- For a side the cone is a half-line, which meets `B` in a segment of length `1`. So the piece of
a side has the length of the side as its volume. -/
lemma side (hi : (interior (hull P)).Nonempty) {T : Finset (E 2)} (hT : T ⊆ P) (h1 : dim T = 1)
    (hc : (cell P T).Nonempty) : volume (piece P T 1) = μH[1] (cell P T) := by
  obtain ⟨z, hz⟩ := hc
  have ho1 : finrank ℝ (dirs T)ᗮ = 1 := by
    have := (dirs T).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at this; unfold dim at h1; omega
  have face : volume (facePart P T z) = μH[1] (cell P T) := by
    have v := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := dirs T)
    rw [show finrank ℝ (dirs T) = 1 from h1, length_eq] at v
    have iso : Isometry fun a : dirs T => a.1 + z :=
      (isometry_add_right z).comp isometry_subtypeVal
    have im : (fun a : dirs T => a.1 + z) '' facePart P T z = cell P T := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        exact ⟨⟨x - z, cell_dirs hz hx⟩, by simpa [facePart] using hx, by simp⟩
    rw [← v, ← im, iso.hausdorffMeasure_image (Or.inl zero_le_one)]
  have half : volume (conePart P T 1) = 1 := by
    have v := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := (dirs T)ᗮ)
    rw [ho1, length_eq] at v
    -- the unit normal vector of the side
    obtain ⟨u, hu, u0⟩ : ∃ u ∈ cone P T, u ≠ 0 := by
      have hz' : z ∉ interior (hull P) := fun h => by
        have := dim_interior h; rw [hz.2, h1] at this; omega
      have := exists_normal hi hz.1 hz'
      rwa [hz.2] at this
    set n := ‖u‖⁻¹ • u with hn
    have nn : ‖n‖ = 1 := by
      rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 u0)]
    have hnc : n ∈ cone P T := smul_mem_cone hu (by positivity)
    have n0 : n ≠ 0 := fun h => by rw [h, norm_zero] at nn; exact zero_ne_one nn
    -- the opposite vector is not in the cone, as `K` has interior points
    have opp : -n ∉ cone P T := by
      intro h
      obtain ⟨p, hp⟩ := tight_nonempty hz.1
      rw [hz.2] at hp
      have flat : hull P ⊆ {x : E 2 | inner ℝ n x = inner ℝ n p} := fun y hy => by
        have a1 := hnc y hy p hp
        have a2 := h y hy p hp
        rw [inner_neg_left, inner_neg_left] at a2
        exact le_antisymm a1 (by linarith)
      have zero := measure_mono_null (interior_subset.trans flat) (HamSandwich.null_plane n0 _)
      exact (isOpen_interior.measure_pos volume hi).ne' zero
    have im : (fun b : (dirs T)ᗮ => (b : E 2)) '' conePart P T 1 = segment ℝ 0 n := by
      rw [segment_eq_image']
      ext x; constructor
      · rintro ⟨b, ⟨hb, hb1⟩, rfl⟩
        obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨n, cone_orthogonal hT hnc⟩ : (dirs T)ᗮ)
          (fun h => n0 (congrArg Subtype.val h))).1 ho1 b
        have hs' : b.1 = s • n := (congrArg Subtype.val hs).symm
        have s0 : 0 ≤ s := by
          by_contra hneg
          push Not at hneg
          apply opp
          have := smul_mem_cone hb (r := (-s)⁻¹) (inv_nonneg.2 (by linarith))
          rw [hs', smul_smul] at this
          have e : (-s)⁻¹ * s = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
          rwa [e, neg_one_smul] at this
        rw [hs', norm_smul, nn, mul_one, Real.norm_eq_abs, abs_of_nonneg s0] at hb1
        exact ⟨s, ⟨s0, hb1⟩, by simp [hs']⟩
      · rintro ⟨s, ⟨s0, s1⟩, rfl⟩
        have hm : s • n ∈ cone P T := smul_mem_cone hnc s0
        refine ⟨⟨s • n, cone_orthogonal hT hm⟩, ⟨hm, ?_⟩, by simp⟩
        change ‖s • n‖ ≤ 1
        rwa [norm_smul, nn, mul_one, Real.norm_eq_abs, abs_of_nonneg s0]
    have iso : Isometry fun b : (dirs T)ᗮ => (b : E 2) := isometry_subtypeVal
    rw [← v, ← iso.hausdorffMeasure_image (Or.inl zero_le_one), im,
      hausdorffMeasure_segment, edist_dist, dist_eq_norm, zero_sub, norm_neg, nn, ENNReal.ofReal_one]
  rw [volume_piece hT hz, face, half, mul_one]

/-- For a polygon with interior points `V_1` is the perimeter, the length of the border. -/
lemma coeff_one (hi : (interior (hull P)).Nonempty) :
    coeff P 1 = (μH[1] (frontier (hull P))).toReal := by
  classical
  have hP : P.Nonempty := by
    have := convexHull_nonempty_iff.1 (hi.mono interior_subset)
    exact_mod_cast this
  let J := P.powerset.filter fun T => dim T ≤ 1
  have un : frontier (hull P) = ⋃ T ∈ J, cell P T := by
    ext z
    simp only [mem_iUnion, J, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      have hz : z ∈ hull P := (compact_hull P).isClosed.frontier_subset h
      exact ⟨tight P z, ⟨tight_subset P z, (border_dim hi hz).1 h⟩, hz, rfl⟩
    · rintro ⟨T, ⟨_, h⟩, hz, rfl⟩
      exact (border_dim hi hz).2 h
  have zero : ∀ T ∈ J, dim T ≠ 1 → μH[1] (cell P T) = 0 := by
    intro T hT h
    have h0 : dim T = 0 := by have := (Finset.mem_filter.1 hT).2; omega
    have hb : dirs T = ⊥ := Submodule.finrank_eq_zero.1 h0
    have sub : (cell P T).Subsingleton := fun x hx y hy => by
      have := cell_dirs hx hy
      rw [hb, Submodule.mem_bot, sub_eq_zero] at this
      exact this.symm
    have := nullSingletonClass_hausdorff (E 2) (d := 1) one_pos
    exact sub.measure_zero _
  have one : ∀ T ∈ J, dim T = 1 → volume (piece P T 1) = μH[1] (cell P T) := by
    intro T hT h
    by_cases hc : (cell P T).Nonempty
    · exact side hi (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) h hc
    · rw [piece_empty hc, not_nonempty_iff_eq_empty.1 hc, measure_empty, measure_empty]
  have fin : ∀ T ∈ J, μH[1] (cell P T) ≠ ⊤ := by
    intro T hT
    by_cases h : dim T = 1
    · rw [← one T hT h]
      exact (piece_lt_top hP (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) 1).ne
    · rw [zero T hT h]; exact ENNReal.zero_ne_top
  rw [un, measure_biUnion_finset _ fun T _ => measurable_cell P T, ENNReal.toReal_sum fin]
  · have sub : (P.powerset.filter fun T => dim T = 1) ⊆ J := fun T hT => by
      rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, hT.2.le⟩
    rw [coeff, ← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [Measure.real, one T (sub hT) (Finset.mem_filter.1 hT).2]
    · intro T hT h
      rw [zero T hT fun h' => h (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hT).1, h'⟩)]; simp
  · intro T _ T' _ h
    rw [Function.onFun, disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    exact h (h1.symm.trans h2)

/-! ### Step 2: all convex bodies -/

/-- Closed neighbourhoods of a compact set. -/
lemma near {K : Set (E d)} (hK : IsCompact K) (ε : ℝ) :
    K + closedBall 0 ε = {x | infDist x K ≤ ε} ∨ K = ∅ := by
  rcases K.eq_empty_or_nonempty with h | hne
  · exact Or.inr h
  · left
    ext x
    constructor
    · rintro ⟨k, hk, b, hb, rfl⟩
      have hb' : ‖b‖ ≤ ε := by simpa using hb
      refine (infDist_le_dist_of_mem hk).trans ?_
      simpa [dist_eq_norm] using hb'
    · intro h
      obtain ⟨k, hk, e⟩ := hK.exists_infDist_eq_dist hne x
      refine ⟨k, hk, x - k, ?_, by simp⟩
      rw [mem_closedBall_zero_iff, ← dist_eq_norm, ← e]; exact h

/-- The volume of `K + (ε + r) B` tends to that of `K + ε B` for `r → 0`. -/
lemma continuous_near {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun m : ℕ => volume.real (K + closedBall 0 (ε + 1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (volume.real (K + closedBall 0 ε))) := by
  have comp : IsCompact (K + closedBall 0 ε) := hK.add (isCompact_closedBall _ _)
  have h1 := (tendsto_measure_cthickening_of_isCompact (μ := volume) comp).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 := (ENNReal.tendsto_toReal comp.measure_lt_top.ne).comp h1
  refine h2.congr fun m => ?_
  have hm : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  simp only [Function.comp, Measure.real]
  congr 2
  have e : closedBall (0 : E d) (ε + 1 / ((m : ℝ) + 1)) =
      closedBall 0 ε + closedBall 0 (1 / ((m : ℝ) + 1)) := by
    rw [closedBall_add_closedBall hε hm, add_zero]
  rw [e, ← add_assoc]
  have hne' : (K + closedBall 0 ε).Nonempty := hne.add ⟨0, by simpa using hε⟩
  rcases near comp (1 / ((m : ℝ) + 1)) with h | h
  · rw [h, cthickening_eq_preimage_infEDist]
    ext x
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, infDist]
    exact ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne') hm
  · exact absurd h hne'.ne_empty

/-- There is a polytope between `K` and `K + r B`. -/
lemma between {K : Set (E d)} (hK : IsCompact K) (cK : Convex ℝ K) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (E d), K ⊆ hull P ∧ hull P ⊆ K + closedBall 0 r := by
  have h : K + ball 0 r ∈ 𝓝ˢ K := by
    rw [mem_nhdsSet_iff_forall]
    intro x hx
    exact (isOpen_ball.add_left).mem_nhds ⟨x, hx, 0, by simpa using hr, by simp⟩
  obtain ⟨P, h1, h2⟩ := cK.exists_subset_interior_convexHull_finset_of_isCompact hK h
  exact ⟨P, h1.trans interior_subset, h2.trans (add_subset_add_left ball_subset_closedBall)⟩

open Polynomial in
/-- The coefficients of a polynomial of degree at most `d` are fixed linear combinations of its
values at `0, 1, …, d`. -/
lemma combination (d : ℕ) (j : ℕ) (hj : j ≤ d) : ∃ w : ℕ → ℝ, ∀ V : ℕ → ℝ,
    V j = ∑ i ∈ Finset.range (d + 1), w i * ∑ l ∈ Finset.range (d + 1), V l * (i : ℝ) ^ (d - l) := by
  refine ⟨fun i => (Lagrange.basis (Finset.range (d + 1)) (fun i : ℕ => (i : ℝ)) i).coeff (d - j),
    fun V => ?_⟩
  let p : ℝ[X] := ∑ l ∈ Finset.range (d + 1), C (V l) * X ^ (d - l)
  have hp : p.degree < (Finset.range (d + 1)).card := by
    rw [Finset.card_range]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun l _ => ?_)
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast (by omega : d - l < d + 1)
  have e := Lagrange.eq_interpolate (s := Finset.range (d + 1)) (v := fun i : ℕ => (i : ℝ))
    (fun a _ b _ h => Nat.cast_injective (R := ℝ) h) hp
  have h1 : p.coeff (d - j) = V j := by
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l hl hne
      have := Finset.mem_range.1 hl
      rw [ite_eq_right (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have h2 : ∀ i : ℕ, p.eval (i : ℝ) = ∑ l ∈ Finset.range (d + 1), V l * (i : ℝ) ^ (d - l) := by
    intro i; simp [p, eval_finsetSum]
  rw [← h1]
  conv_lhs => rw [e]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, h2]; ring

/-- **Step 2.** The formula holds for all `K`: the polynomials for polytopes `K_m` with
`K ⊆ K_m ⊆ K + B/m` converge, so their coefficients converge. -/
lemma step2 {K : Set (E d)} (hK : IsCompact K) (cK : Convex ℝ K) (hne : K.Nonempty) :
    ∃ V : ℕ → ℝ, (∀ j ≤ d, 0 ≤ V j) ∧ V 0 = volume.real (closedBall (0 : E d) 1) ∧
      ∀ ε : ℝ, 0 ≤ ε → volume.real (K + closedBall 0 ε) =
        ∑ j ∈ Finset.range (d + 1), V j * ε ^ (d - j) := by
  choose P h1 h2 using fun m : ℕ => between hK cK (r := 1 / ((m : ℝ) + 1)) (by positivity)
  have hP : ∀ m, (P m).Nonempty := fun m => by
    have := convexHull_nonempty_iff.1 (hne.mono (h1 m)); exact_mod_cast this
  -- convergence of the values
  have conv : ∀ ε : ℝ, 0 ≤ ε → Tendsto (fun m => ∑ j ∈ Finset.range (d + 1),
      coeff (P m) j * ε ^ (d - j)) atTop (𝓝 (volume.real (K + closedBall 0 ε))) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (continuous_near hK hne hε) (fun m => ?_) fun m => ?_
    · simp only
      rw [← formula (hP m) hε]
      exact measureReal_mono (add_subset_add_right (h1 m)) (compact_near (P m) ε).measure_lt_top.ne
    · simp only
      rw [← formula (hP m) hε]
      refine measureReal_mono ?_ (hK.add (isCompact_closedBall _ _)).measure_lt_top.ne
      refine (add_subset_add_right (h2 m)).trans ?_
      rw [add_assoc, closedBall_add_closedBall (by positivity) hε, add_zero, add_comm ε]
  -- convergence of the coefficients
  have lim : ∀ j, ∃ v, j ≤ d → Tendsto (fun m => coeff (P m) j) atTop (𝓝 v) := by
    intro j
    by_cases hj : j ≤ d
    · obtain ⟨w, hw⟩ := combination d j hj
      refine ⟨∑ i ∈ Finset.range (d + 1), w i * volume.real (K + closedBall 0 (i : ℝ)), fun _ => ?_⟩
      simp_rw [fun m => hw (coeff (P m))]
      exact tendsto_finsetSum _ fun i _ => (conv i (Nat.cast_nonneg i)).const_mul (w i)
    · exact ⟨0, fun h => absurd h hj⟩
  choose V hV using lim
  refine ⟨V, fun j hj => ge_of_tendsto' (hV j hj) fun m => coeff_nonneg _ _, ?_, fun ε hε => ?_⟩
  · refine tendsto_nhds_unique (hV 0 (Nat.zero_le _)) ?_
    simp_rw [fun m => coeff_zero (hP m)]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (conv ε hε) (tendsto_finsetSum _ fun j hj => ?_)
    exact (hV j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).mul_const _

/-- For `ε = 0` the formula gives `V_d = λ(K)`. -/
lemma top_coeff {K : Set (E d)} {V : ℕ → ℝ} (h : volume.real (K + closedBall 0 (0 : ℝ)) =
    ∑ j ∈ Finset.range (d + 1), V j * (0 : ℝ) ^ (d - j)) : V d = volume.real K := by
  rw [closedBall_zero, singleton_zero, add_zero, Finset.sum_eq_single d] at h
  · rw [h]; simp
  · intro j hj hne
    have := Finset.mem_range.1 hj
    rw [zero_pow (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h

/-- `geo.discrete.steiner.proof`, Steiner's formula. Let `K ⊂ ℝ^d` be compact, convex and not empty.
For `ε ≥ 0` the set `K + εB` consists of the points with a distance of at most `ε` from `K`. There
are numbers `V_0, …, V_d ≥ 0` with `λ(K + εB) = ∑ V_j ε^(d-j)` for all `ε ≥ 0`; `V_d = λ(K)`, and
`V_0` is the volume of `B`. If `d = 2` and `K` is a convex polygon with interior points, then `V_1`
is the perimeter, the length (one-dimensional Hausdorff measure) of the border of `K`. -/
theorem steiner {K : Set (E d)} (hK : IsCompact K) (cK : Convex ℝ K) (hne : K.Nonempty) :
    (∀ ε : ℝ, 0 ≤ ε → K + closedBall 0 ε = {x | infDist x K ≤ ε}) ∧
    ∃ V : ℕ → ℝ, (∀ j ≤ d, 0 ≤ V j) ∧
      (∀ ε : ℝ, 0 ≤ ε → volume.real (K + closedBall 0 ε) =
        ∑ j ∈ Finset.range (d + 1), V j * ε ^ (d - j)) ∧
      V d = volume.real K ∧ V 0 = volume.real (closedBall (0 : E d) 1) ∧
      (d = 2 → (∃ P : Finset (E d), K = convexHull ℝ (P : Set (E d))) → (interior K).Nonempty →
        V 1 = (μH[1] (frontier K)).toReal) := by
  refine ⟨fun ε _ => (near hK ε).resolve_right hne.ne_empty, ?_⟩
  by_cases hp : ∃ P : Finset (E d), K = convexHull ℝ (P : Set (E d))
  · obtain ⟨P, rfl⟩ := hp
    have hP : P.Nonempty := by have := convexHull_nonempty_iff.1 hne; exact_mod_cast this
    refine ⟨coeff P, fun j _ => coeff_nonneg P j, fun ε hε => formula hP hε,
      top_coeff (formula hP le_rfl), coeff_zero hP, ?_⟩
    rintro rfl - hi
    exact coeff_one hi
  · obtain ⟨V, h1, h2, h3⟩ := step2 hK cK hne
    exact ⟨V, h1, h3, top_coeff (h3 0 le_rfl), h2, fun _ h => absurd h hp⟩

end Arche.Lessons.DiscreteGeometry.Steiner
