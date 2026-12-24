import Arche.Lessons.DiscreteGeometry.HamSandwich
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Steiner's formula for a polytope

Step 1 of `geo.discrete.steiner.proof`; the certificate is in `Steiner.lean`.

`K` is the hull of the finite set `P`. For a point `z ∈ K` let `tight z` be the set of the points
of `P` in the smallest face that contains `z`; this face is the hull of `tight z`. So the relative
interior of the face `F = conv T` is `cell T`, the set of all `z ∈ K` with `tight z = T`; it is
empty if `T` does not belong to a face. The normal cone `N_F` is `cone T`.
-/

namespace Arche.Lessons.DiscreteGeometry.SteinerPolytope

open MeasureTheory Set Metric Module
open scoped Pointwise

variable {d : ℕ}

/-- The space `ℝ ^ d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The polytope. -/
abbrev hull (P : Finset (E d)) : Set (E d) := convexHull ℝ (P : Set (E d))

lemma compact_hull (P : Finset (E d)) : IsCompact (hull P) := P.finite_toSet.isCompact_convexHull ℝ

/-- `p` is in the smallest face of `z`: one can go from `z` a little away from `p`. -/
def Tight (P : Finset (E d)) (z p : E d) : Prop := ∃ δ > (0 : ℝ), z + δ • (z - p) ∈ hull P

open Classical in
/-- The points of `P` in the smallest face that contains `z`. -/
noncomputable def tight (P : Finset (E d)) (z : E d) : Finset (E d) := P.filter (Tight P z)

/-- The relative interior of the face with the points `T`. -/
def cell (P T : Finset (E d)) : Set (E d) := {z | z ∈ hull P ∧ tight P z = T}

/-- The cone `N_F` of the face `F` with the points `T`. -/
def cone (P T : Finset (E d)) : Set (E d) :=
  {u | ∀ y ∈ hull P, ∀ p ∈ T, inner ℝ u y ≤ inner ℝ u p}

/-- The directions of the face with the points `T`. -/
noncomputable abbrev dirs (T : Finset (E d)) : Submodule ℝ (E d) := vectorSpan ℝ (T : Set (E d))

/-- The dimension of the face with the points `T`. -/
noncomputable abbrev dim (T : Finset (E d)) : ℕ := finrank ℝ (dirs T)

/-! ### Faces -/

lemma tight_subset (P : Finset (E d)) (z : E d) : tight P z ⊆ P := by
  classical exact Finset.filter_subset _ _

/-- Each point of `K` is in the hull of `tight z`, since a point of `P` with a positive weight is in
the smallest face. -/
lemma mem_hull_tight {P : Finset (E d)} {z : E d} (hz : z ∈ hull P) :
    z ∈ convexHull ℝ (tight P z : Set (E d)) := by
  classical
  obtain ⟨w, w0, w1, wz⟩ := Finset.mem_convexHull'.1 hz
  have pos : ∀ p ∈ P, p ∉ tight P z → w p = 0 := by
    intro p hp hpt
    by_contra hne
    have wp : 0 < w p := lt_of_le_of_ne (w0 p hp) (Ne.symm hne)
    refine hpt (Finset.mem_filter.2 ⟨hp, w p, wp, Finset.mem_convexHull'.2
      ⟨fun q => (1 + w p) * w q - if q = p then w p else 0, fun q hq => ?_, ?_, ?_⟩⟩)
    · by_cases h : q = p
      · subst h; simp only [ite_true]; nlinarith
      · simp only [h, ite_false, sub_zero]; have := w0 q hq; positivity
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, w1, Finset.sum_ite_eq' P p]
      simp [hp]
    · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, wz, ite_smul,
        zero_smul, Finset.sum_ite_eq', hp, ite_true]
      rw [add_smul, one_smul, smul_sub]; abel
  refine Finset.mem_convexHull'.2 ⟨w, fun p hp => w0 p (tight_subset P z hp), ?_, ?_⟩
  · rw [← w1]; exact Finset.sum_subset (tight_subset P z) fun p hp h => pos p hp h
  · refine Eq.trans ?_ wz
    exact Finset.sum_subset (tight_subset P z) fun p hp h => by rw [pos p hp h, zero_smul]

lemma tight_nonempty {P : Finset (E d)} {z : E d} (hz : z ∈ hull P) : (tight P z).Nonempty := by
  have := convexHull_nonempty_iff.1 ⟨z, mem_hull_tight hz⟩
  exact_mod_cast this

/-- The vectors that are normal to `K` at `z` form the cone of the face of `z`. -/
lemma normal_iff {P : Finset (E d)} {z : E d} (hz : z ∈ hull P) (u : E d) :
    (∀ y ∈ hull P, inner ℝ u (y - z) ≤ 0) ↔ u ∈ cone P (tight P z) := by
  classical
  constructor
  · intro h y hy p hp
    obtain ⟨δ, hδ, hm⟩ := (Finset.mem_filter.1 hp).2
    have h1 := h _ hm
    rw [add_sub_cancel_left, real_inner_smul_right, inner_sub_right] at h1
    have h2 := h y hy
    rw [inner_sub_right] at h2
    have h3 : inner ℝ u z - inner ℝ u p ≤ 0 := by
      by_contra hc; push Not at hc; have := mul_pos hδ hc; linarith
    linarith
  · intro h y hy
    have half : Convex ℝ {w : E d | inner ℝ u y ≤ inner ℝ u w} := by
      intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at ha hb ⊢
      calc inner ℝ u y = s * inner ℝ u y + t * inner ℝ u y := by rw [← add_mul, hst, one_mul]
        _ ≤ _ := by gcongr
    have : z ∈ {w : E d | inner ℝ u y ≤ inner ℝ u w} :=
      convexHull_min (fun p hp => h y hy p hp) half (mem_hull_tight hz)
    rw [inner_sub_right]; have h' : inner ℝ u y ≤ inner ℝ u z := this; linarith

/-- The relative interior of a face lies in a translate of its directions. -/
lemma cell_dirs {P T : Finset (E d)} {z z' : E d} (hz : z ∈ cell P T) (hz' : z' ∈ cell P T) :
    z' - z ∈ dirs T := by
  have h : ∀ {w}, w ∈ cell P T → w ∈ affineSpan ℝ (T : Set (E d)) := fun hw => by
    have := mem_hull_tight hw.1
    rw [hw.2] at this
    exact convexHull_subset_affineSpan _ this
  have := AffineSubspace.vsub_mem_direction (h hz') (h hz)
  rwa [direction_affineSpan] at this

/-- The cone `N_F` is orthogonal to the face. -/
lemma cone_orthogonal {P T : Finset (E d)} (hT : T ⊆ P) {u : E d} (hu : u ∈ cone P T) :
    u ∈ (dirs T)ᗮ := by
  have sub : ∀ {p}, p ∈ T → p ∈ hull P := fun hp => subset_convexHull ℝ _ (hT hp)
  have : dirs T ≤ (ℝ ∙ u)ᗮ := by
    change Submodule.span ℝ ((T : Set (E d)) -ᵥ (T : Set (E d))) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ u (p - q) = 0
    rw [inner_sub_right, sub_eq_zero]
    exact le_antisymm (hu p (sub hp) q hq) (hu q (sub hq) p hp)
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this hv)

/-! ### Nearest points -/

lemma exists_nearest {P : Finset (E d)} (hP : P.Nonempty) (x : E d) :
    ∃ z ∈ hull P, ∀ y ∈ hull P, inner ℝ (x - z) (y - z) ≤ 0 := by
  obtain ⟨z, hz, h⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := hull P) (convexHull_nonempty_iff.2 (by exact_mod_cast hP)) (compact_hull P).isComplete
    (convex_convexHull ℝ _) x
  exact ⟨z, hz, (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hz).1 h⟩

lemma nearest_unique {P : Finset (E d)} {x z z' : E d} (hz : z ∈ hull P) (hz' : z' ∈ hull P)
    (h : ∀ y ∈ hull P, inner ℝ (x - z) (y - z) ≤ 0)
    (h' : ∀ y ∈ hull P, inner ℝ (x - z') (y - z') ≤ 0) : z = z' := by
  have h1 := h z' hz'
  have h2 := h' z hz
  have e : inner ℝ (x - z) (z' - z) + inner ℝ (x - z') (z - z') = ‖z' - z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← neg_sub z' z, inner_neg_right, ← sub_eq_add_neg,
      ← inner_sub_left]
    congr 1; abel
  have : ‖z' - z‖ ^ 2 ≤ 0 := by linarith
  have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-! ### The pieces -/

/-- The points `z + u` with `z` in the relative interior of the face, `u` in its cone and
`|u| ≤ ε`. -/
def piece (P T : Finset (E d)) (ε : ℝ) : Set (E d) :=
  {x | ∃ z ∈ cell P T, ∃ u ∈ cone P T, ‖u‖ ≤ ε ∧ x = z + u}

/-- The points near `K` are divided according to the face that contains the nearest point. -/
lemma union_pieces {P : Finset (E d)} (hP : P.Nonempty) (ε : ℝ) :
    hull P + closedBall 0 ε = ⋃ T ∈ P.powerset, piece P T ε := by
  ext x
  simp only [mem_iUnion, Finset.mem_powerset]
  constructor
  · rintro ⟨k, hk, b, hb, rfl⟩
    obtain ⟨z, hz, h⟩ := exists_nearest hP (k + b)
    refine ⟨tight P z, tight_subset P z, z, ⟨hz, rfl⟩, k + b - z, (normal_iff hz _).1 h, ?_,
      by simp only; abel⟩
    have hb' : ‖b‖ ≤ ε := by simpa using hb
    refine le_trans ?_ hb'
    have h1 := h k hk
    have e : b = (k + b - z) - (k - z) := by abel
    have e2 : ‖b‖ ^ 2 = ‖k + b - z‖ ^ 2 - 2 * inner ℝ (k + b - z) (k - z) + ‖k - z‖ ^ 2 := by
      nth_rw 1 [e]; exact norm_sub_sq_real _ _
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg ‖k - z‖]
  · rintro ⟨T, _, z, hz, u, _, hu, rfl⟩
    exact ⟨z, hz.1, u, by simpa using hu, rfl⟩

/-- `z` and `u` are determined by `z + u`, so the pieces are disjoint. -/
lemma disjoint_pieces (P : Finset (E d)) (ε : ℝ) {T T' : Finset (E d)} (h : T ≠ T') :
    Disjoint (piece P T ε) (piece P T' ε) := by
  rw [disjoint_left]
  rintro x ⟨z, hz, u, hu, _, rfl⟩ ⟨z', hz', u', hu', _, e⟩
  apply h
  have n1 := (normal_iff hz.1 u).2 (by rw [hz.2]; exact hu)
  have n2 := (normal_iff hz'.1 u').2 (by rw [hz'.2]; exact hu')
  have : z = z' := nearest_unique (x := z + u) hz.1 hz'.1
    (by rwa [add_sub_cancel_left]) (by rwa [e, add_sub_cancel_left])
  rw [← hz.2, ← hz'.2, this]

/-! ### The volume of a piece -/

/-- The part of the face in coordinates of its directions. -/
def facePart (P T : Finset (E d)) (z : E d) : Set (dirs T) := {a | a.1 + z ∈ cell P T}

/-- The part of the cone in the orthogonal space. -/
def conePart (P T : Finset (E d)) (ε : ℝ) : Set (dirs T)ᗮ := {b | b.1 ∈ cone P T ∧ ‖b.1‖ ≤ ε}

/-- The piece is a product. -/
lemma piece_product {P T : Finset (E d)} (hT : T ⊆ P) {z : E d} (hz : z ∈ cell P T) (ε : ℝ) :
    ((dirs T).measurableEquivProd z).symm ⁻¹' piece P T ε = facePart P T z ×ˢ conePart P T ε := by
  ext ⟨a, b⟩
  rw [mem_preimage, Submodule.measurableEquivProd_symm_apply, mem_prod, vadd_eq_add]
  constructor
  · rintro ⟨z', hz', u, hu, hε, e⟩
    -- compare the two parts of the orthogonal sum
    have h1 : z' - z - a.1 = b.1 - u := by
      have : z' = a.1 + b.1 + z - u := by rw [e]; abel
      rw [this]; abel
    have h2 : z' - z - a.1 ∈ dirs T := Submodule.sub_mem _ (cell_dirs hz hz') a.2
    have h3 : b.1 - u ∈ (dirs T)ᗮ := Submodule.sub_mem _ b.2 (cone_orthogonal hT hu)
    rw [← h1] at h3
    have h4 : z' - z - a.1 = 0 := by
      have : inner ℝ (z' - z - a.1) (z' - z - a.1) = 0 := (Submodule.mem_orthogonal _ _).1 h3 _ h2
      exact inner_self_eq_zero.1 this
    have h5 : b.1 = u := sub_eq_zero.1 (h1.symm.trans h4)
    have h6 : a.1 + z = z' := by rw [sub_eq_zero] at h4; rw [← h4]; abel
    refine ⟨?_, ?_⟩
    · change a.1 + z ∈ cell P T
      rwa [h6]
    · change b.1 ∈ cone P T ∧ ‖b.1‖ ≤ ε
      rw [h5]; exact ⟨hu, hε⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a.1 + z, ha, b.1, hb.1, hb.2, by abel⟩

/-- The volume of a piece is `λ_j(F) λ_{d-j}(N_F ∩ εB)`. -/
lemma volume_piece {P T : Finset (E d)} (hT : T ⊆ P) {z : E d} (hz : z ∈ cell P T) (ε : ℝ) :
    volume (piece P T ε) = volume (facePart P T z) * volume (conePart P T ε) := by
  have h := ((dirs T).measurePreserving_measurableEquivProd z).symm.measure_preimage_equiv
    (piece P T ε)
  rw [piece_product hT hz, Measure.volume_eq_prod, Measure.prod_prod,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h
  exact h.symm

lemma zero_mem_cone (P T : Finset (E d)) : (0 : E d) ∈ cone P T := fun y _ p _ => by simp

lemma smul_mem_cone {P T : Finset (E d)} {u : E d} (hu : u ∈ cone P T) {r : ℝ} (hr : 0 ≤ r) :
    r • u ∈ cone P T := fun y hy p hp => by
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hu y hy p hp) hr

/-- `N_F ∩ εB` is `ε (N_F ∩ B)`, as `N_F` is a cone. -/
lemma conePart_smul (P T : Finset (E d)) {ε : ℝ} (hε : 0 ≤ ε) :
    conePart P T ε = ε • conePart P T 1 := by
  rcases hε.eq_or_lt with rfl | h
  · have : (conePart P T 1).Nonempty := ⟨0, zero_mem_cone P T, by simp⟩
    rw [zero_smul_set this]
    ext b
    constructor
    · rintro ⟨_, hb⟩
      exact Subtype.ext (norm_eq_zero.1 (le_antisymm hb (norm_nonneg _)))
    · rintro rfl; exact ⟨zero_mem_cone P T, by simp⟩
  · ext b
    rw [mem_smul_set_iff_inv_smul_mem₀ h.ne']
    have n : ‖(ε⁻¹ • b).1‖ = ε⁻¹ * ‖b.1‖ := by
      rw [Submodule.coe_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨smul_mem_cone h1 (inv_nonneg.2 hε), ?_⟩
      rw [n, inv_mul_le_one₀ h]; exact h2
    · rintro ⟨h1, h2⟩
      rw [n, inv_mul_le_one₀ h] at h2
      refine ⟨?_, h2⟩
      have := smul_mem_cone h1 hε
      rwa [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ h.ne', one_smul] at this

lemma piece_empty {P T : Finset (E d)} (h : ¬ (cell P T).Nonempty) (ε : ℝ) : piece P T ε = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro x ⟨z, hz, _⟩; exact h ⟨z, hz⟩

/-- The volume of a piece is its value for `ε = 1` times `ε ^ (d - j)`. -/
lemma piece_scale {P T : Finset (E d)} (hT : T ⊆ P) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (piece P T ε) = volume.real (piece P T 1) * ε ^ (d - dim T) := by
  by_cases h : (cell P T).Nonempty
  · obtain ⟨z, hz⟩ := h
    have r : finrank ℝ (dirs T)ᗮ = d - dim T := by
      have := (dirs T).finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at this; unfold dim; omega
    rw [Measure.real, volume_piece hT hz, conePart_smul P T hε, Measure.addHaar_smul, r,
      Measure.real, volume_piece hT hz, abs_of_nonneg (by positivity)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε _)]
    ring
  · rw [piece_empty h, piece_empty h]; simp

lemma measurable_cell (P T : Finset (E d)) : MeasurableSet (cell P T) := by
  classical
  have m : ∀ p, MeasurableSet {z : E d | z ∈ hull P ∧ Tight P z p} := by
    intro p
    have : {z : E d | z ∈ hull P ∧ Tight P z p} =
        hull P ∩ ⋃ n : ℕ, {z | z + (1 / ((n : ℝ) + 1)) • (z - p) ∈ hull P} := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      refine and_congr_right fun hz => ⟨?_, fun ⟨n, hn⟩ => ⟨_, by positivity, hn⟩⟩
      rintro ⟨δ, hδ, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, ?_⟩
      set s := 1 / ((n : ℝ) + 1) with hs
      have s0 : 0 < s := by positivity
      have e : z + s • (z - p) = (1 - s / δ) • z + (s / δ) • (z + δ • (z - p)) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hδ.ne', sub_smul, one_smul]; abel
      rw [mem_ofPred_eq, e]
      exact convex_convexHull ℝ _ hz h (by rw [sub_nonneg, div_le_one hδ]; exact hn.le)
        (by positivity) (by ring)
    rw [this]
    refine (compact_hull P).isClosed.measurableSet.inter (MeasurableSet.iUnion fun n => ?_)
    exact ((compact_hull P).isClosed.preimage (by fun_prop)).measurableSet
  have e : cell P T = hull P ∩ ⋂ p : E d, ⋂ _ : p ∈ P ∪ T,
      {z | z ∈ hull P ∧ (p ∈ P ∧ Tight P z p ↔ p ∈ T)} := by
    ext z
    simp only [cell, tight, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.ext_iff,
      Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun p _ => ⟨h1, h2 p⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun p => ?_⟩
      by_cases hp : p ∈ P ∪ T
      · exact (h2 p hp).2
      · rw [Finset.mem_union, not_or] at hp; simp [hp.1, hp.2]
  rw [e]
  refine (compact_hull P).isClosed.measurableSet.inter
    (Finset.measurableSet_biInter _ fun p _ => ?_)
  have hK := (compact_hull P).isClosed.measurableSet
  by_cases h1 : p ∈ P <;> by_cases h2 : p ∈ T
  · simpa [h1, h2] using m p
  · have : {z | z ∈ hull P ∧ (p ∈ P ∧ Tight P z p ↔ p ∈ T)} =
        hull P \ {z : E d | z ∈ hull P ∧ Tight P z p} := by
      ext z; simp only [h1, h2, mem_ofPred_eq, mem_sdiff]; tauto
    rw [this]; exact hK.diff (m p)
  · simp [h1, h2]
  · simp only [h1, h2, false_and, and_true]; exact hK

lemma closed_cone (P T : Finset (E d)) : IsClosed (cone P T) := by
  have : cone P T = ⋂ y ∈ hull P, ⋂ p ∈ T, {u : E d | inner ℝ u y ≤ inner ℝ u p} := by
    ext u; simp [cone]
  rw [this]
  exact isClosed_biInter fun y _ => isClosed_biInter fun p _ =>
    isClosed_le (by fun_prop) (by fun_prop)

lemma measurable_piece {P T : Finset (E d)} (hT : T ⊆ P) (ε : ℝ) :
    MeasurableSet (piece P T ε) := by
  by_cases h : (cell P T).Nonempty
  · obtain ⟨z, hz⟩ := h
    rw [← ((dirs T).measurableEquivProd z).symm.measurableSet_preimage, piece_product hT hz]
    refine MeasurableSet.prod ((measurable_cell P T).preimage
      (f := fun a : dirs T => a.1 + z) (by fun_prop)) ?_
    exact (((closed_cone P T).preimage continuous_subtypeVal).inter
      (isClosed_le (f := fun b : (dirs T)ᗮ => ‖b.1‖) (by fun_prop) continuous_const)).measurableSet
  · rw [piece_empty h]; exact MeasurableSet.empty

/-- `V_j`, the sum over the faces of dimension `j`. -/
noncomputable def coeff (P : Finset (E d)) (j : ℕ) : ℝ :=
  ∑ T ∈ P.powerset with dim T = j, volume.real (piece P T 1)

lemma coeff_nonneg (P : Finset (E d)) (j : ℕ) : 0 ≤ coeff P j :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

lemma compact_near (P : Finset (E d)) (ε : ℝ) : IsCompact (hull P + closedBall 0 ε) :=
  (compact_hull P).add (isCompact_closedBall _ _)

lemma piece_lt_top {P T : Finset (E d)} (hP : P.Nonempty) (hT : T ⊆ P) (ε : ℝ) :
    volume (piece P T ε) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (compact_near P ε).measure_lt_top
  rw [union_pieces hP]
  exact subset_biUnion_of_mem (u := fun T => piece P T ε) (Finset.mem_powerset.2 hT)

/-- **Step 1.** Steiner's formula for a polytope: add the volumes for all faces. -/
theorem formula {P : Finset (E d)} (hP : P.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (hull P + closedBall 0 ε) =
      ∑ j ∈ Finset.range (d + 1), coeff P j * ε ^ (d - j) := by
  rw [union_pieces hP, measureReal_biUnion_finset
    (fun T _ T' _ h => disjoint_pieces P ε h)
    (fun T hT => measurable_piece (Finset.mem_powerset.1 hT) ε)
    (fun T hT => (piece_lt_top hP (Finset.mem_powerset.1 hT) ε).ne)]
  have dle : ∀ T ∈ P.powerset, dim T ∈ Finset.range (d + 1) := fun T _ => by
    have := (dirs T).finrank_le
    rw [finrank_euclideanSpace_fin] at this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
  rw [← Finset.sum_fiberwise_of_maps_to dle]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  rw [piece_scale (Finset.mem_powerset.1 h1) hε, h2]

end Arche.Lessons.DiscreteGeometry.SteinerPolytope
