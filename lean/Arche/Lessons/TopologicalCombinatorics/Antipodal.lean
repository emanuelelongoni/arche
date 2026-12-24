import Arche.Lessons.TopologicalCombinatorics.Shared
import Mathlib.Topology.MetricSpace.Thickening

/-! comb.topological.antipodal.proof: coverings of a sphere by `d + 1` and by `d + 2` sets. -/

noncomputable section
open Set Metric
namespace Arche.Lessons.TopologicalCombinatorics.Antipodal
open Shared

/-- Step 1. A closed set without opposite points lies in an open set without opposite points. -/
lemma enlarge {d : ℕ} {A : Set (S d)} (hA : IsClosed A) (no : ∀ x, ¬(x ∈ A ∧ -x ∈ A)) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ ∀ x, ¬(x ∈ U ∧ -x ∈ U) := by
  have cn : IsClosed (Neg.neg ⁻¹' A) := hA.preimage continuous_neg
  have dis : Disjoint A (Neg.neg ⁻¹' A) := disjoint_left.mpr fun x h h' => no x ⟨h,h'⟩
  obtain ⟨δ,hδ,far⟩ := dis.exists_thickenings hA.isCompact cn
  refine ⟨thickening δ A, isOpen_thickening, self_subset_thickening hδ A, fun x ⟨h,h'⟩ => ?_⟩
  refine disjoint_left.mp far h ?_
  obtain ⟨z,hz,dz⟩ := mem_thickening_iff.mp h'
  refine mem_thickening_iff.mpr ⟨-z, by simpa using hz, ?_⟩
  have : dist x (-z) = dist (-x) z := by
    rw [Subtype.dist_eq, Subtype.dist_eq, coe_neg_sphere, coe_neg_sphere, ← dist_neg_neg, neg_neg]
  rwa [this]

/-- Step 2. Open sets that cover the sphere, none of them the whole sphere, contain closed sets
that still cover it. -/
lemma shrink {d m : ℕ} {A : Fin (m+1) → Set (S d)} (oA : ∀ i, IsOpen (A i))
    (cov : ⋃ i, A i = univ) (whole : ∀ i, A i ≠ univ) :
    ∃ B : Fin (m+1) → Set (S d), (∀ i, IsClosed (B i)) ∧ (∀ i, B i ⊆ A i) ∧ ⋃ i, B i = univ := by
  have ne (i) : (A i)ᶜ.Nonempty := nonempty_compl.mpr (whole i)
  have pos {i x} : 0 < infDist x (A i)ᶜ ↔ x ∈ A i := by
    rw [← (oA i).isClosed_compl.notMem_iff_infDist_pos (ne i), notMem_compl_iff]
  let b : S d → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty fun i => infDist x (A i)ᶜ
  have cb : Continuous b :=
    Continuous.finset_sup'_apply _ fun i _ => continuous_infDist_pt _
  have pb (x : S d) : 0 < b x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov.symm ▸ mem_univ x)
    exact (pos.mpr hi).trans_le (Finset.le_sup' (fun i => infDist x (A i)ᶜ) (Finset.mem_univ i))
  obtain ⟨ε,hε,low⟩ : ∃ ε > 0, ∀ x, ε ≤ b x := by
    obtain ⟨ε,hε,low⟩ := isCompact_univ.exists_forall_le' cb.continuousOn fun x _ => pb x
    exact ⟨ε,hε,fun x => low x (mem_univ x)⟩
  refine ⟨fun i => {x | ε ≤ infDist x (A i)ᶜ},
    fun i => isClosed_le continuous_const (continuous_infDist_pt _),
    fun i x hx => pos.mp (hε.trans_le hx), eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => infDist x (A i)ᶜ
  exact mem_iUnion.mpr ⟨i, (low x).trans hi.le⟩

/-- Step 3. Two opposite points lie in one of `d + 1` closed sets that cover the sphere. -/
lemma closedCase {d : ℕ} {A : Fin (d+1) → Set (S d)} (cA : ∀ i, IsClosed (A i))
    (cov : ⋃ i, A i = univ) : ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  classical
  obtain ⟨p⟩ : Nonempty (S d) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cov.symm ▸ mem_univ p)
  -- omit empty sets and repeat another one
  let σ : Fin (d+1) → Fin (d+1) := fun i => if (A i).Nonempty then i else j
  have nσ (i) : (A (σ i)).Nonempty := by
    by_cases h : (A i).Nonempty
    · simp [σ,h]
    · rw [show σ i = j by simp [σ,h]]
      exact ⟨p,hj⟩
  have sub (i) : A i ⊆ A (σ i) := by
    by_cases h : (A i).Nonempty
    · simp [σ,h]
    · simp [not_nonempty_iff_eq_empty.mp h]
  have zero {i x} (h : infDist x (A (σ i)) = 0) : x ∈ A (σ i) :=
    ((cA _).mem_iff_infDist_zero (nσ i)).mpr h
  obtain ⟨x,hx⟩ := borsukUlamSphere (fun x (i : Fin d) => infDist x (A (σ i.castSucc)))
    (continuous_pi fun i => continuous_infDist_pt _)
  by_cases h : ∃ i : Fin d, infDist x (A (σ i.castSucc)) = 0
  · obtain ⟨i,hi⟩ := h
    exact ⟨_, x, zero hi, zero ((congrFun hx i).symm.trans hi)⟩
  push Not at h
  have last (y : S d) (hy : ∀ i : Fin d, infDist y (A (σ i.castSucc)) ≠ 0) :
      y ∈ A (Fin.last d) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov.symm ▸ mem_univ y)
    induction i using Fin.lastCases with
    | last => exact hi
    | cast i => exact absurd (infDist_zero_of_mem (sub _ hi)) (hy i)
  exact ⟨Fin.last d, x, last x h, last (-x) fun i e => h i ((congrFun hx i).trans e)⟩

/-- The first part of the statement, steps 1 to 3. -/
theorem covering {d : ℕ} (A : Fin (d+1) → Set (S d)) (oc : ∀ i, IsOpen (A i) ∨ IsClosed (A i))
    (cov : ⋃ i, A i = univ) : ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  by_contra! no
  have step1 (i) : ∃ U, IsOpen U ∧ A i ⊆ U ∧ ∀ x, ¬(x ∈ U ∧ -x ∈ U) := by
    rcases oc i with h|h
    · exact ⟨A i, h, subset_rfl, fun x hx => no i x hx.1 hx.2⟩
    · exact enlarge h fun x hx => no i x hx.1 hx.2
  choose U oU AU nU using step1
  have covU : ⋃ i, U i = univ := univ_subset_iff.mp (cov ▸ iUnion_mono AU)
  by_cases whole : ∃ i, U i = univ
  · obtain ⟨i,hi⟩ := whole
    obtain ⟨p⟩ : Nonempty (S d) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    exact nU i p (by simp [hi])
  push Not at whole
  obtain ⟨B,cB,BU,covB⟩ := shrink oU covU whole
  obtain ⟨i,x,hx,hx'⟩ := closedCase cB covB
  exact nU i x ⟨BU i hx, BU i hx'⟩

/-- The corners of a simplex around `0`: the unit vectors and minus their sum. -/
def corner (d : ℕ) : Fin (d+2) → EuclideanSpace ℝ (Fin (d+1)) :=
  Fin.lastCases (WithLp.toLp 2 fun _ => -1) fun i => EuclideanSpace.single i 1

/-- The side opposite to the corner `j`. -/
def side (d : ℕ) (j : Fin (d+2)) := convexHull ℝ (corner d '' {i | i ≠ j})

/-- A linear function that is `1` on a side; its kernel is the hyperplane through `0` parallel
to the side. -/
lemma parallel (d : ℕ) (j : Fin (d+2)) :
    ∃ l : EuclideanSpace ℝ (Fin (d+1)) →ₗ[ℝ] ℝ, ∀ y ∈ side d j, l y = 1 := by
  suffices h : ∃ l : EuclideanSpace ℝ (Fin (d+1)) →ₗ[ℝ] ℝ, ∀ i ≠ j, l (corner d i) = 1 by
    obtain ⟨l,hl⟩ := h
    refine ⟨l, fun y hy => ?_⟩
    have c : Convex ℝ (l ⁻¹' {1}) := (convex_singleton (1:ℝ)).linear_preimage l
    refine convexHull_min ?_ c hy
    rintro _ ⟨i,hi,rfl⟩
    exact hl i hi
  let p (i : Fin (d+1)) : EuclideanSpace ℝ (Fin (d+1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] ℝ)
  induction j using Fin.lastCases with
  | last =>
    refine ⟨∑ i, p i, fun i hi => ?_⟩
    induction i using Fin.lastCases with
    | last => exact absurd rfl hi
    | cast i => simp [corner, p]
  | cast k =>
    refine ⟨∑ i, p i - ((d:ℝ)+2) • p k, fun i hi => ?_⟩
    induction i using Fin.lastCases with
    | last => simp [corner, p]; ring
    | cast i =>
      have : k ≠ i := fun e => hi (by rw [e])
      simp [corner, p, this]

/-- Each vector different from `0` has a positive multiple in one of the sides. -/
lemma meets (d : ℕ) {x : EuclideanSpace ℝ (Fin (d+1))} (hx : x ≠ 0) :
    ∃ j, ∃ t : ℝ, 0 < t ∧ t • x ∈ side d j := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun i => x i) Finset.univ_nonempty
  let m := min 0 (x k)
  let w : Fin (d+2) → ℝ := Fin.lastCases (-m) fun i => x i - m
  have w0 (i) : 0 ≤ w i := by
    induction i using Fin.lastCases with
    | last => simp [w, m]
    | cast i => simpa [w, m] using Or.inr (hk i (Finset.mem_univ i))
  have sum : ∑ i, w i • corner d i = x := by
    rw [Fin.sum_univ_castSucc]
    ext a
    simp [w, corner, Finset.sum_apply, Pi.single_apply]
  obtain ⟨j,hj⟩ : ∃ j, w j = 0 := by
    rcases le_total 0 (x k) with h|h
    · exact ⟨Fin.last _, by simp [w, m, h]⟩
    · exact ⟨k.castSucc, by simp [w, m, h]⟩
  have pos : 0 < ∑ i, w i := by
    refine (Finset.sum_nonneg fun i _ => w0 i).lt_of_ne fun e => hx ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => w0 i).mp e.symm
    rw [← sum]
    exact Finset.sum_eq_zero fun i hi => by rw [z i hi, zero_smul]
  refine ⟨j, (∑ i, w i)⁻¹, inv_pos.mpr pos, ?_⟩
  have eq : (∑ i, w i)⁻¹ • x =
      ∑ i ∈ Finset.univ.erase j, ((∑ i, w i)⁻¹ * w i) • corner d i := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, Finset.sum_erase _ (by rw [hj, zero_smul]), sum]
  rw [eq]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_pos.mpr pos).le (w0 i)) ?_
    fun i hi => subset_convexHull ℝ _ ⟨i, Finset.ne_of_mem_erase hi, rfl⟩
  rw [← Finset.mul_sum, Finset.sum_erase _ hj, inv_mul_cancel₀ pos.ne']

/-- Step 4. The sides of a simplex, projected from `0` to the sphere, are `d + 2` closed sets
that cover it, and none contains two opposite points. -/
theorem moreSets (d : ℕ) : ∃ A : Fin (d+2) → Set (S d), (∀ i, IsClosed (A i)) ∧
    ⋃ i, A i = univ ∧ ∀ i x, ¬(x ∈ A i ∧ -x ∈ A i) := by
  let pr : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)) := fun y => ‖y‖⁻¹ • y
  have nz {j y} (hy : y ∈ side d j) : y ≠ 0 := by
    obtain ⟨l,hl⟩ := parallel d j
    rintro rfl
    simpa using hl 0 hy
  refine ⟨fun j => Subtype.val ⁻¹' (pr '' side d j), fun j => ?_, ?_, ?_⟩
  · have c : IsCompact (side d j) := (toFinite _).isCompact_convexHull ℝ
    refine (c.image_of_continuousOn ?_).isClosed.preimage continuous_subtypeVal
    exact (continuousOn_id.norm.inv₀ fun y hy => norm_ne_zero_iff.mpr (nz hy)).smul continuousOn_id
  · refine eq_univ_of_forall fun x => ?_
    have nx : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
    obtain ⟨j,t,ht,hj⟩ := meets d (x := x.val) (norm_ne_zero_iff.mp (by simp [nx]))
    refine mem_iUnion.mpr ⟨j, _, hj, ?_⟩
    simp only [pr, norm_smul, nx, mul_one, Real.norm_of_nonneg ht.le, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  · rintro j x ⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
    obtain ⟨l,hl⟩ := parallel d j
    have a : 0 < l x.val := by
      rw [← ey]; simp only [pr, map_smul, hl y hy, smul_eq_mul, mul_one]
      exact inv_pos.mpr (norm_pos_iff.mpr (nz hy))
    have b : 0 < l (-x.val) := by
      rw [← coe_neg_sphere, ← ez]; simp only [pr, map_smul, hl z hz, smul_eq_mul, mul_one]
      exact inv_pos.mpr (norm_pos_iff.mpr (nz hz))
    rw [map_neg] at b
    linarith

/-- comb.topological.antipodal.proof: among `d + 1` sets that cover the sphere of dimension `d`,
each open or closed, one contains two opposite points; for `d + 2` sets this is false. -/
theorem antipodal {d : ℕ} (_hd : 1 ≤ d) :
    (∀ A : Fin (d+1) → Set (S d), (∀ i, IsOpen (A i) ∨ IsClosed (A i)) → ⋃ i, A i = univ →
      ∃ i x, x ∈ A i ∧ -x ∈ A i) ∧
    ¬∀ A : Fin (d+2) → Set (S d), (∀ i, IsOpen (A i) ∨ IsClosed (A i)) → ⋃ i, A i = univ →
      ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  refine ⟨covering, fun h => ?_⟩
  obtain ⟨A,cA,cov,no⟩ := moreSets d
  obtain ⟨i,x,hx⟩ := h A (fun i => Or.inr (cA i)) cov
  exact no i x hx

end Arche.Lessons.TopologicalCombinatorics.Antipodal
