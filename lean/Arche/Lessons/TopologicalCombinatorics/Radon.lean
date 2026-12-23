import Arche.Lessons.TopologicalCombinatorics.Shared
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! comb.topological.radon.proof: a point of a sphere is a pair of points in disjoint faces. -/

noncomputable section
open Set Metric Module
namespace Arche.Lessons.TopologicalCombinatorics.Radon
open Shared

variable {d : ℕ}

/-- The sum of the coordinates. -/
def total (d : ℕ) : EuclideanSpace ℝ (Fin (d+2)) →ₗ[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (d+2)) →L[ℝ] ℝ)

lemma total_apply (x : EuclideanSpace ℝ (Fin (d+2))) : total d x = ∑ i, x i := by simp [total]

/-- The space `∑ y_i = 0`. -/
abbrev H (d : ℕ) := LinearMap.ker (total d)

/-- It has the dimension `d + 1`. -/
lemma dimension : finrank ℝ (H d) = d+1 := by
  have h := (total d).finrank_range_add_finrank_ker
  have r : LinearMap.range (total d) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun a => ⟨EuclideanSpace.single 0 a, ?_⟩
    simp [total_apply]
  rw [r, finrank_top, finrank_self, finrank_euclideanSpace, Fintype.card_fin] at h
  exact Nat.add_left_cancel (n := 1) (by rw [h]; omega)

/-- The sum of the absolute values of the coordinates. -/
def size (y : Fin (d+2) → ℝ) : ℝ := ∑ i, |y i|

lemma size_smul (a : ℝ) (y : Fin (d+2) → ℝ) : size (a • y) = |a| * size y := by
  simp [size, abs_mul, Finset.mul_sum]

lemma size_pos {y : Fin (d+2) → ℝ} (h : y ≠ 0) : 0 < size y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩

@[fun_prop] lemma continuous_size : Continuous (size (d := d)) := by unfold size; fun_prop

/-- The set `Σ`. -/
def Sigma (d : ℕ) : Set (Fin (d+2) → ℝ) := {y | ∑ i, y i = 0 ∧ size y = 2}

/-- The multiple of a vector with the size `2`. -/
def scale (x : H d) : Fin (d+2) → ℝ := (2 / size x.val.ofLp) • x.val.ofLp

lemma ofLp_ne {x : H d} (h : x ∈ sphere (0 : H d) 1) : x.val.ofLp ≠ 0 := by
  intro e
  apply ne_zero_of_mem_unit_sphere ⟨x,h⟩
  exact Subtype.ext (PiLp.ext fun i => congrFun e i)

lemma scale_mem {x : H d} (h : x ∈ sphere (0 : H d) 1) : scale x ∈ Sigma d := by
  have p := size_pos (ofLp_ne h)
  constructor
  · have : ∑ i, x.val i = 0 := by rw [← total_apply]; exact x.2
    simp only [scale, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, this, mul_zero]
  · rw [scale, size_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ p.ne']

lemma scale_neg (x : H d) : scale (-x) = -scale x := by
  have : size (-x.val.ofLp) = size x.val.ofLp := by simp [size]
  simp [scale, this]

lemma scale_continuousOn : ContinuousOn (scale (d := d)) (sphere 0 1) := by
  have c : Continuous fun x : H d => x.val.ofLp := by fun_prop
  exact (continuousOn_const.div (continuous_size.comp c).continuousOn
    fun x hx => (size_pos (ofLp_ne hx)).ne').smul c.continuousOn

/-- A point of `Σ` as a vector of the space `∑ y_i = 0`. -/
def back (y : Sigma d) : H d :=
  ⟨WithLp.toLp 2 y.val, by rw [LinearMap.mem_ker, total_apply]; exact y.2.1⟩

lemma back_ne (y : Sigma d) : back y ≠ 0 := by
  intro e
  have : y.val = 0 := congrArg (fun x : H d => x.val.ofLp) e
  have s := y.2.2
  simp [this, size] at s

/-- Step 1, first part. `Σ` is homeomorphic to the unit sphere of a space of dimension `d + 1`:
divide by the length. -/
def homeo (d : ℕ) : sphere (0 : H d) 1 ≃ₜ Sigma d where
  toFun x := ⟨scale x.val, scale_mem x.2⟩
  invFun y := ⟨‖back y‖⁻¹ • back y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (back_ne y))]⟩
  left_inv x := by
    have p : 0 < 2 / size x.val.val.ofLp := div_pos two_pos (size_pos (ofLp_ne x.2))
    have e : back ⟨scale x.val, scale_mem x.2⟩ = (2 / size x.val.val.ofLp) • x.val := rfl
    apply Subtype.ext
    change ‖back _‖⁻¹ • back _ = x.val
    rw [e, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg p.le,
      inv_smul_smul₀ p.ne']
  right_inv y := by
    have p : 0 < ‖back y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (back_ne y))
    apply Subtype.ext
    change (2 / size (‖back y‖⁻¹ • y.val)) • (‖back y‖⁻¹ • y.val) = y.val
    rw [size_smul, y.2.2, abs_of_pos p, smul_smul, div_mul_eq_mul_div, mul_comm 2,
      div_self (by positivity), one_smul]
  continuous_toFun := by
    exact (continuousOn_iff_continuous_domRestrict.mp scale_continuousOn).subtype_mk _
  continuous_invFun := by
    have c : Continuous (back (d := d)) :=
      ((PiLp.continuous_toLp 2 _).comp continuous_subtypeVal).subtype_mk _
    exact ((c.norm.inv₀ fun y => norm_ne_zero_iff.mpr (back_ne y)).smul c).subtype_mk _

/-- The homeomorphism respects opposite points. -/
lemma homeo_neg (x : sphere (0 : H d) 1) : (homeo d (-x)).val = -(homeo d x).val :=
  scale_neg x.val

/-- The positive and the negative part. -/
def pos (y : Fin (d+2) → ℝ) : Fin (d+2) → ℝ := fun i => max (y i) 0
def neg (y : Fin (d+2) → ℝ) : Fin (d+2) → ℝ := fun i => max (-y i) 0

lemma sums {y : Fin (d+2) → ℝ} (h : y ∈ Sigma d) : ∑ i, pos y i = 1 ∧ ∑ i, neg y i = 1 := by
  have a : ∑ i, pos y i - ∑ i, neg y i = 0 := by
    rw [← Finset.sum_sub_distrib, ← h.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pos, neg]
    rcases le_total 0 (y i) with l|l
    · rw [max_eq_left l, max_eq_right (by linarith)]; ring
    · rw [max_eq_right l, max_eq_left (by linarith)]; ring
  have b : ∑ i, pos y i + ∑ i, neg y i = 2 := by
    rw [← Finset.sum_add_distrib, ← h.2, size]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pos, neg]
    rcases le_total 0 (y i) with l|l
    · rw [max_eq_left l, max_eq_right (by linarith), abs_of_nonneg l]; ring
    · rw [max_eq_right l, max_eq_left (by linarith), abs_of_nonpos l]; ring
  constructor <;> linarith

/-- Step 1, second part. The two parts of a point of `Σ` lie in disjoint faces. -/
lemma faces {y : Fin (d+2) → ℝ} (h : y ∈ Sigma d) :
    ∃ s t : Finset (Fin (d+2)), Disjoint s t ∧ pos y ∈ face s ∧ neg y ∈ face t := by
  classical
  refine ⟨Finset.univ.filter fun i => 0 < y i, Finset.univ.filter fun i => y i < 0, ?_,
    ⟨⟨fun i => le_max_right _ _, (sums h).1⟩, fun i hi => ?_⟩,
    ⟨⟨fun i => le_max_right _ _, (sums h).2⟩, fun i hi => ?_⟩⟩
  · refine Finset.disjoint_left.mpr fun i a b => ?_
    exact lt_asymm (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
  · have : y i ≤ 0 := by simpa using hi
    exact max_eq_right this
  · have : 0 ≤ y i := by simpa using hi
    exact max_eq_right (by linarith)

/-- Step 2. The two parts of some point of `Σ` have the same value. -/
lemma common {f : (Fin (d+2) → ℝ) → Fin d → ℝ} (cf : ContinuousOn f (simplex (d+2))) :
    ∃ y ∈ Sigma d, f (pos y) = f (neg y) := by
  let h (y : Fin (d+2) → ℝ) := f (pos y) - f (neg y)
  have cp : Continuous (pos (d := d)) := by unfold pos; fun_prop
  have cn : Continuous (neg (d := d)) := by unfold neg; fun_prop
  have ch : ContinuousOn h (Sigma d) :=
    (cf.comp cp.continuousOn fun y hy => (faces hy).choose_spec.choose_spec.2.1.1).sub
      (cf.comp cn.continuousOn fun y hy => (faces hy).choose_spec.choose_spec.2.2.1)
  have odd (y) : h (-y) = -h y := by
    have a : pos (-y) = neg y := rfl
    have b : neg (-y) = pos y := by ext i; simp [pos, neg]
    simp only [h, a, b, neg_sub]
  obtain ⟨x,hx,e⟩ := borsukUlam dimension (fun x => h (scale x))
    (ch.comp scale_continuousOn fun x hx => scale_mem hx)
  refine ⟨scale x, scale_mem hx, ?_⟩
  rw [scale_neg, odd] at e
  exact sub_eq_zero.mp (self_eq_neg.mp e)

/-- comb.topological.radon.proof: for a continuous map from a simplex with `d + 2` corners to
`ℝ^d` there are two disjoint faces whose images meet. -/
theorem radon (_hd : 1 ≤ d) (f : (Fin (d+2) → ℝ) → Fin d → ℝ)
    (cf : ContinuousOn f (simplex (d+2))) :
    ∃ s t : Finset (Fin (d+2)), Disjoint s t ∧ (f '' face s ∩ f '' face t).Nonempty := by
  obtain ⟨y,hy,e⟩ := common cf
  obtain ⟨s,t,dis,hs,ht⟩ := faces hy
  exact ⟨s, t, dis, f (pos y), ⟨_,hs,rfl⟩, ⟨_,ht,e.symm⟩⟩

end Arche.Lessons.TopologicalCombinatorics.Radon
