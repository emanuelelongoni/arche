import Arche.Lessons.Astra.GeoEight1.Shared

open Matrix WithLp MeasureTheory
namespace Arche.Lessons.Astra.GeoEight1.Decay
open Shared
variable {n : ℕ} {A : Mat n} {f : E n → ℝ} {C : ℝ}

@[simp] lemma pt_zero (B : Mat n) : pt B 0 = 0 := by
  ext i
  simp [pt, mulVec,dotProduct]

lemma injective (hA : A.det ≠ 0) : Function.Injective (pt A) := by
  intro m k h
  have he := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr hA)) (WithLp.toLp_injective 2 h)
  funext i
  exact_mod_cast congrFun he i

private lemma general (L : Submodule ℤ (E n)) [DiscreteTopology L] (hr : Module.finrank ℤ L < n+1)
    (g : Z n → L) (hg : Function.Injective g) :
    Summable fun m : Z n => ‖(g m : E n)‖⁻¹ ^ (n+1) := by
  have t := (ZLattice.summable_norm_pow_inv L (n+1) hr).comp_injective hg
  refine t.congr fun i => ?_
  rfl

private lemma subseries (b : Module.Basis (Fin n) ℝ (E n)) (hA : A.det ≠ 0)
    (mem : ∀ m, pt A m ∈ Submodule.span ℤ (Set.range b)) :
    Summable fun m : Z n => ‖pt A m‖⁻¹ ^ (n+1) := by
  let L := Submodule.span ℤ (Set.range b)
  let g : Z n → L := fun m => ⟨pt A m,mem m⟩
  have hg : Function.Injective g := fun _ _ he => injective hA (congrArg Subtype.val he)
  have hr : Module.finrank ℤ L < n+1 := by
    rw [Module.finrank_eq_card_basis (b.restrictScalars ℤ), Fintype.card_fin]
    omega
  exact general L hr g hg

lemma series (hA : A.det ≠ 0) :
    Summable fun m : Z n => ‖pt A m‖⁻¹ ^ (n+1) := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let v : Fin n → E n := fun i => toLp 2 (fun j => A j i)
  have he : e.det v = A.det := by
    rw [Module.Basis.det_apply]
    apply congrArg Matrix.det
    ext i j
    simp [Module.Basis.toMatrix_apply, e, v]
  have h := (e.is_basis_iff_det (v := v)).mpr (by rw [he,isUnit_iff_ne_zero]; exact hA)
  let b := Module.Basis.mk h.1 h.2.ge
  apply subseries b hA
  intro m
  rw [show ⇑b = v by simp [b, Module.Basis.coe_mk]]
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨m,?_⟩
  ext i
  simp [pt, v, ← Int.cast_smul_eq_zsmul ℝ, mulVec, dotProduct, mul_comm]

lemma integral (hf : Continuous f) (h : Decay f C) : Integrable f := by
  have hi : Integrable (fun x : E n => (1 + ‖x‖) ^ (-((n+1 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by simp [E])
  apply (hi.const_mul C).mono' hf.aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), Real.rpow_natCast,
    div_eq_mul_inv] using h x

lemma major (hA : A.det ≠ 0) (h : Decay f C) : Major A f := by
  intro R hR
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  let b (m : Z n) := C*(1+R)^(n+1)*‖pt A m‖⁻¹^(n+1)
  have hb : Summable b := (series hA).mul_left _
  refine ⟨fun m => b m + if m = 0 then C else 0, hb.add (hasSum_ite_eq (0 : Z n) C).summable, ?_⟩
  intro v hv m
  apply (h _).trans
  by_cases hm : m = 0
  · subst m
    simp [b]
    exact div_le_self hc (one_le_pow₀ (by simp))
  simp only [hm, ↓reduceIte, add_zero, b, inv_pow, ← div_eq_mul_inv]
  have hp : 0 < ‖pt A m‖ := norm_pos_iff.mpr fun he =>
    hm (injective hA (he.trans (pt_zero A).symm))
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ hp.le
  nlinarith [show ‖pt A m‖ ≤ ‖pt A m + v‖ + ‖v‖ by simpa using norm_sub_le (pt A m + v) v,
    mul_nonneg hR (norm_nonneg (pt A m + v))]

lemma summable (hA : A.det ≠ 0) (h : Decay f C) (v : E n) :
    Summable fun m => f (pt A m + v) := by
  obtain ⟨_,hb,hv⟩ := major hA h ‖v‖ (norm_nonneg _)
  exact .of_norm_bounded hb (hv v le_rfl)

end Arche.Lessons.Astra.GeoEight1.Decay
