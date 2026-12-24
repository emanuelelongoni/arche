import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Arche.Lessons.ManifoldForms.Space
import Arche.Lessons.Manifolds.Partition

/-! Oriented manifolds, with or without boundary, and the integral of a form of the highest degree
with compact support: Step 1 of `geo.manifolds.stokes.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Integral
open Wedge Charts Space

/-- `ℝ^m`. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (E m) H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The standard basis. -/
def e (i : Fin m) : E m := EuclideanSpace.single i 1

/-- A chart of the maximal atlas; for `m = 1` it may be multiplied by `-1`, so that charts onto open
subsets of `{x ≤ 0}` are allowed. -/
structure SChart (I : ModelWithCorners ℝ (E m) H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  φ : OpenPartialHomeomorph M H
  mem : φ ∈ maximalAtlas I ∞ M
  ε : ℝ
  sign : ε = 1 ∨ ε = -1 ∧ m = 1

namespace SChart
variable (κ : SChart I M)

lemma sq : κ.ε * κ.ε = 1 := by rcases κ.sign with h | ⟨h, -⟩ <;> rw [h] <;> norm_num

/-- The map to `ℝ^m`. -/
def f (p : M) : E m := κ.ε • κ.φ.extend I p
/-- The inverse map. -/
def inv (x : E m) : M := (κ.φ.extend I).symm (κ.ε • x : E m)
/-- The image. -/
def img : Set (E m) := (fun x : E m => κ.ε • x) ⁻¹' (κ.φ.extend I).target
/-- The derivative of the chart. -/
def Df (p : M) : E m →L[ℝ] E m := κ.ε • dc I κ.φ p
/-- The derivative of the inverse, at the image of `p`. -/
def Di (p : M) : E m →L[ℝ] E m := κ.ε • ic I κ.φ (κ.φ.extend I p)

lemma scale (x : E m) : κ.ε • κ.ε • x = x := by rw [smul_smul, κ.sq, one_smul]

lemma inv_f {p : M} (hp : p ∈ κ.φ.source) : κ.inv (κ.f p) = p := by
  unfold inv f; rw [κ.scale]; exact leftInv hp
lemma f_inv {x : E m} (hx : x ∈ κ.img) : κ.f (κ.inv x) = x := by
  unfold inv f; rw [rightInv hx, κ.scale]
lemma inv_mem {x : E m} (hx : x ∈ κ.img) : κ.inv x ∈ κ.φ.source := symm_mem hx
lemma f_mem {p : M} (hp : p ∈ κ.φ.source) : κ.f p ∈ κ.img := by
  change κ.ε • κ.ε • κ.φ.extend I p ∈ (κ.φ.extend I).target; rw [κ.scale]; exact image_mem hp

lemma Di_Df {p : M} (hp : p ∈ κ.φ.source) : (κ.Di p).comp (κ.Df p) = .id ℝ (E m) := by
  unfold Di Df
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, κ.sq, one_smul,
    ic_dc κ.mem hp]
lemma Df_Di {p : M} (hp : p ∈ κ.φ.source) : (κ.Df p).comp (κ.Di p) = .id ℝ (E m) := by
  unfold Di Df
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, κ.sq, one_smul,
    dc_ic κ.mem hp]

lemma f_deriv {p : M} (hp : p ∈ κ.φ.source) : HasMFDerivAt I 𝓘(ℝ, E m) κ.f p (κ.Df p) :=
  (κ.φ.mdifferentiableAt_extend (one_atlas κ.mem) hp).hasMFDerivAt.const_smul κ.ε

/-- The set of the points of the image whose preimage lies in `U` is measurable. -/
lemma measurable {U : Set M} (hU : IsOpen U) : MeasurableSet {x | x ∈ κ.img ∧ κ.inv x ∈ U} := by
  have h : {x | x ∈ κ.img ∧ κ.inv x ∈ U} = (fun x : E m => κ.ε • x) ⁻¹'
      (I.symm ⁻¹' (κ.φ.target ∩ κ.φ.symm ⁻¹' U) ∩ range I) := by
    ext x
    simp only [img, inv, mem_ofPred_eq, mem_preimage, κ.φ.extend_target, mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [h]
  exact (((κ.φ.isOpen_inter_preimage_symm hU).preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet).preimage (measurable_const_smul κ.ε)

/-- The coefficient of `(κ⁻¹)^* w` with respect to `dx_1 ∧ ⋯ ∧ dx_m`. -/
def coeff (w : M → Λ (E m) m) (x : E m) : ℝ := w (κ.inv x) fun i => κ.Di (κ.inv x) (e i)

/-- The integral of a form whose support lies in the domain of the chart. -/
def int (w : M → Λ (E m) m) : ℝ := ∫ x in κ.img, κ.coeff w x

lemma inv_deriv {x : E m} (hx : x ∈ κ.img) :
    HasMFDerivWithinAt 𝓘(ℝ, E m) I κ.inv κ.img x (κ.Di (κ.inv x)) := by
  have h1 := (mdifferentiableWithinAt_extend_symm (one_atlas κ.mem) hx).hasMFDerivWithinAt
  have h2' : HasFDerivAt (fun x : E m => κ.ε • x) (κ.ε • ContinuousLinearMap.id ℝ (E m)) x :=
    (hasFDerivAt_id x).const_smul κ.ε
  have h2 := h2'.hasMFDerivAt.hasMFDerivWithinAt (s := κ.img)
  have h3 := h1.comp x h2 fun y hy => (κ.φ.extend_target_subset_range hy : κ.ε • y ∈ range I)
  have h4 : κ.Di (κ.inv x) = (ic I κ.φ (κ.ε • x)).comp (κ.ε • ContinuousLinearMap.id ℝ (E m)) := by
    unfold Di inv
    rw [rightInv hx, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  rw [h4]
  exact h3
end SChart

/-- An injective smooth map to `ℝ^m` with invertible derivatives on an open set. The inverse need
not be known to be smooth. -/
structure WChart (I : ModelWithCorners ℝ (E m) H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  U : Set M
  isOpen : IsOpen U
  f : M → E m
  Df : M → E m →L[ℝ] E m
  Di : M → E m →L[ℝ] E m
  inj : InjOn f U
  deriv : ∀ p ∈ U, HasMFDerivAt I 𝓘(ℝ, E m) f p (Df p)
  Df_Di : ∀ p ∈ U, (Df p).comp (Di p) = .id ℝ (E m)
  Di_Df : ∀ p ∈ U, (Di p).comp (Df p) = .id ℝ (E m)
  measurable : MeasurableSet (f '' U)

namespace WChart
variable [Nonempty M] (θ : WChart I M)

def inv : E m → M := invFunOn θ.f θ.U
lemma inv_f {p : M} (hp : p ∈ θ.U) : θ.inv (θ.f p) = p := θ.inj.leftInvOn_invFunOn hp
def coeff (w : M → Λ (E m) m) (x : E m) : ℝ := w (θ.inv x) fun i => θ.Di (θ.inv x) (e i)
def int (w : M → Λ (E m) m) : ℝ := ∫ x in θ.f '' θ.U, θ.coeff w x
end WChart

lemma SChart.weak_image (κ : SChart I M) : κ.f '' κ.φ.source = κ.img := by
  ext x
  exact ⟨by rintro ⟨p, hp, rfl⟩; exact κ.f_mem hp, fun hx => ⟨_, κ.inv_mem hx, κ.f_inv hx⟩⟩

/-- A chart as a weak chart. -/
def SChart.weak (κ : SChart I M) : WChart I M where
  U := κ.φ.source
  isOpen := κ.φ.open_source
  f := κ.f
  Df := κ.Df
  Di := κ.Di
  inj := fun p hp q hq h => by rw [← κ.inv_f hp, h, κ.inv_f hq]
  deriv := fun _ => κ.f_deriv
  Df_Di := fun _ => κ.Df_Di
  Di_Df := fun _ => κ.Di_Df
  measurable := by rw [κ.weak_image]; simpa using κ.measurable (U := univ) isOpen_univ

lemma SChart.weak_int [Nonempty M] (κ : SChart I M) (w : M → Λ (E m) m) : κ.weak.int w = κ.int w := by
  have h : κ.weak.f '' κ.weak.U = κ.img := κ.weak_image
  unfold WChart.int SChart.int
  rw [h]
  refine setIntegral_congr_fun ?_ fun x hx => ?_
  · have := κ.measurable (U := univ) isOpen_univ
    simpa using this
  · have h2 : κ.weak.inv x = κ.inv x := by
      have := κ.weak.inv_f (κ.inv_mem hx)
      rwa [show κ.weak.f (κ.inv x) = x from κ.f_inv hx] at this
    unfold WChart.coeff SChart.coeff
    rw [h2]; rfl

lemma det_rule (a : Λ (E m) m) (T : E m →L[ℝ] E m) :
    a (fun i => T (e i)) = T.det * a e := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hb : ⇑b = e := by ext i; simp [b, e]
  have h1 := congrArg (fun a => a (fun i => T (e i))) (a.toAlternatingMap.eq_smul_basis_det b)
  have h2 : b.det (fun i => T (e i)) = T.det := by
    have := b.det_comp (T : E m →ₗ[ℝ] E m) b
    rw [b.det_self, mul_one] at this
    rw [← hb]; exact this
  refine h1.trans ?_
  change a.toAlternatingMap b • b.det (fun i => T (e i)) = _
  rw [h2, hb, smul_eq_mul, mul_comm]; rfl

section change
variable [Nonempty M] (κ : SChart I M) (θ : WChart I M) {σ : ℝ}

/-- Points of the overlap in the chart `κ`. -/
def ov : Set (E m) := {x | x ∈ κ.img ∧ κ.inv x ∈ θ.U}

lemma ov_deriv {x : E m} (hx : x ∈ ov κ θ) : HasFDerivWithinAt (θ.f ∘ κ.inv)
    ((θ.Df (κ.inv x)).comp (κ.Di (κ.inv x))) (ov κ θ) x := by
  have hs : ov κ θ ⊆ κ.img := fun y hy => hy.1
  have h := ((θ.deriv _ hx.2).comp_hasMFDerivWithinAt x (κ.inv_deriv hx.1)).mono hs
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h

lemma ov_inj : InjOn (θ.f ∘ κ.inv) (ov κ θ) := fun x hx y hy h => by
  rw [← κ.f_inv hx.1, ← κ.f_inv hy.1, θ.inj hx.2 hy.2 h]

lemma ov_coeff (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ p ∈ κ.φ.source, p ∈ θ.U → 0 < σ * ((θ.Df p).comp (κ.Di p)).det) (w : M → Λ (E m) m)
    {x : E m} (hx : x ∈ ov κ θ) :
    |((θ.Df (κ.inv x)).comp (κ.Di (κ.inv x))).det| • θ.coeff w ((θ.f ∘ κ.inv) x) = σ * κ.coeff w x := by
  have h1 := h _ (κ.inv_mem hx.1) hx.2
  have h2 : |((θ.Df (κ.inv x)).comp (κ.Di (κ.inv x))).det| =
      σ * ((θ.Df (κ.inv x)).comp (κ.Di (κ.inv x))).det := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at h1 ⊢; exact abs_of_pos h1
    · rw [abs_of_neg (by linarith)]; ring
  have h3 := det_rule ((w (κ.inv x)).compContinuousLinearMap (θ.Di (κ.inv x)))
    ((θ.Df (κ.inv x)).comp (κ.Di (κ.inv x)))
  have h4 : ((w (κ.inv x)).compContinuousLinearMap (θ.Di (κ.inv x)))
      (fun i => ((θ.Df (κ.inv x)).comp (κ.Di (κ.inv x))) (e i)) = κ.coeff w x := by
    refine congrArg (w (κ.inv x)) (funext fun i => ?_)
    exact DFunLike.congr_fun (θ.Di_Df _ hx.2) _
  have h5 : θ.coeff w ((θ.f ∘ κ.inv) x) = ((w (κ.inv x)).compContinuousLinearMap (θ.Di (κ.inv x))) e := by
    unfold WChart.coeff
    rw [comp_apply, θ.inv_f hx.2]; rfl
  rw [h2, h5, smul_eq_mul, mul_assoc, ← h3, h4]

lemma ov_image : (θ.f ∘ κ.inv) '' ov κ θ ⊆ θ.f '' θ.U := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hx.2, rfl⟩

lemma coeff_zero {w : M → Λ (E m) m} {p : M} (h : w p = 0) {x : E m} (hx : κ.inv x = p) :
    κ.coeff w x = 0 := by unfold SChart.coeff; rw [hx, h]; rfl

lemma out_weak {w : M → Λ (E m) m} (hw : ∀ p, w p ≠ 0 → p ∈ κ.φ.source) {y : E m}
    (hy : y ∈ θ.f '' θ.U \ (θ.f ∘ κ.inv) '' ov κ θ) : θ.coeff w y = 0 := by
  obtain ⟨⟨p, hp, rfl⟩, h⟩ := hy
  have : w p = 0 := by
    by_contra h0
    have hs := hw p h0
    exact h ⟨κ.f p, ⟨κ.f_mem hs, by rw [κ.inv_f hs]; exact hp⟩, by rw [comp_apply, κ.inv_f hs]⟩
  unfold WChart.coeff; rw [θ.inv_f hp, this]; rfl

lemma out_chart {w : M → Λ (E m) m} (hw : ∀ p, w p ≠ 0 → p ∈ θ.U) {x : E m}
    (hx : x ∈ κ.img \ ov κ θ) : κ.coeff w x = 0 := by
  refine coeff_zero κ (p := κ.inv x) ?_ rfl
  by_contra h; exact hx.2 ⟨hx.1, hw _ h⟩

/-- Step 1: the change of variables. The sign `σ` compares the orientations. -/
theorem change (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ p ∈ κ.φ.source, p ∈ θ.U → 0 < σ * ((θ.Df p).comp (κ.Di p)).det) {w : M → Λ (E m) m}
    (h1 : ∀ p, w p ≠ 0 → p ∈ κ.φ.source) (h2 : ∀ p, w p ≠ 0 → p ∈ θ.U) :
    θ.int w = σ * κ.int w ∧
      (IntegrableOn (κ.coeff w) κ.img → IntegrableOn (θ.coeff w) (θ.f '' θ.U)) := by
  have ms : MeasurableSet (ov κ θ) := κ.measurable θ.isOpen
  have mi : MeasurableSet ((θ.f ∘ κ.inv) '' ov κ θ) :=
    measurable_image_of_fderivWithin ms (fun x hx => ov_deriv κ θ hx) (ov_inj κ θ)
  have mk : MeasurableSet κ.img := by simpa using κ.measurable (U := univ) isOpen_univ
  have sub : ov κ θ ⊆ κ.img := fun x hx => hx.1
  constructor
  · unfold WChart.int SChart.int
    have a1 : ∫ x in θ.f '' θ.U, θ.coeff w x = ∫ x in (θ.f ∘ κ.inv) '' ov κ θ, θ.coeff w x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero θ.measurable (ov_image κ θ)
        fun y hy => out_weak κ θ h1 hy
    have a2 : ∫ x in κ.img, κ.coeff w x = ∫ x in ov κ θ, κ.coeff w x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mk sub fun y hy => out_chart κ θ h2 hy
    rw [a1, a2, integral_image_eq_integral_abs_det_fderiv_smul volume ms
      (fun x hx => ov_deriv κ θ hx) (ov_inj κ θ),
      setIntegral_congr_fun ms fun x hx => ov_coeff κ θ hσ h w hx, integral_const_mul]
  · intro hi
    have h3 : IntegrableOn (θ.coeff w) ((θ.f ∘ κ.inv) '' ov κ θ) := by
      rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms
        (fun x hx => ov_deriv κ θ hx) (ov_inj κ θ)]
      refine IntegrableOn.congr_fun ((hi.mono_set sub).const_mul σ) ?_ ms
      exact fun x hx => (ov_coeff κ θ hσ h w hx).symm
    exact h3.of_forall_sdiff_eq_zero θ.measurable fun y hy => out_weak κ θ h1 hy
end change

end Arche.Lessons.ManifoldForms.Integral
