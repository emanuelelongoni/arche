import Mathlib
import Arche.Lessons.VectorFields.ZeroIndex
import Arche.Lessons.Morse.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LocalIndex
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology Real
open Arche.Lessons.VectorFields.ZeroIndex Arche.Lessons.VectorFields.Rotation
open Arche.Lessons.Morse.Shared

abbrev V := EuclideanSpace ℝ (Fin 2)
def e : V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
def transport (v : V → V) (z : ℂ) : ℂ := e (v (e.symm z))

def H (f : V → ℝ) (p : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def k (f : V → ℝ) (p : V) : ℕ := ((H f p).charpoly.roots.filter (· < 0)).card

variable {f : V → ℝ} {p : V}

lemma hess_eq (hf : ContDiffAt ℝ 2 f p) : hess f p = H f p := Matrix.ext (part_eq hf)

lemma gradient_eq (f : V → ℝ) : gradient f = grad f := by
  ext x i
  have t := inner_gradient_left (f := f) (x := x) (y := unit i)
  rw [EuclideanSpace.inner_single_right, one_mul] at t
  exact t

lemma grad_C1 (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (gradient f) p := by
  let L : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp p (hf.fderiv_right (by norm_num))

lemma sign_product (s : Multiset ℝ) (h : s.prod ≠ 0) :
    (SignType.sign s.prod : ℤ) = (-1 : ℤ) ^ (s.filter (· < 0)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons] at h ⊢
    obtain ⟨ha,ht⟩ := mul_ne_zero_iff.mp h
    rw [sign_mul,SignType.coe_mul,ih ht]
    rcases lt_or_gt_of_ne ha with neg|pos
    · simp [sign_neg neg,neg,pow_succ,mul_comm]
    · simp [sign_pos pos,pos.not_gt]

lemma sign_H (hf : ContDiffAt ℝ 2 f p) (det : (H f p).det ≠ 0) :
    (SignType.sign (H f p).det : ℤ) = (-1 : ℤ) ^ k f p := by
  have herm : (H f p).IsHermitian := by
    ext i j
    simp [H]
    exact (hf.isSymmSndFDerivAt (by simp)).eq _ _
  rw [Matrix.det_eq_prod_roots_charpoly_of_splits herm.splits_charpoly] at det ⊢
  exact sign_product _ det

lemma transport_cont {v : V → V} (h : ∀ᶠ x in 𝓝 p, ContinuousAt v x) :
    ∀ᶠ z in 𝓝 (e p), ContinuousAt (transport v) z := by
  have tend : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa [ContinuousAt] using e.symm.continuous.continuousAt (x := e p)
  filter_upwards [tend.eventually h] with z hz
  exact e.continuous.continuousAt.comp (hz.comp e.symm.continuous.continuousAt)

lemma grad_cont (hf : ContDiffAt ℝ 2 f p) : ∀ᶠ x in 𝓝 p, ContinuousAt (gradient f) x :=
  ((grad_C1 hf).eventually (by simp)).mono fun _ h => h.continuousAt

/-- At a nondegenerate zero, conjugating the differential by the
isometric coordinates leaves its determinant unchanged. -/
theorem nondegenerate (hf : ContDiffAt ℝ 2 f p) (crit : fderiv ℝ f p = 0)
    (det : (H f p).det ≠ 0) :
    IsIndex (transport (gradient f)) (e p) ((-1 : ℤ) ^ k f p) := by
  have d := (grad_C1 hf).differentiableAt one_ne_zero
  let A := fderiv ℝ (gradient f) p
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let R := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B := L.comp (A.comp R)
  have diff : HasFDerivAt (transport (gradient f)) B (e p) := by
    have d' : HasFDerivAt (gradient f) A (R (e p)) := by
      change HasFDerivAt _ A (e.symm (e p))
      rw [e.symm_apply_apply]
      exact d.hasFDerivAt
    exact L.hasFDerivAt.comp _ (d'.comp _ R.hasFDerivAt)
  have detB : B.det = (H f p).det := by
    have ha : A.det = (H f p).det := by
      unfold A
      rw [gradient_eq, ← hess_eq hf]
      exact gradDet (by rwa [gradient_eq] at d)
    exact (LinearMap.det_conj A.toLinearMap e.toLinearEquiv).trans ha
  have z : transport (gradient f) (e p) = 0 := by
    simp [transport,gradient,crit]
  rw [← sign_H hf det, ← detB]
  filter_upwards [circ_deriv diff (detB ▸ det : B.det ≠ 0)
    ((transport_cont (grad_cont hf)).filter_mono nhdsWithin_le_nhds)] with r hr
  simpa [z,sgn] using hr.2

lemma positive_segment {a b : V} (hab : 0 < ⟪a,b⟫) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-u) • a + u • b ≠ 0 := by
  intro eq
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have pos : 0 < ⟪a,a⟫ := real_inner_self_pos.mpr ha
  have h := congrArg (fun x : V => ⟪a,x⟫) eq
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
  have := convex_Ioi (0 : ℝ) pos hab (sub_nonneg.mpr hu.2) hu.1 (by ring)
  exact (ne_of_gt this) h

lemma punctured_back (p : V) : Tendsto e.symm (𝓝[≠] (e p)) (𝓝[≠] p) := by
  have t : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa [ContinuousAt] using e.symm.continuous.continuousAt (x := e p)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨t.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact fun eq => hx (e.symm.injective (eq.trans (e.symm_apply_apply _).symm))

/-- On every sufficiently small circle the entire straight segment
from one field to the other avoids zero. This uses only positivity of
the pairing, without a Hessian condition. -/
theorem circles {w v : V → V} (cw : ∀ᶠ x in 𝓝 p, ContinuousAt w x)
    (cv : ∀ᶠ x in 𝓝 p, ContinuousAt v x) (pos : ∀ᶠ x in 𝓝[≠] p, 0 < ⟪w x,v x⟫) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, circ (transport w) (e p) r = circ (transport v) (e p) r := by
  have c := ((transport_cont cw).and (transport_cont cv)).filter_mono
    (nhdsWithin_le_nhds (s := {e p}ᶜ))
  obtain ⟨R,hR,good⟩ := punctured (c.and ((punctured_back p).eventually pos))
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  let z (t : ℝ) := e p + r * Complex.exp (t * Complex.I)
  have hz (t : ℝ) := good (z t) (circle_ne hr.1 t) (by unfold z; rw [circle_dist hr.1]; exact hr.2)
  have con : Continuous z := by unfold z; fun_prop
  have c₁ : Continuous (fun t => transport w (z t)) :=
    continuous_iff_continuousAt.mpr fun t => (hz t).1.1.comp con.continuousAt
  have c₂ : Continuous (fun t => transport v (z t)) :=
    continuous_iff_continuousAt.mpr fun t => (hz t).1.2.comp con.continuousAt
  have h := rot_homotopy (a := 0) (b := 2 * π)
    (H := fun q : ℝ × ℝ => (1-q.1) • transport w (z q.2) + q.1 • transport v (z q.2))
    (by positivity)
    (((continuous_const.sub continuous_fst).smul (c₁.comp continuous_snd)).add
      (continuous_fst.smul (c₂.comp continuous_snd))).continuousOn
    (fun q hq => by
      have ne := positive_segment (hz q.2).2 hq.1
      simpa only [map_add, map_smul, transport] using (map_ne_zero_iff e e.injective).mpr ne)
    (fun u _ => by simp only [z, exp_closed])
  simp only [sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add] at h
  exact h

theorem same_index {v : V → V} (hf : ContDiffAt ℝ 2 f p)
    (cv : ∀ᶠ x in 𝓝 p, ContinuousAt v x)
    (pos : ∀ᶠ x in 𝓝[≠] p, 0 < ⟪gradient f x,v x⟫) (n : ℤ) :
    IsIndex (transport (gradient f)) (e p) n ↔ IsIndex (transport v) (e p) n := by
  have he := circles (grad_cont hf) cv pos
  exact ⟨fun h => (he.and h).mono fun _ m => m.1.symm.trans m.2,
    fun h => (he.and h).mono fun _ m => m.1.trans m.2⟩

theorem common_index {v : V → V} (hf : ContDiffAt ℝ 2 f p)
    (cv : ∀ᶠ x in 𝓝 p, ContinuousAt v x)
    (pos : ∀ᶠ x in 𝓝[≠] p, 0 < ⟪gradient f x,v x⟫) :
    ∃! n : ℤ, IsIndex (transport (gradient f)) (e p) n ∧ IsIndex (transport v) (e p) n := by
  have nz : ∀ᶠ x in 𝓝[≠] (e p), transport v x ≠ 0 := by
    filter_upwards [(punctured_back p).eventually pos] with x hx
    apply (map_ne_zero_iff e e.injective).mpr
    intro eq
    simp [eq] at hx
  obtain ⟨R,hR,h⟩ := punctured (nz.and ((transport_cont cv).filter_mono nhdsWithin_le_nhds))
  obtain ⟨n,hn⟩ := circ_int hR (fun x hx d => (h x hx d).2) (fun x hx d => (h x hx d).1)
  have ind : IsIndex (transport v) (e p) n := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hn r hr.1 hr.2
  refine ⟨n,⟨(same_index hf cv pos n).mpr ind,ind⟩,fun m hm => ?_⟩
  obtain ⟨_,h₁,h₂⟩ := (hm.2.and ind).exists
  exact_mod_cast h₁.symm.trans h₂

theorem nondegenerate_field {v : V → V} (hf : ContDiffAt ℝ 2 f p)
    (crit : fderiv ℝ f p = 0) (det : (H f p).det ≠ 0)
    (cv : ∀ᶠ x in 𝓝 p, ContinuousAt v x)
    (pos : ∀ᶠ x in 𝓝[≠] p, 0 < ⟪gradient f x,v x⟫) :
    IsIndex (transport v) (e p) ((-1 : ℤ) ^ k f p) :=
  (same_index hf cv pos _).mp (nondegenerate hf crit det)

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LocalIndex
