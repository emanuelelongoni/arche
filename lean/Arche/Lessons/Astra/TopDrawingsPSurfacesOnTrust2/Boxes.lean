import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripDirection
import Arche.Lessons.Manifolds.LocalForm

/-! Cut an adapted chart down to a box (a coordinate ball). The two half boxes are connected, and the gradient of its last coordinate is a continuous local choice of normal. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Boxes

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Submanifolds
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open scoped Gradient
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev W := Coord 2 1
abbrev A2 := Fin 2 → ℝ
def last : W →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd _ _ _)

structure Box (M : Set E) where
  ψ : Chart 𝓘(ℝ,E) E W
  form : Adapted ψ M
  cv : Convex ℝ ψ.target

lemma box {M : Set E} (h : IsSubmanifold 𝓘(ℝ,E) 2 1 M) {x : E} (hx : x ∈ M) :
    ∃ B : Box M, x ∈ B.ψ.source := by
  obtain ⟨ψ,hx,form⟩ := h x hx
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ψ.open_target _ (mem_target ψ hx)
  let φ := restr ψ (Metric.isOpen_ball (x := ψ x) (ε := r))
  have cv : Convex ℝ φ.target := by
    rw [show φ.target = ball (ψ x) r from restr_target ψ _ sub]
    exact convex_ball _ _
  have f : Adapted φ M := fun y hy => form _ ((restr_source ψ _).mp hy).1
  exact ⟨⟨φ,f,cv⟩,(restr_source ψ Metric.isOpen_ball).mpr ⟨hx,mem_ball_self hr⟩⟩

namespace Box
variable {M : Set E} (B : Box M)

def h : E → ℝ := last ∘ B.ψ
def high := {x ∈ B.ψ.source | 0 < B.h x}
def low := {x ∈ B.ψ.source | B.h x < 0}
def g := gradient B.h
def n (x : E) := ‖B.g x‖⁻¹ • B.g x

lemma zero {x} (hx : x ∈ B.ψ.source) : x ∈ M ↔ B.h x = 0 := by
  rw [B.form x hx]
  exact ⟨fun h => congrFun h 0,fun h => funext (fun i => by fin_cases i; exact h)⟩

lemma high_open : IsOpen B.high :=
  B.ψ.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt (continuous_const (y := (0:ℝ))) last.continuous)
lemma low_open : IsOpen B.low :=
  B.ψ.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt last.continuous (continuous_const (y := (0:ℝ))))

lemma part (s : Set W) (cv : Convex ℝ s) : IsPreconnected {x ∈ B.ψ.source | B.ψ x ∈ s} := by
  have eq : {x ∈ B.ψ.source | B.ψ x ∈ s} = B.ψ.symm '' (B.ψ.target ∩ s) := by
    ext x
    constructor
    · exact fun h => ⟨_,⟨mem_target _ h.1,h.2⟩,left_inv _ h.1⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨mem_source _ hy,by rwa [right_inv _ hy]⟩
  rw [eq]
  exact (B.cv.inter cv).isPreconnected.image _ (B.ψ.symm.contMDiffOn.continuousOn.mono
    inter_subset_left)

lemma upper : IsPreconnected B.high := B.part _ (convex_halfSpace_gt last.isLinear 0)
lemma lower : IsPreconnected B.low := B.part _ (convex_halfSpace_lt last.isLinear 0)

lemma off_high {x} (hx : x ∈ B.high) : x ∉ M := fun e => hx.2.ne' ((B.zero hx.1).mp e)
lemma off_low {x} (hx : x ∈ B.low) : x ∉ M := fun e => hx.2.ne ((B.zero hx.1).mp e)

lemma smooth {x} (hx : x ∈ B.ψ.source) : ContDiffAt ℝ ∞ B.h x :=
  last.contDiff.contDiffAt.comp x (B.ψ.contMDiffOn.contMDiffAt
    (B.ψ.open_source.mem_nhds hx)).contDiffAt

lemma inner {x} (hx : x ∈ B.ψ.source) (v : E) : ⟪B.g x,v⟫ = (d B.ψ x v).2 0 := by
  have e := (last.hasFDerivAt.comp x
    ((B.ψ.contMDiffOn.contMDiffAt (B.ψ.open_source.mem_nhds hx)).contDiffAt
      |>.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [g,inner_gradient_left,h,e,d,mfderiv_eq_fderiv]
  rfl

lemma g_ne {x} (hx : x ∈ B.ψ.source) : B.g x ≠ 0 := by
  obtain ⟨v,hv⟩ := (LocalForm.d_bijective B.ψ hx).2 (0,1)
  have e := B.inner hx v
  intro z
  rw [z,inner_zero_left,hv] at e
  exact zero_ne_one e

lemma n_cont {x} (hx : x ∈ B.ψ.source) : ContinuousAt B.n x := by
  have c : ContinuousAt B.g x :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      ((B.smooth hx).continuousAt_fderiv (by simp))
  exact (c.norm.inv₀ (norm_ne_zero_iff.mpr (B.g_ne hx))).smul c

lemma unit {x} (hx : x ∈ B.ψ.source) : ‖B.n x‖ = 1 := by
  rw [n,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (B.g_ne hx))]

lemma outward {x} (hx : x ∈ B.ψ.source) : 0 < ⟪B.g x,B.n x⟫ := by
  rw [n,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have := norm_pos_iff.mpr (B.g_ne hx)
  positivity

lemma along {x} (hx : x ∈ B.ψ.source) (v : E) :
    HasDerivAt (fun t : ℝ => B.h (x + t • v)) ⟪B.g x,v⟫ 0 := by
  have e : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  rw [g,inner_gradient_left]
  refine HasFDerivAt.comp_hasDerivAt (l := B.h) (l' := fderiv ℝ B.h x)
    (f := fun t : ℝ => x + t • v) 0 ?_ e
  simpa using ((B.smooth hx).differentiableAt (by simp)).hasFDerivAt

lemma toward {x v} (hx : x ∈ B.ψ.source) (hm : x ∈ M) (hv : 0 < ⟪B.g x,v⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ B.high := by
  have c : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have e : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa [ContinuousAt] using e.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  exact (c.eventually (B.ψ.open_source.eventually_mem hx)).and
    (StripDirection.plus (B.along hx v) hv (by simp [(B.zero hx).mp hm]))

lemma away {x v} (hx : x ∈ B.ψ.source) (hm : x ∈ M) (hv : ⟪B.g x,v⟫ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ B.low := by
  have c : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have e : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa [ContinuousAt] using e.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  have h := StripDirection.plus (B.along hx v).neg (neg_pos.mpr hv)
    (by simp [(B.zero hx).mp hm])
  exact (c.eventually (B.ψ.open_source.eventually_mem hx)).and (h.mono fun _ h => neg_pos.mp h)
end Box

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Boxes
