import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Boxes
import Arche.Lessons.Manifolds.Sard

/-! Sard's theorem for a fixed linear projection in a box. A regular line through the box is transverse at every intersection, including those outside the box. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Vertical

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Boxes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {S : Type} [TopologicalSpace S] [ChartedSpace P S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S] [SecondCountableTopology S]
variable {F : S → E} (sm : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ F)
  (inj : ∀ p : S, Injective (mfderiv (𝓡 2) 𝓘(ℝ,E) F p))
  (B : Box (range F))

abbrev T (F : S → E) (p : S) : P →L[ℝ] E := mfderiv (𝓡 2) 𝓘(ℝ,E) F p

def proj (B : Box (range F)) (p : S) : E →L[ℝ] A2 :=
  (ContinuousLinearMap.fst _ _ _).comp (d B.ψ (F p))

include sm in
lemma perp {p : S} (hp : F p ∈ B.ψ.source) (v : P) : ⟪B.g (F p),T F p v⟫ = 0 := by
  have eq : B.h ∘ F =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [sm.continuous.continuousAt.eventually (B.ψ.open_source.eventually_mem hp)]
      with x hx using (B.zero hx).mp ⟨_,rfl⟩
  have e := eq.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ))
  rw [mfderiv_const,mfderiv_comp p ((B.smooth hp).differentiableAt
    (by simp)).mdifferentiableAt ((sm p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at e
  rw [Box.g,inner_gradient_left]
  exact DFunLike.congr_fun e v

include sm inj in
lemma iso {p : S} (hp : F p ∈ B.ψ.source) :
    Bijective ((proj B p).comp (T F p)) := by
  have h : Injective ((proj B p).comp (T F p)) := by
    intro x y he
    apply inj p
    apply d_inj B.ψ hp
    apply Prod.ext he
    funext j
    fin_cases j
    have le := perp sm B hp x
    have re := perp sm B hp y
    rw [B.inner hp] at le re
    exact le.trans re.symm
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((proj B p).comp (T F p)).toLinearMap) (by simp [P,A2])).mp h⟩

include sm inj in
lemma geom {p : S} (hp : F p ∈ B.ψ.source) (v : E) :
    v ∈ range (T F p) ↔ ⟪B.g (F p),v⟫ = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact perp sm B hp u
  intro hv
  obtain ⟨w,hw⟩ := (iso sm inj B hp).2 (proj B p v)
  refine ⟨w,d_inj B.ψ hp (Prod.ext hw ?_)⟩
  funext j
  fin_cases j
  rw [B.inner hp] at hv
  exact ((B.inner hp _).symm.trans (perp sm B hp w)).trans hv.symm

include sm inj in
lemma alternatives {p : S} (hp : F p ∈ B.ψ.source) (v : E) (hv : ‖v‖ = 1)
    (orth : ∀ w, ⟪v,T F p w⟫ = 0) : v = B.n (F p) ∨ v = -B.n (F p) := by
  let a := ⟪B.g (F p),v⟫ / ⟪B.g (F p),B.n (F p)⟫
  obtain ⟨w,hw⟩ := (geom sm inj B hp (v - a • B.n (F p))).mpr (by
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ (B.outward hp).ne',sub_self])
  have zero : T F p w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    calc
      _ = ⟪v - a • B.n (F p),T F p w⟫ := congrArg (fun z => ⟪z,T F p w⟫) hw
      _ = 0 := by rw [inner_sub_left,orth,real_inner_smul_left,Box.n,real_inner_smul_left,
        perp sm B hp,mul_zero,mul_zero,sub_zero]
  have e := sub_eq_zero.mp (hw.symm.trans zero)
  have s : |a| = 1 := by
    rw [e,norm_smul,B.unit hp,mul_one,Real.norm_eq_abs] at hv
    exact hv
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at s
  rcases s with s|s
  · left; rwa [s,one_smul] at e
  · right; rwa [s,neg_smul,one_smul] at e

lemma composite (π : E →L[ℝ] A2) (sm : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ F) (p : S) :
    (mfderiv (𝓡 2) 𝓘(ℝ,A2) (π ∘ F) p : P →L[ℝ] A2) = π.comp (T F p) := by
  rw [mfderiv_comp p ((π.contDiff (n := ∞)).contMDiff _ |>.mdifferentiableAt (by simp))
    ((sm p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,π.hasFDerivAt.fderiv]
  rfl

include sm inj in
theorem line {p : S} (hp : F p ∈ B.ψ.source) :
    ∃ (q : S) (u : E), F q ∈ B.ψ.source ∧ ‖u‖ = 1 ∧
      (∀ r : S, ∀ t : ℝ, F q + t • u = F r → u ∉ range (T F r)) := by
  let π := proj B p
  obtain ⟨v,hv⟩ := (LocalForm.d_bijective B.ψ hp).2 (0,1)
  have vn : v ≠ 0 := by
    intro e
    rw [e,map_zero] at hv
    exact zero_ne_one (congrFun (congrArg Prod.snd hv) 0)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr vn)]
  have ker : π u = 0 := by
    have e : π v = 0 := congrArg Prod.fst hv
    rw [map_smul,e,smul_zero]
  have c : ContMDiff (𝓡 2) 𝓘(ℝ,A2) ∞ (π ∘ F) := π.contDiff.contMDiff.comp sm
  have bij : Bijective (mfderiv (𝓡 2) 𝓘(ℝ,A2) (π ∘ F) p) := by
    rw [composite π sm]; exact iso sm inj B hp
  obtain ⟨φ,hp',eq⟩ := LocalForm.bijective_form c bij
  have op := φ.toOpenPartialHomeomorph.isOpen_image_source_inter
    (B.ψ.open_source.preimage sm.continuous)
  obtain ⟨y,⟨q,⟨hq,hb⟩,e⟩,reg⟩ := (dense_iff_inter_open.mp (Sard.sard c).2.1) _ op
    ⟨φ p,p,⟨hp',hp⟩,rfl⟩
  refine ⟨q,u,hb,hu,fun r t et mem => ?_⟩
  have sy := reg r (by
    change π (F r) = y
    rw [← et,map_add,map_smul,ker,smul_zero,add_zero]
    exact (eq q hq).symm.trans e)
  rw [composite π sm] at sy
  have ix := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (π.comp (T F r)).toLinearMap) (by simp [P,A2])).mpr sy
  obtain ⟨w,hw⟩ := mem
  have wz : w = 0 := ix (by
    change π (T F r w) = π (T F r 0)
    rw [hw,ker,map_zero,map_zero])
  rw [wz,map_zero] at hw
  exact one_ne_zero (hu.symm.trans (hw ▸ norm_zero))

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Vertical
