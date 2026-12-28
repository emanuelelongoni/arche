import Mathlib
import Arche.Lessons.Manifolds.Submanifolds

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Frames

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Arche.Lessons.Manifolds.Submanifolds Arche.Lessons.Manifolds.ChartFields

noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev E := V × V
abbrev F := ℝ × ℝ × ℝ

def frames : Set E := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1,p.2⟫ = 0}
def gram (p : E) : F := (⟪p.1,p.1⟫, ⟪p.2,p.2⟫, ⟪p.1,p.2⟫)

lemma level (p : E) : p ∈ frames ↔ gram p = (1,1,0) := by
  simp only [frames, Set.mem_ofPred_eq, gram, Prod.mk.injEq, real_inner_self_eq_norm_sq]
  have hn (v : V) : ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg v]
  rw [hn, hn]

lemma regular (p : E) (hp : gram p = (1,1,0)) : Function.Surjective (fderiv ℝ gram p) := by
  have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ V V) p := hasFDerivAt_fst
  have h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ V V) p := hasFDerivAt_snd
  have hd := ((h1.inner ℝ h1).prodMk ((h2.inner ℝ h2).prodMk (h1.inner ℝ h2))).fderiv
  have eq (u v : V) : fderiv ℝ gram p (u,v) =
      (⟪p.1,u⟫ + ⟪u,p.1⟫, ⟪p.2,v⟫ + ⟪v,p.2⟫, ⟪p.1,v⟫ + ⟪u,p.2⟫) :=
    DFunLike.congr_fun hd (u,v)
  simp only [gram, Prod.mk.injEq] at hp
  rintro ⟨a,b,c⟩
  refine ⟨((a/2) • p.1, (b/2) • p.2 + c • p.1), ?_⟩
  rw [eq]
  have hz := (real_inner_comm p.1 p.2).trans hp.2.2
  simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    hp.1, hp.2.1, hp.2.2, hz, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

private lemma dimE : Module.finrank ℝ E = 6 := by simp [E,V, Module.finrank_prod]
private lemma dimF : Module.finrank ℝ F = 3 := by simp [F,Module.finrank_prod]

/-- Keep the three equations as the last coordinates. Complete their differentials
to an invertible derivative by extending coordinates on the kernel. -/
private lemma chart (p : E) (hp : gram p = (1,1,0)) :
    ∃ φ : Chart 𝓘(ℝ,E) E (Coord 3 3), p ∈ φ.source ∧ Adapted φ frames := by
  let D := fderiv ℝ gram p
  let K := LinearMap.ker D.toLinearMap
  have hK : Module.finrank ℝ K = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [LinearMap.range_eq_top.mpr (regular p hp), finrank_top, dimE, dimF] at h
    change 3 + Module.finrank ℝ K = 6 at h
    omega
  let L : K ≃L[ℝ] (Fin 3 → ℝ) := .ofFinrankEq (by rw [hK, Module.finrank_fin_fun])
  let B : F ≃L[ℝ] (Fin 3 → ℝ) := .ofFinrankEq (by rw [dimF, Module.finrank_fin_fun])
  obtain ⟨P,hP⟩ := L.toLinearEquiv.toLinearMap.exists_extend
  let C := P.toContinuousLinearMap
  let J := C.prod (B.toContinuousLinearMap.comp D)
  have hj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).mpr ?_
    intro x hx
    have h0 : D x = 0 := B.map_eq_zero_iff.mp (congrArg Prod.snd hx)
    let y : K := ⟨x, h0⟩
    have hy : L y = 0 := (DFunLike.congr_fun hP y).symm.trans (congrArg Prod.fst hx)
    exact congrArg Subtype.val (L.map_eq_zero_iff.mp hy)
  have sur : Function.Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := J.toLinearMap) (by rw [dimE]; simp [Module.finrank_prod])).mp hj
  let e := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hj)
    (LinearMap.range_eq_top.mpr sur)
  let G : E → Coord 3 3 := fun x => (C x, B (gram x - (1,1,0)))
  have smooth : ContDiff ℝ ω gram :=
    (contDiff_fst.inner ℝ contDiff_fst).prodMk
      ((contDiff_snd.inner ℝ contDiff_snd).prodMk (contDiff_fst.inner ℝ contDiff_snd))
  have hg : ContDiff ℝ ω G := by unfold G; fun_prop
  have hd : HasFDerivAt G e.toContinuousLinearMap p :=
    C.hasFDerivAt.prodMk (B.hasFDerivAt.comp p
      (((smooth.differentiable (by simp)) p).hasFDerivAt.sub_const (1,1,0)))
  let U := hg.contDiffAt.toOpenPartialHomeomorph G hd (by simp)
  have hU : p ∈ U.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hi : ContDiffAt ℝ ω U.symm (G p) := hg.contDiffAt.to_localInverse hd (by simp)
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (hi.eventually (by simp))
  let A := (U.symm.restrOpen W ho).symm
  let φ : Chart 𝓘(ℝ,E) E (Coord 3 3) :=
    { toPartialEquiv := A.toPartialEquiv
      open_source := A.open_source
      open_target := A.open_target
      contMDiffOn_toFun := (hg.of_le (show ∞ ≤ ω by simp)).contMDiff.contMDiffOn
      contMDiffOn_invFun := fun y hy =>
        ((show ContDiffAt ℝ ω U.symm y from hW hy.2).of_le (show ∞ ≤ ω by simp)).contMDiffAt.contMDiffWithinAt }
  refine ⟨φ, ?_, ?_⟩
  · exact ⟨hU,hw⟩
  · intro x _
    change x ∈ frames ↔ B (gram x - (1,1,0)) = 0
    rw [B.map_eq_zero_iff, sub_eq_zero, level]

theorem certificate : frames.Nonempty ∧ Module.finrank ℝ E = 6 ∧ Module.finrank ℝ F = 3 ∧
    (∀ p ∈ frames, Function.Surjective (fderiv ℝ gram p)) ∧
    IsSubmanifold 𝓘(ℝ,E) 3 3 frames := by
  refine ⟨⟨(EuclideanSpace.single 0 1, EuclideanSpace.single 1 1), ?_⟩, dimE, dimF,
    fun p h => regular p ((level p).mp h), fun p h => chart p ((level p).mp h)⟩
  rw [level]
  simp [gram, EuclideanSpace.inner_single_left]

end

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Frames
