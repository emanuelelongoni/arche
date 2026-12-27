import Mathlib

open Filter Set Metric Topology
open scoped NNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem m4 [FiniteDimensional ℝ E] :
    (∀ (f g : E → E) (a : E), DifferentiableAt ℝ f a → DifferentiableAt ℝ g (f a) →
      (∀ᶠ x in 𝓝 a, g (f x) = x) → Function.Bijective (fderiv ℝ f a)) ∧
    (∀ g : ℝ → ℝ, (∀ x : ℝ, g (x^3) = x) → ¬ DifferentiableAt ℝ g 0) := by
  constructor
  · intro f g a hf hg he
    have h := (hg.hasFDerivAt.comp a hf.hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq (show g ∘ f =ᶠ[𝓝 a] id from he))
    have hi : Function.LeftInverse (fderiv ℝ g (f a)) (fderiv ℝ f a) :=
      fun x => DFunLike.congr_fun h x
    exact ⟨hi.injective, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ f a).toLinearMap)).mp hi.injective⟩
  · intro g h hg
    have hd : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
      simpa using! (hasDerivAt_id' (0:ℝ)).pow 3
    have hg' : HasDerivAt g (deriv g 0) ((0:ℝ)^3) := by simpa using hg.hasDerivAt
    have hh := hg'.comp (0:ℝ) hd
    have hid : HasDerivAt id ((deriv g 0) * 0) (0:ℝ) := by
      simpa [Function.comp_def, h, id_def] using! hh
    simpa using hid.unique (hasDerivAt_id (0:ℝ))


open scoped Matrix.Norms.Operator
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

private theorem square (X : M) :
    HasStrictFDerivAt (fun X : M => X^2) (fderiv ℝ (fun X : M => X^2) X) X ∧
    ∀ H : M, fderiv ℝ (fun X : M => X^2) X H = X * H + H * X := by
  have h := hasStrictFDerivAt_id (𝕜 := ℝ) X
  have he : (fun X : M => X ^ 2) = id * id := by ext; simp [sq]
  rw [he]
  erw [(h.mul' h).hasFDerivAt.fderiv]
  exact ⟨h.mul' h, fun H => rfl⟩

theorem m8 :
    (∀ X H : M, fderiv ℝ (fun X : M => X^2) X H = X * H + H * X) ∧
    (∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ 1 ∈ U ∧ 1 ∈ V ∧
      ∀ Y ∈ V, ∃! X, X ∈ U ∧ X^2 = Y) ∧
    (∀ c s : ℝ, c^2 + s^2 = 1 → (!![c,s;s,-c] : M)^2 = 1) ∧
    ¬Function.Injective (fderiv ℝ (fun X : M => X^2) !![1,0;0,-1]) := by
  refine ⟨fun X => (square X).2, ?_, ?_, ?_⟩
  · let L := fderiv ℝ (fun X : M => X^2) 1
    have hl (X : M) : L X = (2:ℝ) • X := by
      simp [L, (square 1).2, two_smul]
    have hi : Function.Injective L := by
      intro X Y h
      rw [hl, hl] at h
      exact smul_right_injective M (by norm_num : (2:ℝ) ≠ 0) h
    let A : M ≃L[ℝ] M := ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi))
    have hd : HasStrictFDerivAt (fun X : M => X^2) (A : M →L[ℝ] M) 1 := (square 1).1
    let e := hd.toOpenPartialHomeomorph _
    refine ⟨e.source, e.target, e.open_source, e.open_target, hd.mem_toOpenPartialHomeomorph_source,
      ?_, fun Y hY => ⟨e.symm Y, ⟨e.map_target hY, e.right_inv hY⟩, ?_⟩⟩
    · simpa using hd.image_mem_toOpenPartialHomeomorph_target
    · rintro X ⟨hx, rfl⟩
      exact (e.left_inv hx).symm
  · intro c s h
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> nlinarith
  · intro h
    have he : (!![0,1;0,0] : M) = 0 := by
      apply h
      rw [(square _).2, map_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have := congrArg (fun X : M => X 0 1) he
    norm_num at this

#check smul_right_injective
#check ContDiffOn.contDiffAt
#check Metric.isClosed_closedBall
#check HasStrictFDerivAt.sub
#check HasStrictFDerivAt.comp
#check norm_sub_le
#check norm_sub_le_iff

