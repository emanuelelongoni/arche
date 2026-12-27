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


noncomputable def step (f : E → E) (A : E ≃L[ℝ] E) (y x : E) := x + A.symm (y - f x)

omit [NormedSpace ℝ E] in
private theorem converge [CompleteSpace E] {r : ℝ} {a : E} (hr : 0 < r) (S : E → E)
    (hm : MapsTo S (closedBall a r) (ball a r))
    (hl : ∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r, ‖S x - S z‖ ≤ ‖x-z‖/2) :
    ∃ p ∈ closedBall a r, S p = p ∧
      (∀ z ∈ closedBall a r, S z = z → z = p) ∧
      ∀ z ∈ closedBall a r, Tendsto (fun n => S^[n] z) atTop (𝓝 p) := by
  have H := hm.mono_right ball_subset_closedBall
  have hc : ContractingWith (1/2 : ℝ≥0) (H.restrict S _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (S x) (S z) ≤ ((↑((1:ℝ≥0)/2)):ℝ) * dist (x:E) (z:E)
    push_cast
    rw [dist_eq_norm, dist_eq_norm]
    linarith [hl x x.property z z.property]
  obtain ⟨p,hp,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete H hc
    (mem_closedBall_self hr.le) (edist_ne_top _ _)
  change S p = p at hfix
  have hu : ∀ z ∈ closedBall a r, S z = z → z = p := by
    intro z hz h
    have h' := hl z hz p hp
    rw [h,hfix] at h'
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-p)]))
  refine ⟨p,hp,hfix,hu,fun z hz => ?_⟩
  obtain ⟨w,hw,hw',ht,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete H hc
    hz (edist_ne_top _ _)
  rw [hu w hw hw'] at ht
  exact ht

theorem m3 [CompleteSpace E] [Nontrivial E] {U : Set E} (hU : IsOpen U)
    {a : E} (ha : a ∈ U) {f : E → E} (hf : ContDiffOn ℝ 1 f U) (A : E ≃L[ℝ] E)
    (hd : HasFDerivAt f (A : E →L[ℝ] E) a) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ U ∧
      (∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
        ‖x-z‖ ≤ 2 * ‖A.symm.toContinuousLinearMap‖ * ‖f x - f z‖) ∧
      ∀ y : E, ‖y - f a‖ < r / (2 * ‖A.symm.toContinuousLinearMap‖) →
        let S := step f A y
        MapsTo S (closedBall a r) (ball a r) ∧
        (∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r, ‖S x - S z‖ ≤ ‖x-z‖/2) ∧
        (∀ x, S x = x ↔ f x = y) ∧
        ∃ p ∈ closedBall a r, S p = p ∧ f p = y ∧
          (∀ z ∈ closedBall a r, S z = z → z = p) ∧
          (∀ z ∈ closedBall a r, f z = y → z = p) ∧
          ∀ z ∈ closedBall a r, Tendsto (fun n => S^[n] z) atTop (𝓝 p) := by
  let B := A.symm.toContinuousLinearMap
  have hd' := (hf.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt hd (by norm_num)
  have h := (hasStrictFDerivAt_id (𝕜 := ℝ) a).sub (B.hasStrictFDerivAt.comp a hd')
  have he : ContinuousLinearMap.id ℝ E - B.comp (A : E →L[ℝ] E) = 0 := by
    ext x; simp [B]
  rw [he] at h
  obtain ⟨V,hV,hl⟩ := h.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  obtain ⟨r,hr,hrV⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV (hU.mem_nhds ha))
  have h0 (x) (hx : x ∈ closedBall a r) (z) (hz : z ∈ closedBall a r) :
      ‖x - B (f x) - (z - B (f z))‖ ≤ ‖x - z‖ / 2 := by
    simpa [div_eq_mul_inv, mul_comm] using hl x (hrV hx).1 z (hrV hz).1
  refine ⟨r,hr,fun x hx => (hrV hx).2,?_,?_⟩
  · intro x hx z hz
    have heq : x-z = x - B (f x) - (z - B (f z)) + B (f x - f z) := by
      rw [map_sub]; abel
    have hp := norm_add_le (x - B (f x) - (z - B (f z))) (B (f x - f z))
    rw [← heq] at hp
    change ‖x-z‖ ≤ 2 * ‖B‖ * ‖f x - f z‖
    linarith [B.le_opNorm (f x - f z), h0 x hx z hz]
  intro y hy
  let S := step f A y
  have hs (x : E) : S x = x + B (y - f x) := rfl
  have hlip : ∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r, ‖S x - S z‖ ≤ ‖x-z‖/2 := by
    intro x hx z hz
    rw [show S x - S z = x - B (f x) - (z - B (f z)) by rw [hs,hs,map_sub,map_sub]; abel]
    exact h0 x hx z hz
  have hB : 0 < ‖B‖ := by
    apply norm_pos_iff.mpr
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    intro h'
    have h'' := DFunLike.congr_fun h' x
    exact hx (A.symm.injective (by simpa [B] using h''))
  have hm : MapsTo S (closedBall a r) (ball a r) := by
    intro x hx
    have heq : S x - a = S x - S a + B (y - f a) := by rw [hs a]; abel
    rw [mem_ball, dist_eq_norm, heq]
    apply (norm_add_le _ _).trans_lt
    have hl' := hlip x hx a (mem_closedBall_self hr.le)
    rw [mem_closedBall, dist_eq_norm] at hx
    change ‖y - f a‖ < r / (2 * ‖B‖) at hy
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * ‖B‖)).mp hy, B.le_opNorm (y - f a)]
  have hequiv (x : E) : S x = x ↔ f x = y := by
    simp [S, step, sub_eq_zero]
    <;> exact eq_comm
  obtain ⟨p,hp,hfix,hu,ht⟩ := converge hr S hm hlip
  exact ⟨hm,hlip,hequiv,p,hp,hfix,(hequiv p).mp hfix,hu,
    fun z hz hz' => hu z hz ((hequiv z).mpr hz'),ht⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Inverse
