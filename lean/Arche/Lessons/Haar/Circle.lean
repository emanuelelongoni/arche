import Mathlib
noncomputable section
namespace Arche.Lessons.Haar.Circle
open MeasureTheory AddCircle
local notation "T" => AddCircle (1 : ℝ)

/-- top.haar.circle.proof, step 1 in the additive parametrisation. -/
theorem mean (f : C(T, ℂ)) :
    (∫ x, f x ∂haarAddCircle) = ∫ t in (0 : ℝ)..1, f t := by
  simpa [AddCircle.fourierCoeff] using
    (AddCircle.fourierCoeff_eq_intervalIntegral f 0 0)

private lemma scalar (f : C(T, ℂ)) (h : ∀ x y, f (x+y) = f x * f y)
    (unit : ∀ x, ‖f x‖ = 1) : ∃ n : ℤ, f = AddCircle.fourier n := by
  by_contra! hn
  have vanish (n : ℤ) : AddCircle.fourierCoeff f n = 0 := by
    let g := fun x : T => AddCircle.fourier (-n) x * f x
    have hg : ∃ y, g y ≠ 1 := by
      by_contra! he
      apply hn n
      ext y
      have e := congrArg (fun z => AddCircle.fourier n y * z) (he y)
      change AddCircle.fourier n y * (AddCircle.fourier (-n) y * f y) = AddCircle.fourier n y * 1 at e
      rw [← mul_assoc, ← AddCircle.fourier_add, add_neg_cancel,
        AddCircle.fourier_zero, one_mul, mul_one] at e
      exact e
    obtain ⟨y,hy⟩ := hg
    have eq (x : T) : g (y+x) = g y * g x := by
      unfold g
      rw [h, AddCircle.fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
      simp only [AddCircle.fourier_apply]
      ring
    have e := integral_add_left_eq_self (μ := haarAddCircle) g y
    simp_rw [eq, integral_const_mul] at e
    by_contra hnz
    exact hy (mul_right_cancel₀ hnz (e.trans (one_mul _).symm))
  have hz : AddCircle.fourierCoeff f = 0 := funext vanish
  have hs := AddCircle.hasSum_fourier_series_apply_of_summable
    (f := f) (by rw [hz]; exact summable_zero) 0
  simp [hz] at hs

  have e := unit 0
  rw [hs.unique hasSum_zero, norm_zero] at e
  exact zero_ne_one e

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

/-- top.haar.circle.proof, step 2. Schur's argument and Fourier uniqueness. -/
theorem classify (ρ : T → V →L[ℂ] V) (hc : Continuous ρ)
    (h0 : ρ 0 = 1) (ha : ∀ x y, ρ (x+y) = ρ x * ρ y)
    (irr : ∀ W : Submodule ℂ V, W ≠ ⊥ → (∀ x v, v ∈ W → ρ x v ∈ W) → W = ⊤) :
    Module.finrank ℂ V = 1 ∧ ∃ n : ℤ, ∀ x v, ρ x v = (↑(x.toCircle ^ n) : ℂ) • v := by
  have schur (x : T) : ∃ c : ℂ, ∀ v, ρ x v = c • v := by
    obtain ⟨c,he⟩ := Module.End.exists_eigenvalue (ρ x).toLinearMap
    have top := irr _ he (by
      intro y v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change ρ x (ρ y v) = _
      change ρ x v = _ at hv
      have comm := (ha x y).symm.trans ((congrArg ρ (add_comm x y)).trans (ha y x))
      change (ρ x * ρ y) v = _
      rw [comm]
      change ρ y (ρ x v) = _
      rw [hv, map_smul])
    change Module.End.eigenspace (ρ x).toLinearMap c = ⊤ at top
    exact ⟨c, fun v => Module.End.mem_eigenspace_iff.mp (by rw [top]; trivial)⟩
  choose c act using schur
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have line := irr (Submodule.span ℂ {v}) (by simp [hv]) (by
    intro x w hw
    rw [act]
    exact Submodule.smul_mem _ _ hw)
  constructor
  · have e := finrank_span_singleton (K := ℂ) hv
    rwa [line, finrank_top] at e
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  have nz : l v ≠ 0 := by rw [hl]; simpa using hv
  have cont : Continuous c := by
    have e : c = fun x => l (ρ x v) / l v := by
      ext x
      rw [act, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ nz]
    rw [e]
    fun_prop
  have mult (x y : T) : c (x+y) = c x * c y := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← act, ha, mul_smul, ← act, ← act]
    rfl
  have unit : c 0 = 1 := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← act, h0, one_smul]; rfl
  have modulus (x : T) : ‖c x‖ = 1 := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
    have le (y : T) : ‖c y‖ ≤ 1 := by
      by_contra! h
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B h
      have pow (j : ℕ) : c (j • y) = c y ^ j := by
        induction j with
        | zero => simp [unit]
        | succ j ih => rw [succ_nsmul, mult, ih, pow_succ]
      have b := hB (n • y) (Set.mem_univ _)
      rw [pow, norm_pow] at b
      exact hn.not_ge b
    have e := congrArg norm (mult x (-x))
    rw [add_neg_cancel, unit, norm_one, norm_mul] at e
    exact le_antisymm (le x) (e.le.trans (mul_le_of_le_one_right (norm_nonneg _) (le _)))
  obtain ⟨n,hn⟩ := scalar ⟨c, cont⟩ mult modulus
  refine ⟨n, fun x w => ?_⟩
  have e : c x = AddCircle.fourier n x := DFunLike.congr_fun hn x
  rw [act, e, AddCircle.fourier_apply, toCircle_zsmul]

/-- top.haar.circle.proof, converse on the complex line. -/
theorem powers (n : ℤ) :
    let f := (AddCircle.fourier n : C(T, ℂ))
    f 0 = 1 ∧ (∀ x y, f (x+y) = f x * f y) ∧
    (∀ x, f x = (↑(x.toCircle ^ n) : ℂ)) ∧
    ∀ W : Submodule ℂ ℂ, W ≠ ⊥ → (∀ x v, v ∈ W → f x * v ∈ W) → W = ⊤ := by
  refine ⟨AddCircle.fourier_eval_zero n, ?_, ?_, ?_⟩
  · intro x y
    simp only [AddCircle.fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  · intro x
    rw [AddCircle.fourier_apply, toCircle_zsmul]
  · intro W hw _
    obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    apply top_unique
    intro w _
    simpa [smul_eq_mul, div_mul_cancel₀ _ hne] using W.smul_mem (w/z) hz

/-- top.haar.circle.proof, orthogonality of the powers by translation. -/
theorem orthogonal (i j : ℤ) :
    AddCircle.fourierCoeff (AddCircle.fourier j : C(T, ℂ)) i = if i = j then 1 else 0 := by
  unfold AddCircle.fourierCoeff
  simp only [smul_eq_mul, ← AddCircle.fourier_add]
  split_ifs with h
  · subst j
    simp
  · have ne : -i+j ≠ 0 := by omega
    exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (AddCircle.fourier_add_half_inv_index ne (by norm_num : (0 : ℝ) < 1))

end Arche.Lessons.Haar.Circle
