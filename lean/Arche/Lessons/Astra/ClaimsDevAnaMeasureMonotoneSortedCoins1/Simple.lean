import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Set.Infinite

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Simple
open Set MeasureTheory

/-- Finite range on the interval suffices. No measurability is needed. -/
theorem inverse_root :
    (¬ ∃ s : ℝ → ℝ, (s '' Ioc 0 1).Finite ∧ ∀ x ∈ Ioc (0:ℝ) 1, 1 / √x ≤ s x) ∧
    (∀ a ∈ Ioc (0:ℝ) 1, (∫ x in a..1, 1 / √x) = 2 - 2*√a) ∧
    IntegrableOn (fun x : ℝ => 1 / √x) (Ioc 0 1) ∧
    (∫ x in Ioc (0:ℝ) 1, 1 / √x) = 2 := by
  constructor
  · rintro ⟨s,h,above⟩
    obtain ⟨M,hM⟩ := h.bddAbove
    let B := max M 1 + 1
    have big : M < B := by unfold B; linarith [le_max_left M (1:ℝ)]
    have one : 1 ≤ B := by unfold B; linarith [le_max_right M (1:ℝ)]
    have pos : 0 < B := by linarith
    have x : B⁻¹ ^ 2 ∈ Ioc (0:ℝ) 1 :=
      ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one)⟩
    have bad := (above _ x).trans (hM (mem_image_of_mem s x))
    rw [Real.sqrt_sq (by positivity : 0 ≤ B⁻¹), one_div, inv_inv] at bad
    exact big.not_ge bad
  have eq (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      IntegrableOn (fun x : ℝ => 1 / √x) (Ioc a 1) ∧
      (∫ x in a..1, 1 / √x) = 2 - 2*√a := by
    have same : Set.EqOn (fun x : ℝ => 1 / √x) (fun x => x ^ (-(1/2):ℝ)) (Ioc a 1) := by
      intro x hx
      dsimp
      rw [Real.rpow_neg (ha.trans hx.1.le), Real.sqrt_eq_rpow, one_div]
    constructor
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha').mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2)))).congr_fun
          same.symm measurableSet_Ioc
    · rw [intervalIntegral.integral_of_le ha', setIntegral_congr_fun measurableSet_Ioc same,
        ← intervalIntegral.integral_of_le ha', integral_rpow (.inl (by norm_num)),
        show (-(1/2):ℝ)+1 = 1/2 by norm_num, Real.one_rpow, ← Real.sqrt_eq_rpow]
      ring
  refine ⟨fun a ha => (eq a ha.1.le ha.2).2, (eq 0 le_rfl zero_le_one).1, ?_⟩
  simpa [intervalIntegral.integral_of_le zero_le_one] using (eq 0 le_rfl zero_le_one).2

theorem no_split :
    ¬ ∃ s t : ℝ → ℝ, (s '' Icc 0 1).Finite ∧ (t '' Icc 0 1).Finite ∧
      ∀ x ∈ Icc (0:ℝ) 1, s x ≤ x ∧ t x ≤ 1-x ∧ s x + t x = 1 := by
  rintro ⟨s,t,hs,_,h⟩
  apply Icc_infinite (show (0:ℝ) < 1 by norm_num)
  apply hs.subset
  intro x hx
  obtain ⟨a,b,c⟩ := h x hx
  exact ⟨x,hx,by linarith⟩

theorem never_reaches (X : Type*) (n : ℕ) (hn : 1 ≤ n) :
    { _x : X | (1:ℝ) ≤ 1 - 1 / (n:ℝ) } = ∅ := by
  ext
  simp [show n ≠ 0 by omega]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Simple
