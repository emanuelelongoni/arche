import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Distances

def represented (n : ℤ) := ∃ a b : ℤ, a ^ 2 + a * b + 5 * b ^ 2 = n

private lemma excluded (n : ℤ) (hn : n = 3 ∨ n = 13) : ¬ represented n := by
  rintro ⟨a, b, hab⟩
  have sq : (2 * a + b) ^ 2 + 19 * b ^ 2 = 4 * n := by linear_combination 4 * hab
  have h : n ≤ 13 := by omega
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! h' <;>
      nlinarith [sq_nonneg (2 * a + b)]
  have ha : -4 ≤ a ∧ a ≤ 4 := by
    constructor <;> by_contra! h' <;>
      nlinarith [sq_nonneg b]
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ha1, ha2⟩ := ha
  interval_cases b <;> interval_cases a <;> norm_num at hab <;> omega

theorem norms :
    represented 1 ∧ ¬ represented 3 ∧ represented 5 ∧ represented 7 ∧ represented 11 ∧
    ¬ represented 13 :=
  ⟨⟨1, 0, by decide⟩, excluded 3 (.inl rfl), ⟨0, 1, by decide⟩,
   ⟨1, 1, by decide⟩, ⟨2, 1, by decide⟩, excluded 13 (.inr rfl)⟩

noncomputable def θ : ℂ := ⟨1 / 2, Real.sqrt 19 / 2⟩

def near (z : ℂ) := ∃ a b : ℤ, ‖z - (a + b * θ)‖ < 1

private lemma gap (z : ℂ) (hz : z.im = Real.sqrt 19 / 4) : ¬ near z := by
  rintro ⟨a, b, h⟩
  have k := (Complex.abs_im_le_norm _).trans_lt h
  norm_num [Complex.mul_im, θ, hz] at k
  have hs : 4 < Real.sqrt 19 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19), Real.sqrt_nonneg 19]
  obtain ⟨lo, hi⟩ := abs_lt.mp k
  rcases le_or_gt b 0 with hb | hb
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    nlinarith
  · have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith

theorem disc :
    near (1 / 2) ∧ ¬ near (θ / 2) ∧ near (3 / 4 * θ) ∧ near (1 / 4 * θ) ∧
    ¬ near ((1 + θ) / 2) := by
  have hθ : ‖θ‖ ^ 2 = 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold θ
    dsimp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19)]
  have small : ‖(1 / 4 : ℂ) * θ‖ < 1 := by
    rw [norm_mul]
    norm_num
    nlinarith
  refine ⟨⟨0, 0, ?_⟩, gap _ ?_, ⟨0, 1, ?_⟩, ⟨0, 0, ?_⟩, gap _ ?_⟩
  · norm_num
  · norm_num [θ, Complex.div_im]; ring
  · rw [show (3 / 4 : ℂ) * θ - (↑(0 : ℤ) + ↑(1 : ℤ) * θ) = -(1 / 4 * θ) by
          push_cast; ring, norm_neg]
    exact small
  · simpa using small
  · norm_num [θ, Complex.div_im]; ring

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Distances
