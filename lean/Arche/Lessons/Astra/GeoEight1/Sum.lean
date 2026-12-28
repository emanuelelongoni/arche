import Arche.Lessons.Astra.GeoEight1.Shared

open scoped Real RealInnerProductSpace ComplexConjugate
open Arche.Lessons.Astra.GeoEight1.Shared
open Complex
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Sum

variable {n N : ℕ}

lemma phase_sub (z a b : E n) : phase z (a - b) = phase z a * conj (phase z b) := by
  rw [phase, phase, phase, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp [map_ofNat]
  ring

lemma phase_norm (z a : E n) : ‖phase z a‖ = 1 := by
  have he : 2 * π * I * (⟪z,a⟫ : ℂ) = ((2 * π * ⟪z,a⟫ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [phase, he, norm_exp_ofReal_mul_I]

lemma phase_sum (z : E n) (v : Fin N → E n) (c : ℝ) :
    (∑ i, ∑ j, (c : ℂ) * phase z (v i - v j)) =
      ((c * ‖∑ i, phase z (v i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_mul, ← normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  simp only [phase_sub, Finset.mul_sum]

lemma upper {r : ℝ} (x : Z n → E n) (hx : x 0 = 0) (v : Fin N → E n)
    (sep : ∀ i j m, ¬ (i = j ∧ m = 0) → r ≤ ‖x m + (v i - v j)‖)
    (f : E n → ℝ) (neg : ∀ z, r ≤ ‖z‖ → f z ≤ 0)
    (sf : ∀ w, Summable fun m => f (x m + w)) :
    (∑ i, ∑ j, ∑' m, f (x m + (v i - v j))) ≤ N * f 0 := by
  have pair (i j : Fin N) :
      ∑' m, f (x m + (v i - v j)) ≤ if i = j then f 0 else 0 := by
    by_cases hij : i = j
    · subst j
      have h := (sf (v i - v i)).neg.le_tsum 0 fun m hm =>
        neg_nonneg.mpr (neg _ (sep i i m fun h => hm h.2))
      rw [tsum_neg] at h
      simpa [hx] using neg_le_neg_iff.mp h
    · rw [ite_eq_right hij]
      exact tsum_nonpos fun m => neg _ (sep i j m fun h => hij h.1)
  exact (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pair i j).trans (by simp)

theorem bound (hN : 0 < N) {r : ℝ} {D : ℝ} (hd : 0 < D)
    (x y : Z n → E n) (hx : x 0 = 0) (hy : y 0 = 0) (v : Fin N → E n)
    (sep : ∀ i j m, ¬ (i = j ∧ m = 0) → r ≤ ‖x m + (v i - v j)‖)
    (f g : E n → ℝ) (neg : ∀ z, r ≤ ‖z‖ → f z ≤ 0)
    (pos : ∀ z, 0 ≤ g z) (pg : 0 < g 0)
    (sf : ∀ w, Summable fun m => f (x m + w)) (sg : Summable fun k => g (y k))
    (poisson : ∀ w, (∑' m, (f (x m + w) : ℂ)) =
      (D : ℂ)⁻¹ * ∑' k, (g (y k) : ℂ) * phase (y k) w) :
    (N : ℝ) / D ≤ f 0 / g 0 := by
  let T (i j : Fin N) (k : Z n) := (g (y k) : ℂ) * phase (y k) (v i - v j)
  have st (i j : Fin N) : Summable (T i j) := by
    apply Summable.of_norm
    exact sg.norm.congr fun k => by unfold T; rw [norm_mul, norm_real, phase_norm, mul_one]
  let B (k : Z n) := g (y k) * ‖∑ i, phase (y k) (v i)‖ ^ 2
  have hs : HasSum (fun k => (B k : ℂ)) (∑ i, ∑ j, ∑' k, T i j k) := by
    simp only [B, ← phase_sum]
    exact hasSum_sum fun i _ => hasSum_sum fun j _ => (st i j).hasSum
  have sb : Summable B := by
    simpa using reCLM.summable hs.summable
  have eq : (∑ i, ∑ j, ∑' m, f (x m + (v i - v j))) = D⁻¹ * ∑' k, B k := by
    apply ofReal_injective
    simp only [ofReal_sum, ofReal_tsum, ofReal_mul, ofReal_inv, poisson, hs.tsum_eq,
      Finset.mul_sum, T]
  have low := sb.le_tsum 0 fun k _ => mul_nonneg (pos (y k)) (sq_nonneg _)
  have zero : B 0 = g 0 * (N : ℝ) ^ 2 := by simp [B, hy, phase]
  rw [zero] at low
  have h := upper x hx v sep f neg sf
  rw [eq, inv_mul_le_iff₀ hd] at h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hd pg]
  apply le_of_mul_le_mul_left _ hn
  nlinarith [low.trans h]

end Arche.Lessons.Astra.GeoEight1.Sum
