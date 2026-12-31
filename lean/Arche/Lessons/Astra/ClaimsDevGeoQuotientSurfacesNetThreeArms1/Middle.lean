import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Middle

lemma balance {k : ℕ} (N : ℕ) (n : Fin k → ℕ) (e : Fin k → ℝ)
    (hN : 1 ≤ N) (hn : ∀ i, 2 ≤ n i)
    (poles : (∑ i, 1 / (n i : ℝ)) = (k : ℝ) - 2 + 2 / N)
    (d : ℝ) (hd : d = ∑ i, e i * N / (n i : ℝ)) :
    (∑ i, (d/2 - (d - 2*e i)/(2*(n i : ℝ)))) = d := by
  have nz : (N : ℝ) ≠ 0 := by positivity
  have step (i : Fin k) : d/2 - (d - 2*e i)/(2*(n i : ℝ)) =
      d/2 - d/2 * (1/(n i : ℝ)) + (e i * N / (n i : ℝ))/N := by
    have := hn i
    field_simp
    ring
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, poles, ← Finset.sum_div, ← hd, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem certificate (N : ℕ) (n : Fin 3 → ℕ) (e : Fin 3 → ℝ)
    (hN : 1 ≤ N) (hn : ∀ i, 2 ≤ n i)
    (poles : (∑ i, 1 / (n i : ℝ)) = 1 + 2 / N)
    (d : ℝ) (hd : d = ∑ i, e i * N / (n i : ℝ)) :
    (∑ i, (d/2 - (d - 2*e i)/(2*(n i : ℝ)))) = d :=
  balance N n e hN hn (by rw [poles]; norm_num) d hd

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Middle
