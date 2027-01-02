import Arche.Lessons.Probabilistic.Incidences

/-! Two consequences of the theorem of Szemerédi and Trotter, in the form in which
`x.geo.incidence.rich-lines` and `geo.incidence.sums-products` use it. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.SharedC

open Arche.Lessons.Probabilistic.Incidences

/-- The points of `P` on `ℓ`. -/
def on (P : Finset Point) (ℓ : Set Point) : Finset Point := P.filter (· ∈ ℓ)

/-- If each line contains at least `k` of the points, there are at least `k m` incidences. -/
lemma many_incidences (P : Finset Point) (L : Finset (Set Point)) (k : ℕ)
    (h : ∀ ℓ ∈ L, k ≤ (on P ℓ).card) : k * L.card ≤ (inc P L).card := by
  have e : (inc P L).card = ∑ ℓ ∈ L, (on P ℓ).card := by
    simp only [inc, on, card_filter]
    exact sum_product_right _ _ _
  rw [e, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ h

/-- `(k - 1) m ≤ 4 (m n)^(2/3) + 4 n`, so one of the two terms on the right is at least
`(k - 1) m / 2`. The first case is written without fractional powers. -/
lemma one_term_large (P : Finset Point) (L : Finset (Set Point)) (hL : ∀ ℓ ∈ L, IsLine ℓ) (k : ℕ)
    (hP : 1 ≤ P.card) (h1 : 1 ≤ L.card) (h : ∀ ℓ ∈ L, k ≤ (on P ℓ).card) :
    ((k : ℝ) - 1) * L.card / 2 ≤ 4 * P.card ∨
      ((k : ℝ) - 1) * L.card / 2 ≤ 4 * ((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ) := by
  have a := incidences.1 P L hL hP h1
  have b : (k : ℝ) * L.card ≤ (inc P L).card := by exact_mod_cast many_incidences P L k h
  by_contra! c
  linarith [c.1, c.2]

/-- The cube of the power `2/3`. -/
lemma cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast x 2]
  norm_num

end Arche.Lessons.Next.N10Incidence.SharedC
