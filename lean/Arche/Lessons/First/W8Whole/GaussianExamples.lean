import Arche.Lessons.First.W8Whole.GaussianTable

/-! # Factoring a Gaussian integer by its norm -/

namespace Arche.Lessons.First.W8Whole.GaussianExamples
open Arche.Gauss Zsqrtd GaussianTable

/-- The norm of a divisor divides the norm. -/
theorem norm_dvd {z w : G} (h : z ∣ w) : N z ∣ N w := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨N c, normMul _ _⟩

/-- The norm of a Gaussian prime is a prime number or the square of one. -/
theorem norm_cases {ρ : G} (h : Prime ρ) :
    (N ρ).Prime ∨ ∃ q : ℕ, q.Prime ∧ N ρ = q ^ 2 := by
  by_cases a : Axis ρ
  · obtain ⟨q, hq, -, e⟩ := (axes ρ a).mp h
    exact .inr ⟨q, hq, by rw [← norm_associated e, normCast]⟩
  · exact .inl ((offAxis a).mp h)

theorem norm_prod (s : Multiset G) : N s.prod = (s.map N).prod := by
  induction s using Multiset.induction with
  | empty => decide
  | cons a s ih => rw [Multiset.prod_cons, normMul, ih, Multiset.map_cons, Multiset.prod_cons]

/-- The number of the example, its norm, and what the norm says about the factors: in every
factorisation there are three Gaussian primes, with the norms `2`, `5` and `17`. -/
theorem factors (s : Multiset G) (hs : ∀ ρ ∈ s, Prime ρ) (a : Associated s.prod (11 + 7 * i)) :
    s.map N = {2, 5, 17} := by
  have n : (s.map N).prod = 170 := by
    rw [← norm_prod, norm_associated a]; decide
  have pr : ∀ m ∈ s.map N, m.Prime := by
    intro m hm
    have d : m ∣ 170 := n ▸ Multiset.dvd_prod hm
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hm
    refine (norm_cases (hs ρ hρ)).resolve_right ?_
    rintro ⟨q, hq, e⟩
    rw [e] at d
    have : q ≤ 13 := by nlinarith [Nat.le_of_dvd (by norm_num) d]
    have := hq.two_le
    interval_cases q <;> revert d <;> decide
  refine Multiset.rel_eq.mp ((UniqueFactorizationMonoid.factors_unique
    (fun m hm => (pr m hm)) (g := {2, 5, 17}) ?_ ?_).mono fun x _ y _ h => associated_iff_eq.mp h)
  · intro m hm
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_five, (by norm_num : Nat.Prime 17)]
  · rw [n]; exact Associated.refl _

/-- nt.whole.eg-gaussian-factor. -/
theorem gaussian_factor :
    -- the norm and the norms of the factors
    (N (11 + 7 * i) = 11 ^ 2 + 7 ^ 2 ∧ 11 ^ 2 + 7 ^ 2 = 2 * 5 * 17 ∧
      (∀ ρ : G, Prime ρ → ρ ∣ 11 + 7 * i → N ρ ∣ 170) ∧
      ∀ s : Multiset G, (∀ ρ ∈ s, Prime ρ) → Associated s.prod (11 + 7 * i) →
        s.map N = {2, 5, 17}) ∧
    -- over `2`
    ((∀ ρ : G, Prime ρ → N ρ = 2 → Associated ρ (1 + i)) ∧
      (11 + 7 * Complex.I) / (1 + Complex.I) = (11 + 7 * Complex.I) * (1 - Complex.I) / 2 ∧
      (11 + 7 * Complex.I) * (1 - Complex.I) / 2 = 9 - 2 * Complex.I ∧
      (11 + 7 * i : G) = (1 + i) * (9 - 2 * i)) ∧
    -- over `5`
    ((∀ ρ : G, Prime ρ → N ρ = 5 → Associated ρ (2 + i) ∨ Associated ρ (2 - i)) ∧
      (9 - 2 * Complex.I) / (2 + Complex.I) = (16 - 13 * Complex.I) / 5 ∧
      ¬ (2 + i : G) ∣ 9 - 2 * i ∧
      (9 - 2 * Complex.I) / (2 - Complex.I) = (20 + 5 * Complex.I) / 5 ∧
      (20 + 5 * Complex.I) / 5 = 4 + Complex.I ∧
      (9 - 2 * i : G) = (2 - i) * (4 + i)) ∧
    -- the result
    (N (4 + i) = 17 ∧ Prime (1 + i : G) ∧ Prime (2 - i : G) ∧ Prime (4 + i : G) ∧
      (11 + 7 * i : G) = (1 + i) * (2 - i) * (4 + i)) ∧
    -- an integer
    ((90 : ℕ) = 2 * 3 ^ 2 * 5 ∧
      (90 : G) = -i * (1 + i) ^ 2 * 3 ^ 2 * ((2 + i) * (2 - i)) ∧
      IsUnit (-i) ∧ Prime (3 : G) ∧ Prime (2 + i : G)) := by
  have p2i : Prime (2 + i : G) := normPrime (by decide)
  have p2i' : Prime (2 - i : G) := normPrime (by decide)
  have dvd (ρ : G) : ρ ∣ (N ρ : G) := by rw [conjugate]; exact dvd_mul_right _ _
  have I2 := Complex.I_sq
  have c1 : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have c2 : (2 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have c3 : (2 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  refine ⟨⟨by decide, by norm_num, fun ρ _ d => ?_, factors⟩, ⟨fun ρ hρ n => ?_, ?_, ?_, by decide⟩,
    ⟨fun ρ hρ n => ?_, ?_, ?_, ?_, by ring, by decide⟩,
    ⟨by decide, step3.2.2.2, p2i', normPrime (by rw [show N (4 + i) = 17 by decide]; norm_num),
      by decide⟩, by norm_num, by decide, unit.mp (by decide),
      by exact_mod_cast step1 Nat.prime_three rfl, p2i⟩
  · exact (norm_dvd d).trans (by decide)
  · have d := dvd ρ
    rw [n, show ((2 : ℕ) : G) = (1 + i) * (1 - i) by decide] at d
    have q : Prime (1 - i : G) := normPrime (by decide)
    rcases hρ.dvd_or_dvd d with d | d
    · exact hρ.associated_of_dvd step3.2.2.2 d
    · exact (hρ.associated_of_dvd q d).trans ((associated_iff _ _).mpr (by decide))
  · rw [div_eq_div_iff c1 two_ne_zero]; linear_combination (11 + 7 * Complex.I) * I2
  · linear_combination (-7 / 2) * I2
  · have d := dvd ρ
    rw [n] at d
    simpa [show star (2 + i : G) = 2 - i by decide] using
      primes_over (by norm_num : Nat.Prime 5) rfl p2i (by decide) hρ d
  · rw [div_eq_div_iff c2 (by norm_num)]; linear_combination 13 * I2
  · -- the quotient `(16 - 13 i) / 5` is not a Gaussian integer
    rintro ⟨c, hc⟩
    have : (5 : G) * c = 16 - 13 * i := by
      rw [show (5 : G) = (2 - i) * (2 + i) by decide, mul_assoc, ← hc]; decide
    have := congrArg Zsqrtd.re this
    simp [i] at this
    omega
  · rw [div_eq_div_iff c3 (by norm_num)]; linear_combination 5 * I2

end Arche.Lessons.First.W8Whole.GaussianExamples
