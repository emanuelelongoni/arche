import Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Shared

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.EvenRoot

open Polynomial IntermediateField Arche.Lessons.Next.N1Factoring.Capelli

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

open Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Shared

/-- The selected constant coefficient x is itself a witness, for either sign of β. -/
theorem even_root {a : K} {β : E} (ha : ¬ ∃ u : K, a = u ^ 2)
    (hβ : β ^ 2 = algebraMap K E a) :
    (∀ x y : K, (β = (algebraMap K E x + algebraMap K E y * β) ^ 2 ∨
        -β = (algebraMap K E x + algebraMap K E y * β) ^ 2) → a = -4 * x ^ 4) ∧
    (∀ c : K⟮β⟯, AdjoinSimple.gen K β = -4 * c ^ 4 → ∃ x : K, a = -4 * x ^ 4) := by
  obtain ⟨hr, b, hb⟩ := root_basis (by decide : 2 ≠ 0) (prime_exponent Nat.prime_two ha) hβ
  constructor
  · intro x y he
    obtain ⟨ε, hε, eq⟩ : ∃ ε : K, ε ^ 2 = 1 ∧ algebraMap K E ε * β =
        (algebraMap K E x + algebraMap K E y * β) ^ 2 := by
      rcases he with h | h
      · exact ⟨1, by simp, by simpa using h⟩
      · exact ⟨-1, by simp, by simpa using h⟩
    have rel : (x ^ 2 + a * y ^ 2) • b 0 + (2 * x * y - ε) • b 1 = 0 := by
      rw [hb, hb]
      apply Subtype.ext
      simp [Algebra.smul_def]
      rw [map_ofNat]
      linear_combination -eq - (algebraMap K E y) ^ 2 * hβ
    have ind := Fintype.linearIndependent_iff.mp b.linearIndependent
      ![x ^ 2 + a * y ^ 2, 2 * x * y - ε] (by simpa [Fin.sum_univ_two] using rel)
    have h0 : x ^ 2 + a * y ^ 2 = 0 := by simpa using ind 0
    have h1 : 2 * x * y - ε = 0 := by simpa using ind 1
    have h2 : 4 * x ^ 2 * y ^ 2 = 1 := by linear_combination (2 * x * y + ε) * h1 + hε
    linear_combination 4 * x ^ 2 * h0 - a * h2
  · intro c hc
    by_contra h
    refine no_square b hb hr h (ε := -1) (by simp) ⟨2 * c ^ 2, ?_⟩
    rw [map_neg, map_one]
    linear_combination -hc

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.EvenRoot
