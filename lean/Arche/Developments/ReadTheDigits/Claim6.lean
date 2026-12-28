import Arche.Lessons.Next.N1Factoring.Values

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.factoring.prime-digits.read-the-digits`: the finite
search for the factors of `X⁴ - X² + 1`.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- The integer polynomials `g` of degree at most `2` with `g(0) = 1` and with values `1` or `-1` at
`-1` and at `1`. -/
def Candidates : Set ℤ[X] :=
  {g | g.natDegree ≤ 2 ∧ g.eval 0 = 1 ∧ (g.eval (-1) = 1 ∨ g.eval (-1) = -1) ∧
    (g.eval 1 = 1 ∨ g.eval 1 = -1)}

/-- Two polynomials of degree at most `2` with the same values at `-1`, `0` and `1` are equal. -/
theorem eq_of_three {g h : ℤ[X]} (hg : g.natDegree ≤ 2) (hh : h.natDegree ≤ 2)
    (h1 : g.eval (-1) = h.eval (-1)) (h2 : g.eval 0 = h.eval 0) (h3 : g.eval 1 = h.eval 1) :
    g = h := by
  refine eq_of_natDegree_lt_card_of_eval_eq' g h {-1, 0, 1} ?_ ?_
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · rw [show ({-1, 0, 1} : Finset ℤ).card = 3 by decide]
    omega

/-- There are exactly four candidates. -/
theorem candidates_eq :
    Candidates = {1, -X ^ 2 - X + 1, -X ^ 2 + X + 1, -2 * X ^ 2 + 1} := by
  have d1 : (-X ^ 2 - X + 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  have d2 : (-X ^ 2 + X + 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  have d3 : (-2 * X ^ 2 + 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  ext g
  simp only [Candidates, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, h0, h1 | h1, h2 | h2⟩
    · exact .inl (eq_of_three d (by simp) (by simp [h1]) (by simp [h0]) (by simp [h2]))
    · exact .inr (.inl (eq_of_three d d1 (by simp [h1]) (by simp [h0]) (by simp [h2])))
    · exact .inr (.inr (.inl (eq_of_three d d2 (by simp [h1]) (by simp [h0]) (by simp [h2]))))
    · exact .inr (.inr (.inr (eq_of_three d d3 (by simp [h1]) (by simp [h0]) (by simp [h2]))))
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · exact ⟨d1, by simp, by simp, by simp⟩
    · exact ⟨d2, by simp, by simp, by simp⟩
    · exact ⟨d3, by simp, by simp, by simp⟩

/-- A divisor of `f` has at each place a value that divides that of `f`. -/
theorem not_dvd {f g : ℤ[X]} (i : ℤ) (h : ¬ g.eval i ∣ f.eval i) : ¬ g ∣ f := by
  rintro ⟨q, rfl⟩
  exact h ⟨q.eval i, eval_mul⟩

/-- The claim `m6`: `f = X⁴ - X² + 1` has the value `1` at `-1`, `0` and `1`; there are exactly four
candidates `g` with `g(0) = 1`, and they are the polynomials that the claim lists; every divisor of
`f` of degree at most `2` is a candidate or the negative of one; the last three candidates do not
divide `f`; and `f` is irreducible in `ℤ[X]`. The two equations at the end are the divisions with
remainder in the text: the remainders are `2 - 2X` and `2X + 2`. -/
theorem certificate :
    ((X ^ 4 - X ^ 2 + 1 : ℤ[X]).eval (-1) = 1 ∧ (X ^ 4 - X ^ 2 + 1 : ℤ[X]).eval 0 = 1 ∧
      (X ^ 4 - X ^ 2 + 1 : ℤ[X]).eval 1 = 1) ∧
    (Candidates = {1, -X ^ 2 - X + 1, -X ^ 2 + X + 1, -2 * X ^ 2 + 1} ∧ Candidates.ncard = 4) ∧
    (∀ g : ℤ[X], g ∣ X ^ 4 - X ^ 2 + 1 → g.natDegree ≤ 2 → g ∈ Candidates ∨ -g ∈ Candidates) ∧
    (¬ (-X ^ 2 - X + 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 + 1 ∧
      ¬ (-X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 + 1 ∧
      ¬ (-2 * X ^ 2 + 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 + 1) ∧
    Irreducible (X ^ 4 - X ^ 2 + 1 : ℤ[X]) ∧
    (X ^ 4 - X ^ 2 + 1 : ℤ[X]) = (X ^ 2 + X - 1) * (X ^ 2 - X + 1) + (2 - 2 * X) ∧
    (X ^ 4 - X ^ 2 + 1 : ℤ[X]) = (X ^ 2 - X - 1) * (X ^ 2 + X + 1) + (2 * X + 2) := by
  have n1 : ¬ (-X ^ 2 - X + 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 + 1 := not_dvd 2 (by norm_num)
  have n2 : ¬ (-X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 + 1 := not_dvd 3 (by norm_num)
  have n3 : ¬ (-2 * X ^ 2 + 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 + 1 := not_dvd 2 (by norm_num)
  have cand : ∀ g : ℤ[X], g ∣ X ^ 4 - X ^ 2 + 1 → g.natDegree ≤ 2 →
      g ∈ Candidates ∨ -g ∈ Candidates := by
    rintro g ⟨h, e⟩ d
    have unit (i : ℤ) (hi : (X ^ 4 - X ^ 2 + 1 : ℤ[X]).eval i = 1) :
        g.eval i = 1 ∨ g.eval i = -1 := by
      rw [e, eval_mul] at hi
      exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hi)
    have u1 := unit (-1) (by simp)
    have u2 := unit 0 (by simp)
    have u3 := unit 1 (by simp)
    simp only [Candidates, Set.mem_ofPred_eq, natDegree_neg, eval_neg]
    omega
  refine ⟨by simp, ⟨candidates_eq, ?_⟩, cand, ⟨n1, n2, n3⟩, ?_, by ring, by ring⟩
  · have ne {g h : ℤ[X]} (i : ℤ) (H : g.eval i ≠ h.eval i) : g ≠ h := fun e => H (e ▸ rfl)
    rw [candidates_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact ne 1 (by simp)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne 1 (by simp), ne (-1) (by simp)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne 1 (by simp), ne (-1) (by simp), ne 1 (by simp)⟩
  · have deg : (X ^ 4 - X ^ 2 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
    have small : ∀ g : ℤ[X], g ∣ X ^ 4 - X ^ 2 + 1 → g.natDegree ≤ 2 → IsUnit g := by
      intro g hg d
      have key : ∀ q : ℤ[X], q ∣ X ^ 4 - X ^ 2 + 1 → q ∈ Candidates → IsUnit q := by
        intro q hq hc
        rw [candidates_eq] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact isUnit_one
        · exact absurd hq n1
        · exact absurd hq n2
        · exact absurd hq n3
      rcases cand g hg d with h | h
      · exact key g hg h
      · exact IsUnit.neg_iff g |>.1 (key (-g) ((neg_dvd).2 hg) h)
    refine ⟨fun u => ?_, fun g h e => ?_⟩
    · have := natDegree_eq_zero_of_isUnit u
      omega
    · have nz : g * h ≠ 0 := by
        rw [← e]
        rintro h0
        rw [h0] at deg
        simp at deg
      have sum := natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
      rw [← e, deg] at sum
      by_cases d : g.natDegree ≤ 2
      · exact .inl (small g ⟨h, e⟩ d)
      · exact .inr (small h ⟨g, by rw [e, mul_comm]⟩ (by omega))

end Arche.Developments.ReadTheDigits.Claim6
