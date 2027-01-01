import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Witness

open Shared

/-- It suffices to rule out proper divisors in the specified residue class. -/
private theorem test {m x : ℕ} (h : 0 < x ∧ x % m = 1 % m ∧ 1 < x)
    (d : ∀ a : Fin x, 1 < a.val → a.val % m = 1 % m → ¬ a.val ∣ x) : atom m x := by
  refine ⟨⟨h.1, h.2.1⟩, h.2.2, ?_⟩
  rintro ⟨a, b, ha, _, ha', hb', rfl⟩
  have lt : a < a * b := by simpa using Nat.mul_lt_mul_of_pos_left hb' ha.1
  exact d ⟨a,lt⟩ ha' ha.2 (dvd_mul_right _ _)

private theorem pair {m x a b : ℕ} (mul : a*b = x) (ha : atom m a) (hb : atom m b) :
    productOf m x {a,b} := by
  refine ⟨by simpa using mul, ?_⟩
  simpa using And.intro ha hb

private theorem give (a b c d : ℕ) {m n : ℕ}
    (hm : 0 < n ∧ n % m = 1 % m) (h₁ : a*b = n) (h₂ : c*d = n)
    (hne : ({a,b} : Multiset ℕ) ≠ {c,d})
    (ha : atom m a) (hb : atom m b) (hc : atom m c) (hd : atom m d) :
    member m n ∧ ∃ l t, productOf m n l ∧ productOf m n t ∧ l ≠ t :=
  ⟨hm, _, _, pair h₁ ha hb, pair h₂ hc hd, hne⟩

theorem witnesses (m n : ℕ)
    (h : (m,n) ∈ ([(3,100),(4,441),(5,336),(6,3025),(7,792),(8,1089)] : List (ℕ × ℕ))) :
    member m n ∧ ∃ l t, productOf m n l ∧ productOf m n t ∧ l ≠ t := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply give 4 25 10 10 <;> (first | decide | apply test <;> decide)
  · apply give 9 49 21 21 <;> (first | decide | apply test <;> decide)
  · apply give 6 56 16 21 <;> (first | decide | apply test <;> decide)
  · apply give 25 121 55 55 <;> (first | decide | apply test <;> decide)
  · apply give 8 99 22 36 <;> (first | decide | apply test <;> decide)
  · apply give 9 121 33 33 <;> (first | decide | apply test <;> decide)

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Witness
