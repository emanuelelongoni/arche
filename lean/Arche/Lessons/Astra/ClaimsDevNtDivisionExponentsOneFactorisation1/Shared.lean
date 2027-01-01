import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

def member (m x : ℕ) : Prop := 0 < x ∧ x % m = 1 % m

def atom (m x : ℕ) : Prop := member m x ∧ 1 < x ∧
  ¬ ∃ a b : ℕ, member m a ∧ member m b ∧ 1 < a ∧ 1 < b ∧ a*b=x

def productOf (m x : ℕ) (l : Multiset ℕ) : Prop :=
  l.prod=x ∧ ∀ a ∈ l, atom m a

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared
