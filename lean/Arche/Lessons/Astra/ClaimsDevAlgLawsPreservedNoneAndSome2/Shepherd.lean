import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAlgLawsPreservedNoneAndSome2.Shepherd

def cap (k n : ℕ) : Fin (k+1) := ⟨min n k, Nat.lt_succ_of_le (min_le_right _ _)⟩
def plus {k : ℕ} (x y : Fin (k+1)) := cap k (x.val + y.val)

theorem certificate (k : ℕ) (hk : 1 ≤ k) :
    (∀ x y : Fin (k+1), plus x y = plus y x) ∧
    (∀ x y z : Fin (k+1), plus (plus x y) z = plus x (plus y z)) ∧
    (∀ x : Fin (k+1), plus 0 x = x ∧ plus x 0 = x) ∧
    cap k 0 = 0 ∧
    (∀ m n, cap k (m+n) = plus (cap k m) (cap k n)) ∧
    Function.Surjective (cap k) ∧
    (∀ x y : Fin (k+1), plus x (Fin.last k) = plus y (Fin.last k)) ∧
    ¬ (∀ x y z : Fin (k+1), plus x z = plus y z → x = y) := by
  have full (x : Fin (k+1)) : plus x (Fin.last k) = Fin.last k := by
    apply Fin.ext
    simp [plus,cap]
  refine ⟨?_,?_,?_,?_,?_,?_,fun x y => (full x).trans (full y).symm,?_⟩
  · intro x y
    simp [plus,add_comm]
  · intro x y z
    apply Fin.ext
    simp only [plus,cap]
    omega
  · intro x
    constructor <;> apply Fin.ext <;> simp [plus,cap] <;> omega
  · exact Fin.ext (by simp [cap])
  · intro m n
    apply Fin.ext
    simp only [plus,cap]
    omega
  · intro x
    exact ⟨x.val, Fin.ext (min_eq_left (Nat.le_of_lt_succ x.isLt))⟩
  · intro h
    have e := congrArg Fin.val (h 0 (Fin.last k) (Fin.last k)
      ((full 0).trans (full _).symm))
    simp at e
    omega

end Arche.Lessons.Astra.ClaimsDevAlgLawsPreservedNoneAndSome2.Shepherd
