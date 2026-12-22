import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Basic

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check02
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def C (n a : ℤ) : Set ℤ := {x | n ∣ x - a}
def three (d n : ℤ) : Prop :=
  (∀ a : ℤ, d ∣ a → C n a = C n 0 ∨ C n a = C n d ∨ C n a = C n (2*d)) ∧
  C n 0 ≠ C n d ∧ C n 0 ≠ C n (2*d) ∧ C n d ≠ C n (2*d)

lemma same (n a b : ℤ) : C n a = C n b ↔ n ∣ a-b := by
  constructor
  · intro h
    have ha : a ∈ C n a := by simp [C]
    rw [h] at ha
    exact ha
  · intro h
    ext x
    change n ∣ x-a ↔ n ∣ x-b
    rw [show x-b = x-a+(a-b) by omega]
    constructor
    · exact fun ha => Int.dvd_add ha h
    · intro hb
      simpa using Int.dvd_sub hb h

theorem certificate :
    (∀ x : ℤ, (∃ a b : ℤ, x = 4*a+6*b) ↔ 2 ∣ x) ∧
    C 2 0 ≠ Set.univ ∧ C 2 0 ≠ C 10 0 ∧ C 2 0 ≠ C 24 0 ∧
    (∀ x : ℤ, 4 ∣ x ∧ 6 ∣ x ↔ 12 ∣ x) ∧
    C 12 0 ≠ C 24 0 ∧ C 12 0 ≠ C 2 0 ∧ C 12 0 ≠ C 6 0 ∧
    three 2 6 ∧ three 4 12 ∧ (3 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 6 ∧ (3 : ℕ) ≠ 12 ∧
    (∀ a b, C 12 a = C 12 b → C 6 a = C 6 b) ∧
    C 6 8 = C 6 2 ∧ C 6 8 ≠ C 6 4 ∧ C 6 8 ≠ C 6 0 ∧ C 6 8 ≠ C 12 8 := by
  constructor
  · intro x
    constructor
    · rintro ⟨a,b,rfl⟩
      omega
    · rintro ⟨k,rfl⟩
      exact ⟨-k,k,by omega⟩
  have diff (n m a b x : ℤ) (h : ¬ (n ∣ x-a ↔ m ∣ x-b)) : C n a ≠ C m b :=
    fun e => h (Set.ext_iff.mp e x)
  refine ⟨fun e => ?_, diff _ _ _ _ 2 (by decide), diff _ _ _ _ 2 (by decide),
    by omega, diff _ _ _ _ 12 (by decide), diff _ _ _ _ 2 (by decide),
    diff _ _ _ _ 6 (by decide), ?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_,
    diff _ _ _ _ 2 (by decide)⟩
  · have h : (1 : ℤ) ∈ C 2 0 := e.symm ▸ Set.mem_univ _
    exact (by decide : ¬ (2 : ℤ) ∣ 1-0) h
  all_goals simp only [three, same, ne_eq]
  · exact ⟨by intro a ha; omega, by decide, by decide, by decide⟩
  · exact ⟨by intro a ha; omega, by decide, by decide, by decide⟩
  · intro a b h; omega
  all_goals decide
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check02
