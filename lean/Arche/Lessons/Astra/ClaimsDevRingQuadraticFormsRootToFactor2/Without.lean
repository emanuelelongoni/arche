import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Without

def root (p : ℤ) := ∃ a : ℤ, p ∣ a^2 + 5
def form (p : ℤ) := ∃ x y : ℤ, p = x^2 + 5*y^2
def qualifies (p : ℤ) := root p ∧ ¬ form p

lemma small (p : ℤ) (h : p = 3 ∨ p = 7 ∨ p = 23) : ¬ form p := by
  rintro ⟨x,y,e⟩
  have m : p ≤ 23 := by omega
  have low : -2 ≤ y := by by_contra! k; nlinarith [sq_nonneg x]
  have high : y ≤ 2 := by by_contra! k; nlinarith [sq_nonneg x]
  have nx : -4 ≤ x := by by_contra! k; nlinarith [sq_nonneg y]
  have px : x ≤ 4 := by by_contra! k; nlinarith [sq_nonneg y]
  interval_cases y <;> interval_cases x <;> norm_num at e <;> omega

theorem root_without_form :
    (qualifies 3 ∧ qualifies 7 ∧ ¬ qualifies 11 ∧ qualifies 23 ∧ ¬ qualifies 29 ∧ ¬ qualifies 41) ∧
    ((1:ℤ)^2 + 5 = 6 ∧ (3:ℤ) ∣ 6 ∧ (3:ℤ)^2 + 5 = 14 ∧ (7:ℤ) ∣ 14 ∧
      (8:ℤ)^2 + 5 = 69 ∧ (23:ℤ) ∣ 69) ∧
    (¬ form 3 ∧ ¬ form 7 ∧ ¬ form 23) ∧
    (∀ x : ℤ, x^2 ≠ 7-5 ∧ x^2 ≠ 23-5 ∧ x^2 ≠ 23-20) ∧
    ((-5 : ZMod 11) = 6 ∧ (∀ a : ZMod 11, a^2 ≠ 6) ∧ ¬ root 11) ∧
    ((29:ℤ) = 3^2 + 5*2^2 ∧ (41:ℤ) = 6^2 + 5*1^2) ∧
    (Nat.Prime 3 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 41) := by
  have a := small 3 (by decide)
  have b := small 7 (by decide)
  have c := small 23 (by decide)
  have n : ∀ a : ZMod 11, a^2 ≠ 6 := by decide
  have f : ¬ root 11 := by
    rintro ⟨x,h⟩
    have e : ((x^2+5 : ℤ) : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at e
    exact n x ((eq_neg_of_add_eq_zero_left e).trans (by decide))
  refine ⟨⟨⟨⟨1,by decide⟩,a⟩,⟨⟨3,by decide⟩,b⟩,fun h => f h.1,⟨⟨8,by decide⟩,c⟩,
    fun h => h.2 ⟨3,2,rfl⟩,fun h => h.2 ⟨6,1,rfl⟩⟩,by decide,⟨a,b,c⟩,?_,
    ⟨by decide,n,f⟩,by decide,by decide⟩
  intro x
  exact ⟨fun e => b ⟨x,1,by linarith⟩,fun e => c ⟨x,1,by linarith⟩,
    fun e => c ⟨x,2,by linarith⟩⟩
end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Without
