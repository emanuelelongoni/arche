import Mathlib.Data.Set.Basic

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check09

def R (a b : ℕ) := (a = 0 ↔ b = 0)
def compatible (r : ℕ → ℕ → Prop) :=
  ∀ a b c d, r a b → r c d → r (a+c) (b+d)

theorem certificate :
    compatible R ∧ {x | R x 0} = {0} ∧
    (∀ a : ℕ, {x | R x 1} ≠ {a+0}) ∧ (¬ ∃ c : ℕ, c+1 = 0) ∧
    compatible Eq ∧ {x : ℕ | x = 0} = {0} ∧ R ≠ Eq := by
  refine ⟨?_, by ext x; change (x = 0 ↔ (0 : ℕ) = 0) ↔ x = 0; simp, ?_, by simp, ?_, rfl, ?_⟩
  · intro a b c d h k
    simp only [R, Nat.add_eq_zero_iff] at *
    exact and_congr h k
  · intro a h
    have e (x : ℕ) (hx : x ≠ 0) : x = a + 0 := by
      change x ∈ ({a+0} : Set ℕ)
      rw [← h]
      show R x 1
      simp [R, hx]
    have := (e 1 (by decide)).trans (e 2 (by decide)).symm
    contradiction
  · rintro a _ b _ rfl rfl
    rfl
  · intro h
    have e : R 1 2 := by simp [R]
    rw [h] at e
    contradiction

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check09
