import Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Elements
open Arche.Lessons.Linear.AffineLineSubgroups SemidirectProduct Multiplicative
open Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def u : (ZMod 5)ˣ := ⟨2,3,by decide,by decide⟩

def ord (c : (ZMod 5)ˣ) (k : ZMod 5) : ℕ :=
  if c = 1 then if k = 0 then 1 else 5 else if c.val = 4 then 2 else 4

def coords : (ZMod 5)ˣ × ZMod 5 ≃ G 5 where
  toFun z := f z.1 z.2
  invFun g := (g.right, g.left.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl

lemma translation (k : ZMod 5) (n : ℕ) : tr k ^ n = tr (n • k) := by
  unfold tr
  rw [← map_pow, ← ofAdd_nsmul]

lemma orders (c : (ZMod 5)ˣ) (k : ZMod 5) : orderOf (f c k) = ord c k := by
  unfold ord
  by_cases hc : c = 1
  · subst c
    rw [ite_eq_left rfl]
    change orderOf (tr k) = _
    split
    · rename_i h
      subst k
      exact orderOf_one
    · rename_i h
      apply orderOf_eq_prime
      · rw [translation, nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
        rfl
      · intro e
        exact h (congrArg (fun g : G 5 => g.left.toAdd) e)
  rw [ite_eq_right hc, (point c k hc).2.2]
  split
  · rename_i h
    apply orderOf_eq_prime _ hc
    exact (show ∀ a : (ZMod 5)ˣ, a.val = 4 → a^2 = 1 by decide) c h
  · rename_i h
    apply orderOf_eq_of_pow_and_pow_div_prime ((show ∀ a : (ZMod 5)ˣ, a^4 = 1 by decide) c)
    intro p hp hd
    have e : p = 2 := by
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      interval_cases p <;> first | rfl | contradiction
    subst p
    exact (show ∀ a : (ZMod 5)ˣ, a ≠ 1 → a.val ≠ 4 → a^2 ≠ 1 by decide) c hc h

lemma counts (n : ℕ) :
    Nat.card {g : G 5 // orderOf g = n} =
      Fintype.card {z : (ZMod 5)ˣ × ZMod 5 // ord z.1 z.2 = n} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact (coords.subtypeEquiv (fun z => by change _ ↔ orderOf (f z.1 z.2) = n; rw [orders])).symm

def Claim : Prop :=
  Function.Bijective (fun z : (ZMod 5)ˣ × ZMod 5 => f z.1 z.2) ∧
  (∀ c : (ZMod 5)ˣ, c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4) ∧
  u.val = 2 ∧ (u^2).val = 4 ∧ (u^3).val = 3 ∧ u^4 = 1 ∧
  (∀ c : (ZMod 5)ˣ, ∃ j : Fin 4, c = u^j.val) ∧
  (∀ k : ZMod 5, ∀ j : ℕ, f (u^j) k = tr 1 ^ k.val * (inr u : G 5)^j) ∧
  (∀ k : ZMod 5, ∀ n : ℕ, tr k ^ n = tr (n • k)) ∧
  (∀ c : (ZMod 5)ˣ, ∀ k, orderOf (f c k) = ord c k) ∧
  Nat.card {g : G 5 // orderOf g = 1} = 1 ∧
  Nat.card {g : G 5 // orderOf g = 2} = 5 ∧
  Nat.card {g : G 5 // orderOf g = 4} = 10 ∧
  Nat.card {g : G 5 // orderOf g = 5} = 4

theorem certificate : Claim := by
  refine ⟨coords.bijective, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, translation, orders, ?_, ?_, ?_, ?_⟩
  · intro k j
    rw [translation, nsmul_one, ZMod.natCast_zmod_val, ← map_pow]
    exact (inl_left_mul_inr_right (f (u^j) k)).symm
  all_goals rw [counts]; decide

end
end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Elements
