import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Nine

abbrev R := ZMod 3
abbrev Pair := R × R

def carry (x y : R) : R := if 3 ≤ x.val + y.val then 1 else 0
def product (k : R) (u v : Pair) : Pair :=
  (u.1 + v.1 + k * carry u.2 v.2, u.2 + v.2)
def inverse (k : R) (u : Pair) : Pair := (-u.1 - k * carry (-u.2) u.2, -u.2)

def G (_k : R) := Pair

set_option maxHeartbeats 1500000 in
private theorem assoc : ∀ k : R, ∀ u v w : Pair,
    product k (product k u v) w = product k u (product k v w) := by decide +kernel

instance (k : R) : Group (G k) where
  mul := product k
  one := ((0, 0) : Pair)
  inv := inverse k
  mul_assoc := assoc k
  one_mul := (show ∀ l : R, ∀ p : Pair, product l (0, 0) p = p by decide) k
  mul_one := (show ∀ l : R, ∀ p : Pair, product l p (0, 0) = p by decide) k
  inv_mul_cancel := (show ∀ l : R, ∀ p : Pair, product l (inverse l p) p = (0, 0) by decide) k

def pt (k a x : R) : G k := ((a, x) : Pair)
def proj {k : R} (u : G k) : R := (show Pair from u).2

instance (k : R) : DecidableEq (G k) := inferInstanceAs (DecidableEq Pair)

theorem cube : ∀ k a : R, pt k a 1 ^ 3 = pt k k 0 := by decide

private theorem cyclic (k : R) (hk : k ≠ 0) : IsCyclic (G k) := by
  have generated : ∀ l : R, l ≠ 0 → ∀ a x : R, ∃ i : Fin 9, pt l 0 1 ^ i.val = pt l a x := by
    decide +kernel
  refine ⟨pt k 0 1, ?_⟩
  rintro ⟨a, x⟩
  obtain ⟨i, hi⟩ := generated k hk a x
  exact ⟨(i.val : ℤ), (zpow_natCast (pt k 0 1) i.val).trans hi⟩

/-- An equivalence fixes the kernel pointwise and induces the identity on the quotient. -/
def equivalent (i j : R) : Prop :=
  ∃ e : G i ≃* G j, (∀ a, e (pt i a 0) = pt j a 0) ∧ (∀ u, proj (e u) = proj u)

theorem certificate :
    (∀ k a : R, pt k a 1 ^ 3 = pt k k 0) ∧
    (∀ k : R, Nat.card (G k) = 9) ∧ IsCyclic (G 1) ∧ IsCyclic (G 2) ∧
    ∀ i j : R, i ≠ j → ¬ equivalent i j := by
  refine ⟨cube, ?_, cyclic 1 (by decide), cyclic 2 (by decide), ?_⟩
  · intro k
    change Nat.card (ZMod 3 × ZMod 3) = 9
    rw [Nat.card_prod, Nat.card_zmod]
  · rintro i j h ⟨e, he, hp⟩
    have hu : ∃ a : R, e (pt i 0 1) = pt j a 1 := by
      exact ⟨(show Pair from e (pt i 0 1)).1, Prod.ext rfl (hp _)⟩
    obtain ⟨a, ha⟩ := hu
    have hh := map_pow e (pt i 0 1) 3
    rw [cube, he, ha, cube] at hh
    exact h (congrArg (fun p : Pair => p.1) hh)

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Nine
