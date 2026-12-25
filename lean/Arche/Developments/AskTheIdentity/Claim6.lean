import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in the answer to
"What the pairs of integers see". `Pairs` is the group of all pairs of integers with addition entry by entry,
written as a product, and `pair m n` is the pair `(m, n)` in it. `Set.BijOn F univ S` says that `F` matches
everything one to one with `S`.
-/

/-- The group of pairs of integers. -/
abbrev Pairs : Type := Multiplicative (ℤ × ℤ)

/-- The pair `(m, n)`. -/
def pair (m n : ℤ) : Pairs := Multiplicative.ofAdd (m, n)

theorem pair_mul (m n k l : ℤ) : pair m n * pair k l = pair (m + k) (n + l) := rfl

/-- `(m, n)` is made from `(1, 0)` and `(0, 1)`. -/
theorem pair_eq (m n : ℤ) : pair m n = pair 1 0 ^ m * pair 0 1 ^ n := by
  apply Multiplicative.toAdd.injective
  change (m, n) = m • ((1, 0) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ)
  simp

/-- If `ab = ba`, then `(m, n) ↦ a^m b^n` is a homomorphism. -/
def powers {G : Type*} [Group G] {a b : G} (h : Commute a b) : Pairs →* G where
  toFun p := a ^ p.toAdd.1 * b ^ p.toAdd.2
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    exact ((h.zpow_zpow _ _).symm.mul_mul_mul_comm _ _).symm

/-- `f(1, 0)` and `f(0, 1)` decide `f`. -/
theorem formula {G : Type*} [Group G] (f : Pairs →* G) (m n : ℤ) :
    f (pair m n) = f (pair 1 0) ^ m * f (pair 0 1) ^ n := by
  rw [← map_zpow, ← map_zpow, ← map_mul, ← pair_eq]

/-- The homomorphisms from the pairs of integers match the commuting pairs. -/
theorem matching (G : Type*) [Group G] :
    Set.BijOn (fun f : Pairs →* G => (f (pair 1 0), f (pair 0 1))) Set.univ
      {p | p.1 * p.2 = p.2 * p.1} := by
  refine ⟨fun f _ => ?_, fun f _ g _ h => ?_, ?_⟩
  · change f _ * f _ = f _ * f _
    rw [← map_mul, ← map_mul]
    rfl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine MonoidHom.ext fun p => ?_
    change f (pair p.toAdd.1 p.toAdd.2) = g (pair p.toAdd.1 p.toAdd.2)
    rw [formula f, h1, h2]
    exact (formula g _ _).symm
  · rintro ⟨a, b⟩ h
    refine ⟨powers h, trivial, Prod.ext ?_ ?_⟩
    · change a ^ (1 : ℤ) * b ^ (0 : ℤ) = a
      simp
    · change a ^ (0 : ℤ) * b ^ (1 : ℤ) = b
      simp

/-- Claim `m6`. For every group `G` the homomorphisms `f` from the pairs of integers match the pairs `(a, b)`
with `ab = ba`, by `a = f(1, 0)` and `b = f(0, 1)`, and `f(m, n) = a^m b^n`. For the group of all
permutations of three things there are `18`. -/
theorem certificate :
    (∀ (G : Type*) [Group G],
      Set.BijOn (fun f : Pairs →* G => (f (pair 1 0), f (pair 0 1))) Set.univ
        {p | p.1 * p.2 = p.2 * p.1} ∧
      ∀ (f : Pairs →* G) (m n : ℤ), f (pair m n) = f (pair 1 0) ^ m * f (pair 0 1) ^ n) ∧
    Nat.card (Pairs →* Equiv.Perm (Fin 3)) = 18 := by
  refine ⟨fun G _ => ⟨matching G, formula⟩, ?_⟩
  rw [← Nat.card_univ, Nat.card_congr ((matching (Equiv.Perm (Fin 3))).equiv _)]
  change Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18
  rw [Nat.card_eq_fintype_card]
  decide

end Arche.Developments.AskTheIdentity.Claim6
