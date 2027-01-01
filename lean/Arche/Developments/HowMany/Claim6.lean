import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.free.rank.how-many`, stated in the problem "Counting by listening".
`ℤˣ` is the group `{1, -1}` with multiplication, and `G →* ℤˣ` is the set of the homomorphisms from `G` to it.
`Multiplicative A` is the group `A`, whose addition is written as a multiplication.
-/

open Function

/-- A homomorphism is determined by its values on generators. -/
theorem determined {G : Type*} [Group G] {m : ℕ} (v : Fin m → G) (hv : Subgroup.closure (Set.range v) = ⊤) :
    Injective fun (f : G →* ℤˣ) i => f (v i) := fun f g h =>
  MonoidHom.eq_of_eqOn_dense hv (by rintro _ ⟨i, rfl⟩; exact congrFun h i)

/-- There are at most `2^m` homomorphisms. -/
theorem at_most {G : Type*} [Group G] {m : ℕ} (v : Fin m → G) (hv : Subgroup.closure (Set.range v) = ⊤) :
    Finite (G →* ℤˣ) ∧ Nat.card (G →* ℤˣ) ≤ 2 ^ m := by
  refine ⟨Finite.of_injective _ (determined v hv), (Nat.card_le_card_of_injective _ (determined v hv)).trans ?_⟩
  simp [Nat.card_eq_fintype_card]

/-- The homomorphism `(a_1, …, a_n) ↦ ε_1^{a_1} ⋯ ε_n^{a_n}`. -/
def signs {n : ℕ} (ε : Fin n → ℤˣ) : Multiplicative (Fin n → ℤ) →* ℤˣ where
  toFun a := ∏ i, ε i ^ (a.toAdd i)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

theorem signs_single {n : ℕ} (ε : Fin n → ℤˣ) (i : Fin n) :
    signs ε (Multiplicative.ofAdd (Pi.single i 1)) = ε i := by
  change ∏ j, ε j ^ ((Pi.single i 1 : Fin n → ℤ) j) = ε i
  rw [Finset.prod_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zpow_zero]) (by simp), Pi.single_eq_same,
    zpow_one]

theorem unit_vectors (n : ℕ) :
    Subgroup.closure (Set.range fun i : Fin n => Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have e : a = ∏ i, Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ) ^ (a.toAdd i) := by
    apply Multiplicative.toAdd.injective
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- For `ℤ^n` each choice of signs belongs to exactly one homomorphism. -/
theorem lattice (n : ℕ) : Bijective (signs (n := n)) ∧ Nat.card (Multiplicative (Fin n → ℤ) →* ℤˣ) = 2 ^ n := by
  have b : Bijective (signs (n := n)) := by
    refine ⟨fun ε δ h => funext fun i => ?_, fun f =>
      ⟨fun i => f (Multiplicative.ofAdd (Pi.single i 1)), determined _ (unit_vectors n) (funext fun i => ?_)⟩⟩
    · rw [← signs_single ε i, h, signs_single]
    · exact signs_single _ i
  refine ⟨b, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b)]
  simp [Nat.card_eq_fintype_card]

/-- The symmetries of a square with the corners `0, 1, 2, 3` in this order around it: the permutations of the corners
that send neighbours to neighbours. -/
def Square : Subgroup (Equiv.Perm (ZMod 4)) where
  carrier := {g | ∀ i, g (i + 1) = g i + 1 ∨ g (i + 1) = g i - 1}
  one_mem' := fun i => Or.inl rfl
  mul_mem' := by decide +kernel
  inv_mem' := by decide +kernel

instance : DecidablePred (· ∈ Square) := fun g =>
  inferInstanceAs (Decidable (∀ i, g (i + 1) = g i + 1 ∨ g (i + 1) = g i - 1))

/-- `-1` on the symmetries that turn the square over, that is, reverse the order of the corners. -/
def turnsOver : Square →* ℤˣ where
  toFun g := if (g : Equiv.Perm (ZMod 4)) 1 = (g : Equiv.Perm (ZMod 4)) 0 + 1 then 1 else -1
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- `-1` on the symmetries that exchange the diagonals `{0, 2}` and `{1, 3}`. -/
def diagonals : Square →* ℤˣ where
  toFun g := if (g : Equiv.Perm (ZMod 4)) 0 = 0 ∨ (g : Equiv.Perm (ZMod 4)) 0 = 2 then 1 else -1
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- The two homomorphisms of the solution, with what they tell apart. -/
theorem square_values :
    Nat.card Square = 8 ∧
    (∀ g : Square, turnsOver g = 1 ↔ ∀ i, (g : Equiv.Perm (ZMod 4)) (i + 1) = (g : Equiv.Perm (ZMod 4)) i + 1) ∧
    (∀ g : Square, diagonals g = 1 ↔ ({0, 2} : Finset (ZMod 4)).image (g : Equiv.Perm (ZMod 4)) = {0, 2}) ∧
    -- the turn by 90 degrees and the reflection in the diagonal through `0` and `2`
    (∃ g : Square, (∀ i, (g : Equiv.Perm (ZMod 4)) i = i + 1) ∧ turnsOver g = 1 ∧ diagonals g = -1) ∧
    ∃ g : Square, (∀ i, (g : Equiv.Perm (ZMod 4)) i = -i) ∧ turnsOver g = -1 ∧ diagonals g = 1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- One generator allows at most two homomorphisms. -/
theorem one_generator {G : Type*} [Group G] (g : G) (h : Subgroup.closure {g} = ⊤) :
    Finite (G →* ℤˣ) ∧ Nat.card (G →* ℤˣ) ≤ 2 := by
  simpa using at_most (fun _ : Fin 1 => g) (by simpa using h)

theorem four : 4 ≤ Nat.card (Square →* ℤˣ) := by
  have : Finite (Square →* ℤˣ) := Finite.of_injective _ DFunLike.coe_injective
  have inj : Injective ![1, turnsOver, diagonals, turnsOver * diagonals] := by
    obtain ⟨-, -, -, ⟨r, -, r1, r2⟩, d, -, d1, d2⟩ := square_values
    have key : Injective fun i => ((![1, turnsOver, diagonals, turnsOver * diagonals] : Fin 4 → Square →* ℤˣ) i r,
        (![1, turnsOver, diagonals, turnsOver * diagonals] : Fin 4 → Square →* ℤˣ) i d) := by
      have e : (fun i => ((![1, turnsOver, diagonals, turnsOver * diagonals] : Fin 4 → Square →* ℤˣ) i r,
          (![1, turnsOver, diagonals, turnsOver * diagonals] : Fin 4 → Square →* ℤˣ) i d)) =
          ![(1, 1), (1, -1), (-1, 1), (-1, -1)] := by
        funext i
        fin_cases i <;> simp [r1, r2, d1, d2]
      rw [e]
      decide
    intro i j h
    exact key (by dsimp only; rw [h])
  simpa using Nat.card_le_card_of_injective _ inj

/-- The claim `m6`. -/
theorem certificate :
    (∀ (G : Type*) [Group G] (m : ℕ) (v : Fin m → G), Subgroup.closure (Set.range v) = ⊤ →
      Finite (G →* ℤˣ) ∧ Nat.card (G →* ℤˣ) ≤ 2 ^ m) ∧
    (∀ n : ℕ, Nat.card (Multiplicative (Fin n → ℤ) →* ℤˣ) = 2 ^ n) ∧
    (Nat.card Square = 8 ∧ 4 ≤ Nat.card (Square →* ℤˣ) ∧ ¬ ∃ g : Square, Subgroup.closure {g} = ⊤) ∧
    (Nat.card (Multiplicative (ZMod 3 × ZMod 3) →* ℤˣ) = 1 ∧
      ¬ ∃ g : Multiplicative (ZMod 3 × ZMod 3), Subgroup.closure {g} = ⊤) := by
  refine ⟨fun G _ m v hv => at_most v hv, fun n => (lattice n).2, ⟨square_values.1, four, ?_⟩, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have := (one_generator g hg).2.trans' four
    omega
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun f g => ?_⟩, ⟨1⟩⟩
    have key : ∀ (f : Multiplicative (ZMod 3 × ZMod 3) →* ℤˣ) x, f x = 1 := fun f x => by
      have e : x = x ^ 2 * x ^ 2 := by revert x; decide
      rw [e, map_mul, Int.units_mul_self]
    exact MonoidHom.ext fun x => by rw [key, key]
  · rintro ⟨g, hg⟩
    have h : ∀ g : Multiplicative (ZMod 3 × ZMod 3), g ^ 3 = 1 := by decide
    have c : Nat.card (Subgroup.closure {g}) ≤ 3 := by
      rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one (by norm_num) (h g)
    rw [hg, Subgroup.card_top, Nat.card_eq_fintype_card] at c
    revert c
    decide

end Arche.Developments.HowMany.Claim6
