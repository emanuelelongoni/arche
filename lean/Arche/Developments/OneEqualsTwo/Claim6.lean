import Arche.Developments.OneEqualsTwo.Claim1
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.Equiv.Basic

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim6

/-!
Certificate for the claim `m6` of `dev.alg.laws.rank.one-equals-two`, the problem "How a group sees
small groups".

`Multiplicative A` is the additive group `A`, written as a group in which one multiplies. So
`Multiplicative (ZMod n)` is `ℤ/n`, and `Multiplicative (Fin k → ℤ)` is `ℤ^k`. The permutations of three
things are `Equiv.Perm (Fin 3)`, and there `p * q` means first `q` and then `p`.
-/

/-- `h_n(G)`, the number of homomorphisms from `G` to `ℤ/n`. -/
noncomputable def h (n : ℕ) (G : Type) [Group G] : ℕ := Nat.card (G →* Multiplicative (ZMod n))

/-- Between additive groups one may count the additive homomorphisms. -/
theorem h_additive (n : ℕ) (A : Type) [AddCommGroup A] :
    h n (Multiplicative A) = Nat.card (A →+ ZMod n) :=
  (Nat.card_congr AddMonoidHom.toMultiplicative).symm

/-- The homomorphisms from `ℤ^k` to a commutative group are given by the values at the `k` elements
with one entry `1` and the others `0`. -/
noncomputable def valuesPower (k : ℕ) (A : Type) [AddCommGroup A] :
    (Fin k → A) ≃ ((Fin k → ℤ) →+ A) :=
  ((Pi.basisFun ℤ (Fin k)).constr ℤ).toEquiv.trans (addMonoidHomLequivInt ℤ).symm.toEquiv

/-- The homomorphisms from `ℤ/m` to `ℤ/n` are given by the elements `g` of `ℤ/n` with `m g = 0`. -/
def valuesCyclic (m n : ℕ) : {g : ZMod n // m • g = 0} ≃ (ZMod m →+ ZMod n) :=
  (Equiv.subtypeEquiv (zmultiplesHom (ZMod n)) fun g => by
    rw [zmultiplesHom_apply, natCast_zsmul]).trans (ZMod.lift m)

/-- There are `gcd(m, n)` such elements. -/
theorem card_solutions (m n : ℕ) (hn : 1 ≤ n) :
    Nat.card {g : ZMod n // m • g = 0} = Nat.gcd m n := by
  have : NeZero n := ⟨by omega⟩
  have e := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) m
  rw [Nat.card_zmod, Nat.gcd_comm] at e
  rw [← e]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply])

theorem h_power (n k : ℕ) : h n (Multiplicative (Fin k → ℤ)) = n ^ k := by
  rw [h_additive, ← Nat.card_congr (valuesPower k (ZMod n)), Nat.card_fun, Nat.card_zmod,
    Nat.card_fin]

theorem h_cyclic (m n : ℕ) (hn : 1 ≤ n) : h n (Multiplicative (ZMod m)) = Nat.gcd m n := by
  rw [h_additive, ← Nat.card_congr (valuesCyclic m n), card_solutions m n hn]

/-- A homomorphism from `ℤ/2 × ℤ/2` to `ℤ/2` is given by the values at `(1, 0)` and `(0, 1)`, and every
choice will do. -/
theorem values_two_two : Function.Bijective fun f : ZMod 2 × ZMod 2 →+ ZMod 2 =>
    (f (1, 0), f (0, 1)) := by
  constructor
  · intro f g e
    rw [Prod.mk.injEq] at e
    have all : ∀ x : ZMod 2 × ZMod 2, x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 0) + (0, 1) := by
      decide
    refine AddMonoidHom.ext fun x => ?_
    rcases all x with rfl | rfl | rfl | rfl
    · rw [map_zero, map_zero]
    · exact e.1
    · exact e.2
    · rw [map_add, map_add, e.1, e.2]
  · rintro ⟨a, b⟩
    refine ⟨(AddMonoidHom.mulLeft a).coprod (AddMonoidHom.mulLeft b), ?_⟩
    simp

theorem h_two_two : h 2 (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
  rw [h_additive, Nat.card_congr (Equiv.ofBijective _ values_two_two), Nat.card_prod,
    Nat.card_zmod]

/-- The elements `(1, 0)` and `(0, 1)` of `ℤ²`. -/
def e (j : Fin 2) : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd (Pi.single j 1)

/-- The homomorphisms from `ℤ²` to any group are given by the values at `(1, 0)` and `(0, 1)`, and the
pairs that occur are the pairs of elements that commute. -/
theorem values_plane (H : Type*) [Group H] :
    (Function.Injective fun f : Multiplicative (Fin 2 → ℤ) →* H => (f (e 0), f (e 1))) ∧
    ∀ p : H × H, (∃ f : Multiplicative (Fin 2 → ℤ) →* H, (f (e 0), f (e 1)) = p) ↔
      p.1 * p.2 = p.2 * p.1 := by
  have split : ∀ z : Multiplicative (Fin 2 → ℤ), z = e 0 ^ z.toAdd 0 * e 1 ^ z.toAdd 1 := by
    intro z
    apply Multiplicative.toAdd.injective
    funext j
    fin_cases j <;> simp [e]
  refine ⟨fun f g eq => ?_, fun p => ⟨?_, fun c => ?_⟩⟩
  · simp only [Prod.mk.injEq] at eq
    refine MonoidHom.ext fun z => ?_
    rw [split z]
    simp only [map_mul, map_zpow, eq.1, eq.2]
  · rintro ⟨f, rfl⟩
    simp only [← map_mul, mul_comm]
  · have c' : Commute p.1 p.2 := c
    refine ⟨⟨⟨fun z => p.1 ^ z.toAdd 0 * p.2 ^ z.toAdd 1, by simp⟩, fun z w => ?_⟩, ?_⟩
    · simp only [toAdd_mul, Pi.add_apply, zpow_add]
      have := (c'.zpow_zpow (w.toAdd 0) (z.toAdd 1)).eq
      rw [mul_assoc, mul_assoc, ← mul_assoc (p.1 ^ w.toAdd 0), this]
      simp only [mul_assoc]
    · simp [e]

/-- The pairs of permutations of three things, and those that commute. -/
theorem count_pairs : Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = 36 ∧
    Fintype.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18 := by
  decide

theorem plane_to_perm :
    Nat.card (Multiplicative (Fin 2 → ℤ) →* Equiv.Perm (Fin 3)) = 18 := by
  obtain ⟨inj, onto⟩ := values_plane (Equiv.Perm (Fin 3))
  have same := Nat.card_congr (Equiv.subtypeEquivRight onto)
  rw [Nat.card_eq_fintype_card (α := {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
    p.1 * p.2 = p.2 * p.1}), count_pairs.2] at same
  exact (Nat.card_congr (Equiv.ofInjective _ inj)).trans same

theorem words_to_perm : Nat.card (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)) = 36 := by
  rw [Claim1.card_homs (Claim1.freeOn_words (Fin 2)), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The claim `m6`. -/
theorem certificate :
    -- `ℤ^k`, for all `n ≥ 1` and `k`
    (∀ n k : ℕ, 1 ≤ n → h n (Multiplicative (Fin k → ℤ)) = n ^ k) ∧
    -- `ℤ/m`: there are `gcd(m, n)` elements `g` with `m g = 0`, and as many homomorphisms
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.card {g : ZMod n // m • g = 0} = Nat.gcd m n ∧
      h n (Multiplicative (ZMod m)) = Nat.gcd m n) ∧
    -- `ℤ/4` and `ℤ/2 × ℤ/2`, which are therefore not isomorphic
    h 2 (Multiplicative (ZMod 4)) = 2 ∧ h 2 (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
    IsEmpty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
    -- the free group on two letters and `ℤ²` have equally many homomorphisms to each `ℤ/n`
    (∀ n : ℕ, 1 ≤ n → h n (FreeGroup (Fin 2)) = n ^ 2 ∧
      h n (Multiplicative (Fin 2 → ℤ)) = n ^ 2) ∧
    -- to the permutations of three things there are 36 and 18, one for each pair of permutations and
    -- one for each pair that commutes
    Nat.card (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)) = 36 ∧
    Nat.card (Multiplicative (Fin 2 → ℤ) →* Equiv.Perm (Fin 3)) = 18 ∧
    Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18 ∧
    -- so these two groups are not isomorphic
    IsEmpty (FreeGroup (Fin 2) ≃* Multiplicative (Fin 2 → ℤ)) := by
  have h4 : h 2 (Multiplicative (ZMod 4)) = 2 := h_cyclic 4 2 (by norm_num)
  refine ⟨fun n k _ => h_power n k, fun m n _ hn => ⟨card_solutions m n hn, h_cyclic m n hn⟩, h4,
    h_two_two, ⟨fun i => ?_⟩, fun n _ => ⟨?_, h_power n 2⟩, words_to_perm, plane_to_perm,
    by rw [Nat.card_eq_fintype_card, count_pairs.2], ⟨fun i => ?_⟩⟩
  · have := Claim1.card_homs_of_iso (H := Multiplicative (ZMod 2)) i
    have two := h_two_two
    unfold h at h4 two
    omega
  · rw [h, Claim1.card_homs (Claim1.freeOn_words (Fin 2))]
    exact congrArg (· ^ 2) (Nat.card_zmod n)
  · have := Claim1.card_homs_of_iso (H := Equiv.Perm (Fin 3)) i
    rw [words_to_perm, plane_to_perm] at this
    omega

end Arche.Developments.OneEqualsTwo.Claim6
