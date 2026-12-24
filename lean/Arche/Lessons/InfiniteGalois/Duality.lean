import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
Duality of a finite abelian group of exponent `n` with a cyclic group of order `n`. Only the
duality for complex characters is taken from Mathlib.
-/

namespace Arche.Lessons.InfiniteGalois.Duality

variable {n : ℕ} {M A : Type*} [CommGroup M] [IsCyclic M] [CommGroup A] [Finite A]

omit [Finite A] in
/-- Step 1, the identification. The group `M` is the group of complex `n`-th roots of unity, and
every complex character of `A` has its values there. -/
theorem complexCharacters (hn : 1 ≤ n) (card : Nat.card M = n) (exp : ∀ x : A, x ^ n = 1) :
    ∃ j : M →* ℂˣ, Function.Injective j ∧
      Function.Bijective (fun χ : A →* M => j.comp χ) := by
  have : NeZero n := ⟨by omega⟩
  let e : M ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq (by
    rw [card, Complex.card_rootsOfUnity])
  let j : M →* ℂˣ := (rootsOfUnity n ℂ).subtype.comp e.toMonoidHom
  have inj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨j, inj, fun χ ψ h => MonoidHom.ext fun x => inj (DFunLike.congr_fun h x), fun φ => ?_⟩
  -- `φ x ^ n = φ (x ^ n) = 1`
  have root (x : A) : φ x ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity, ← map_pow, exp, map_one]
  refine ⟨e.symm.toMonoidHom.comp (φ.codRestrict _ root), MonoidHom.ext fun x => ?_⟩
  simp [j]

/-- fld.infinite-galois.duality.proof, assertion (a) (step 1). -/
theorem count (hn : 1 ≤ n) (card : Nat.card M = n) (exp : ∀ x : A, x ^ n = 1) :
    Nat.card (A →* M) = Nat.card A ∧ ∀ x : A, x ≠ 1 → ∃ χ : A →* M, χ x ≠ 1 := by
  obtain ⟨j, inj, bij⟩ := complexCharacters (A := A) hn card exp
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  constructor
  · rw [Nat.card_eq_of_bijective _ bij]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ
  · intro x hx
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ hx
    obtain ⟨χ, rfl⟩ := bij.2 φ
    exact ⟨χ, fun h => hφ (by simp [h])⟩

/-- fld.infinite-galois.duality.proof, assertion (b) (step 2). Evaluation embeds `A` into the
homomorphisms on `B`, and the first step for `B` counts these. -/
theorem complete (hn : 1 ≤ n) (card : Nat.card M = n) (exp : ∀ x : A, x ^ n = 1)
    (B : Subgroup (A →* M)) (sep : ∀ x : A, (∀ χ ∈ B, χ x = 1) → x = 1) : B = ⊤ := by
  have finM : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (A →* M) := Finite.of_injective _ DFunLike.coe_injective
  let ev : A →* (B →* M) :=
    { toFun := fun x =>
        { toFun := fun χ => χ.1 x
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      map_one' := by ext χ; exact map_one χ.1
      map_mul' := fun x y => by ext χ; exact map_mul χ.1 x y }
  have inj : Function.Injective ev := (injective_iff_map_eq_one ev).mpr fun x hx =>
    sep x fun χ hχ => DFunLike.congr_fun hx (⟨χ, hχ⟩ : B)
  have expB (χ : B) : χ ^ n = 1 := by
    apply Subtype.val_injective
    ext x
    change χ.1 x ^ n = 1
    rw [← map_pow, exp, map_one]
  have finH : Finite (B →* M) := Finite.of_injective _ DFunLike.coe_injective
  have le : Nat.card A ≤ Nat.card B :=
    (Nat.card_le_card_of_injective ev inj).trans (count hn card expB).1.le
  apply Subgroup.eq_top_of_le_card
  rwa [(count hn card exp).1]

/-- fld.infinite-galois.duality.proof. Both assertions. -/
theorem duality (n : ℕ) (hn : 1 ≤ n) (M A : Type*) [CommGroup M] [IsCyclic M]
    (card : Nat.card M = n) [CommGroup A] [Finite A] (exp : ∀ x : A, x ^ n = 1) :
    (Nat.card (A →* M) = Nat.card A ∧ ∀ x : A, x ≠ 1 → ∃ χ : A →* M, χ x ≠ 1) ∧
    ∀ B : Subgroup (A →* M), (∀ x : A, (∀ χ ∈ B, χ x = 1) → x = 1) → B = ⊤ :=
  ⟨count hn card exp, complete hn card exp⟩

end Arche.Lessons.InfiniteGalois.Duality
