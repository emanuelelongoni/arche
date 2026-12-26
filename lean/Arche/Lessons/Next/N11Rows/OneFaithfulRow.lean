import Arche.Lessons.Exterior.Vandermonde
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.Next.N11Rows.OneFaithfulRowSFour
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# One faithful row gives all others

The theorem of Burnside and Brauer, grp.rows.one-faithful-row, with the example in `S₄`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.OneFaithfulRow
open Module Representation Finset
open scoped ComplexConjugate TensorProduct
open Arche.Lessons.GroupProofs
open Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared (ip card_ne)
open OneFaithfulRowSFour (three table col)

section
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The `m`-th tensor power: `g` acts on every factor. -/
def power (m : ℕ) : Representation ℂ G (⨂[ℂ] _ : Fin m, V) where
  toFun g := PiTensorProduct.map fun _ => ρ g
  map_one' := by simp only [map_one]; exact PiTensorProduct.map_one
  map_mul' g h := by simp only [map_mul]; exact PiTensorProduct.map_mul _ _

/-- The character of the `m`-th tensor power is `χᵐ`. -/
lemma power_character [FiniteDimensional ℂ V] (m : ℕ) (g : G) :
    (power ρ m).character g = ρ.character g ^ m := by
  classical
  let b := finBasis ℂ V
  let B := Basis.piTensorProduct fun _ : Fin m => b
  have diag (p : Fin m → Fin (finrank ℂ V)) :
      LinearMap.toMatrix B B (power ρ m g) p p = ∏ i, LinearMap.toMatrix b b (ρ g) (p i) (p i) := by
    rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply]
    change B.repr (PiTensorProduct.map (fun _ => ρ g) _) p = _
    rw [PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
    simp [LinearMap.toMatrix_apply]
  rw [character, character, LinearMap.trace_eq_matrix_trace ℂ B, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace, Matrix.trace, ← Fin.prod_const, prod_univ_sum]
  simp only [Matrix.diag_apply, diag, Fintype.piFinset_univ]
end

/-- Steps 1 and 2. -/
theorem occurs {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V)
    (faithful : ∀ g, ρ g = LinearMap.id → g = 1) (τ : Representation ℂ G W) (irr : IsIrreducible τ) :
    ∃ m < Nat.card (Set.range ρ.character), ip (fun g => ρ.character g ^ m) τ.character ≠ 0 := by
  classical
  have := Fintype.ofFinite (Set.range ρ.character)
  -- the different values `a j`, and the sums `b j`
  let e : Fin (Nat.card (Set.range ρ.character)) ≃ Set.range ρ.character := (Finite.equivFin _).symm
  let a (j) : ℂ := (e j).1
  let b (j) : ℂ := ∑ g with ρ.character g = a j, conj (τ.character g)
  have inj : Function.Injective a := Subtype.val_injective.comp e.injective
  by_contra! zero
  -- Step 1
  have system (m : Fin (Nat.card (Set.range ρ.character))) : ∑ j, b j * a j ^ (m : ℕ) = 0 := by
    have h := zero m m.isLt
    rw [ip, mul_eq_zero] at h
    have h := h.resolve_left (inv_ne_zero (card_ne G))
    have split := sum_fiberwise univ (fun g => e.symm ⟨ρ.character g, g, rfl⟩)
      fun g => ρ.character g ^ (m : ℕ) * conj (τ.character g)
    rw [h] at split
    rw [← split]
    refine sum_congr rfl fun j _ => ?_
    have same : (univ.filter fun g => e.symm ⟨ρ.character g, g, rfl⟩ = j) =
        univ.filter fun g => ρ.character g = a j := by
      ext g
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]
      exact Subtype.ext_iff
    rw [same, sum_mul]
    refine sum_congr rfl fun g hg => ?_
    rw [(mem_filter.mp hg).2, mul_comm]
  have unit := (Exterior.Vandermonde.invertible a).mpr inj
  have all : b = 0 := by
    refine Matrix.vecMul_injective_of_isUnit unit ?_
    exact (funext fun m => system m).trans (Matrix.zero_vecMul _).symm
  -- Step 2
  let one := e.symm ⟨ρ.character 1, 1, rfl⟩
  have only : (univ.filter fun g => ρ.character g = a one) = {1} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton, a, one, Equiv.apply_symm_apply]
    refine ⟨fun h => faithful g ?_, fun h => by rw [h]⟩
    have val := ExtensionsCharacters1.CharacterValues.character_values ρ g
    exact val.2.2.2.2.mp (h.trans val.1)
  have first : b one = τ.character 1 := by
    simp only [b, only, sum_singleton, char_one, Complex.conj_natCast]
  rw [all, Pi.zero_apply, char_one] at first
  have := ExtensionsCharacters2.Shared.nontrivial irr
  exact finrank_pos.ne' (by exact_mod_cast first.symm : finrank ℂ W = 0)

/-! ## Step 3: the example -/

/-- `χᵐ` for the character `3, 1, -1, 0, -1`, against row `i`. -/
lemma ip_power (m : ℕ) (i : Fin 5) :
    ip (fun g => three.character g ^ m) (fun g => (table i (col g) : ℂ)) =
      ((3 ^ m * table i 0 + 6 * table i 1 + 3 * ((-1) ^ m * table i 2) + 8 * (0 ^ m * table i 3) +
        6 * ((-1) ^ m * table i 4) : ℤ) : ℂ) / 24 := by
  have h := OneFaithfulRowSFour.ip_rows (fun c => table 3 c ^ m) (table i)
  simp only [OneFaithfulRowSFour.three_character]
  push_cast at h ⊢
  rw [h]
  simp [table]

/-- The representation of degree `3` is faithful. -/
lemma three_faithful (g : Equiv.Perm (Fin 4)) (h : three g = LinearMap.id) : g = 1 := by
  have key : ∀ g : Equiv.Perm (Fin 4), table 3 (col g) = 3 → g = 1 := by decide +kernel
  refine key g ?_
  have e : three.character g = three.character 1 := by rw [character, character, h, map_one]; rfl
  rw [OneFaithfulRowSFour.three_character, OneFaithfulRowSFour.three_character] at e
  have : table 3 (col g) = table 3 (col 1) := by exact_mod_cast e
  rw [this]; decide +kernel

/-- The character `3, 1, -1, 0, -1` has four different values. -/
lemma four_values : Set.range three.character = {3, 1, -1, 0} ∧
    Nat.card (Set.range three.character) = 4 := by
  have eq : Set.range three.character = {3, 1, -1, 0} := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      rw [OneFaithfulRowSFour.three_character]
      generalize col g = c
      fin_cases c <;> simp [table]
    · have at_ (i : Fin 5) : three.character (OneFaithfulRowSFour.rep i) = table 3 i := by
        rw [OneFaithfulRowSFour.three_character, OneFaithfulRowSFour.columns.1]
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, (at_ 0).trans (by simp [table])⟩
      · exact ⟨_, (at_ 1).trans (by simp [table])⟩
      · exact ⟨_, (at_ 2).trans (by simp [table])⟩
      · exact ⟨_, (at_ 3).trans (by simp [table])⟩
  refine ⟨eq, ?_⟩
  have : (({3, 1, -1, 0} : Finset ℂ) : Set ℂ) = {3, 1, -1, 0} := by simp
  rw [eq, ← this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  norm_num [card_insert_of_notMem]

/-- Certifies grp.rows.one-faithful-row.proof. The first part is the theorem: `χᵐ` is the character of the
`m`-th tensor power, and some power with `m < r` contains `ψ`. The second part is the example: the columns
of the table are the classes with their sizes and its rows are irreducible characters, then the values
of the character of degree `3` of `S₄` on the classes, its four values, the inner products of the square
with the five rows, the powers `0` and `1` against the sign, and the cube. The last clause says it for all
irreducible representations. -/
theorem oneFaithfulRow :
    (∀ {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (τ : Representation ℂ G W),
      (∀ g, ρ g = LinearMap.id → g = 1) → IsIrreducible τ →
      (∀ m g, (power ρ m).character g = ρ.character g ^ m) ∧
      (∀ g, (power ρ 0).character g = 1) ∧
      ∃ m < Nat.card (Set.range ρ.character), ip (power ρ m).character τ.character ≠ 0) ∧
    (((∀ g h : Equiv.Perm (Fin 4), IsConj g h ↔ col g = col h) ∧
        (∀ i, #{g : Equiv.Perm (Fin 4) | col g = i} = (![1, 6, 3, 8, 6] : Fin 5 → ℕ) i) ∧
        ∀ i, ∃ (d : ℕ) (τ : Representation ℂ (Equiv.Perm (Fin 4)) (Fin d → ℂ)),
          IsIrreducible τ ∧ ∀ g, τ.character g = table i (col g)) ∧
      (∀ g, three g = LinearMap.id → g = 1) ∧
      (∀ g, three.character g = (![3, 1, -1, 0, -1] : Fin 5 → ℤ) (col g)) ∧
      Nat.card (Set.range three.character) = 4 ∧
      (∀ i, ip (fun g => three.character g ^ 2) (fun g => (table i (col g) : ℂ)) =
        (![1, 0, 1, 1, 1] : Fin 5 → ℂ) i) ∧
      (∀ m < 3, ip (fun g => three.character g ^ m) (fun g => ((Equiv.Perm.sign g : ℤ) : ℂ)) = 0) ∧
      ip (fun g => three.character g ^ 3) (fun g => ((Equiv.Perm.sign g : ℤ) : ℂ)) = 1 ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (Equiv.Perm (Fin 4)) W),
        IsIrreducible τ → (ip (power three 2).character τ.character = 0 ↔
          ∀ g, τ.character g = (Equiv.Perm.sign g : ℤ))) := by
  have sign : ∀ g : Equiv.Perm (Fin 4), (Equiv.Perm.sign g : ℤ) = table 1 (col g) := by decide +kernel
  have square (i : Fin 5) : ip (fun g => three.character g ^ 2) (fun g => (table i (col g) : ℂ)) =
      (![1, 0, 1, 1, 1] : Fin 5 → ℂ) i := by
    rw [ip_power]
    fin_cases i <;> norm_num [table]
  refine ⟨fun {G V W} _ _ _ _ _ _ _ ρ τ faithful irr => ⟨power_character ρ, fun g => ?_, ?_⟩,
    ⟨OneFaithfulRowSFour.columns.2.1, OneFaithfulRowSFour.columns.2.2, OneFaithfulRowSFour.rows⟩,
    three_faithful, OneFaithfulRowSFour.three_character, four_values.2, square, fun m hm => ?_, ?_,
    fun {W} _ _ τ irr => ?_⟩
  · rw [power_character, pow_zero]
  · have := (ExtensionsCharacters2.Shared.finite_dimensional irr).1
    obtain ⟨m, hm, h⟩ := occurs ρ faithful τ irr
    exact ⟨m, hm, by rwa [show (power ρ m).character = _ from funext (power_character ρ m)]⟩
  · simp only [sign]
    rw [ip_power]
    interval_cases m <;> norm_num [table]
  · simp only [sign]
    rw [ip_power]
    norm_num [table]
  · have := (ExtensionsCharacters2.Shared.finite_dimensional irr).1
    obtain ⟨i, hi⟩ := OneFaithfulRowSFour.complete τ irr
    have ht : τ.character = fun g => (table i (col g) : ℂ) := funext hi
    have hp := funext (power_character three 2)
    rw [hp, ht, square]
    have at_one (g) : (table i (col g) : ℂ) = (Equiv.Perm.sign g : ℤ) ↔
        table i (col g) = table 1 (col g) := by rw [sign]; exact Int.cast_inj
    simp only [at_one]
    have test : ∀ i : Fin 5, (∀ g : Equiv.Perm (Fin 4), table i (col g) = table 1 (col g)) ↔ i = 1 := by
      decide +kernel
    rw [test]
    fin_cases i <;> simp

end Arche.Lessons.Next.N11Rows.OneFaithfulRow
