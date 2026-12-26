import Arche.Lessons.Characters.SquareRoots
import Arche.Lessons.Next.N11Rows.CharacterTable
import Arche.Lessons.Next.N11Rows.SurfaceCounts

/-!
`grp.chars.commutators.proof-read-off-a-coefficient`: the number of pairs with a given commutator is a
coefficient of the sum `u` of all commutators in `ℂ[G]`, and `u` acts on each irreducible representation
as a number.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.CommutatorCoefficient
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Coefficient SurfaceCounts
open Arche.Lessons.Induction.Support (Irr irr_mem)
open scoped ComplexConjugate Classical

/-- The number of pairs `(x, y)` with `xyx⁻¹y⁻¹ = g`. -/
def pairs {G : Type*} [Group G] (g : G) : ℕ :=
  Nat.card {p : G × G // p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = g}

variable {G : Type*} [Group G] [Fintype G]

/-- The sum of all commutators in the group algebra. -/
def u (G : Type*) [Group G] [Fintype G] : MonoidAlgebra ℂ G :=
  ∑ x : G, ∑ y : G, MonoidAlgebra.of ℂ G (x * y * x⁻¹ * y⁻¹)

/-- The number that we look for is the coefficient of `g` in `u`. -/
lemma coeff_u (g : G) : (u G).coeff g = pairs g := by
  rw [u, ← Fintype.sum_prod_type' (f := fun x y : G => MonoidAlgebra.of ℂ G (x * y * x⁻¹ * y⁻¹)),
    pairs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, eq_comm]

/-- Step 1: `u` acts on an irreducible representation as `(|G| / χ(e))²`. The two sums that commute with
all `ρ(h)` are `SurfaceCounts.average` and `SurfaceCounts.weighted`. -/
lemma act_u {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsIrreducible ρ) :
    ρ.asAlgebraHom (u G) = ((Nat.card G : ℂ) / ρ.character 1) ^ 2 • (1 : End ℂ V) := by
  calc
    _ = ∑ x, ρ x * ∑ y, ρ (y * x⁻¹ * y⁻¹) := by
      simp only [u, map_sum, asAlgebraHom_of, mul_sum, ← map_mul, mul_assoc]
    _ = ((Nat.card G : ℂ) / ρ.character 1) • ∑ x, conj (ρ.character x) • ρ x := by
      rw [smul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [average ρ hρ, mul_smul_comm, mul_one, mul_smul]
    _ = _ := by rw [weighted ρ hρ, smul_smul, sq]

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, FiniteDimensional ℂ (X j)] {τ : ∀ j, Representation ℂ G (X j)}

/-- Step 2, the coefficient of `g` in `u`. -/
lemma first_formula (H : Complete τ) (g : G) : (pairs g : ℂ) =
    Nat.card G * ∑ j, conj ((τ j).character g) / (τ j).character 1 := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have read : (pairs g : ℂ) = (Nat.card G : ℂ)⁻¹ * ∑ j, (τ j).character 1 *
      (((Nat.card G : ℂ) / (τ j).character 1) ^ 2 * (τ j).character g⁻¹) := by
    rw [← coeff_u, coefficient H]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, act_u _ (H.irr j), mul_smul_comm, mul_one, asAlgebraHom_single, one_smul, map_smul,
      smul_eq_mul]
    rfl
  rw [read, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have nd := degree_ne H j
  rw [CharacterValues.inverse]
  field_simp

omit [Fintype ι] in
/-- Different members of the list have different characters. -/
lemma injective (H : Complete τ) {i j : ι} (h : (τ i).character = (τ j).character) : i = j :=
  H.sep i j (CharacterDetermines.equal_characters h)

omit [Fintype G] [Fintype ι] [∀ j, FiniteDimensional ℂ (X j)] in
/-- Every irreducible representation of finite dimension has the character of a member. -/
lemma member (H : Complete τ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsIrreducible ρ) : ∃ j, (τ j).character = ρ.character := by
  obtain ⟨a, ⟨φ⟩⟩ := CharacterDetermines.coordinates ρ hρ
  obtain ⟨j, ⟨ψ⟩⟩ := H.all a.1 a.2.1 a.2.2
  exact ⟨j, (char_iso (φ.trans ψ)).symm⟩

omit [Fintype ι] in
/-- With `χ` also `χ̄` runs through all irreducible characters. -/
lemma conjugation (H : Complete τ) :
    ∃ c : Equiv.Perm ι, ∀ j g, (τ (c j)).character g = conj ((τ j).character g) := by
  have ex (j) : ∃ i, ∀ g, (τ i).character g = conj ((τ j).character g) := by
    have := H.irr j
    obtain ⟨i, hi⟩ := member H (τ j).dual (Characters.SquareRoots.dualSimple (τ j))
    exact ⟨i, fun g => by rw [hi, char_dual, CharacterValues.inverse]⟩
  choose c hc using ex
  exact ⟨Function.Involutive.toPerm c fun j => injective H (funext fun g => by
    rw [hc, hc, Complex.conj_conj]), hc⟩

/-- Step 2: the formula. -/
lemma formula (H : Complete τ) (g : G) : (pairs g : ℂ) =
    Nat.card G * ∑ j, (τ j).character g / (τ j).character 1 := by
  obtain ⟨c, hc⟩ := conjugation H
  rw [first_formula H, ← Equiv.sum_comp c fun j => (τ j).character g / (τ j).character 1]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [hc, hc, char_one, Complex.conj_natCast]

omit [Fintype ι] in
/-- There are as many irreducible characters as classes. -/
lemma card_list (H : Complete τ) : Nat.card ι = Nat.card (ConjClasses G) := by
  rw [← CharacterTable.card_rows G]
  refine Nat.card_congr (Equiv.ofBijective
    (fun j => (⟨(τ j).character, have := H.irr j; irr_mem (τ j)⟩ : Irr ℂ G)) ⟨fun i j h => ?_, ?_⟩)
  · exact injective H (congrArg Subtype.val h)
  · rintro ⟨_, n, σ, hσ, rfl⟩
    obtain ⟨j, hj⟩ := member H σ hσ
    exact ⟨j, Subtype.ext hj⟩

/-- Certifies `grp.chars.commutators.proof-read-off-a-coefficient`. The list `τ` contains exactly one
irreducible complex representation from each isomorphism class; there is one by
`Coefficient.exists_complete`. -/
theorem commutators (H : Complete τ) :
    (∀ g : G, (pairs g : ℂ) = Nat.card G * ∑ j, (τ j).character g / (τ j).character 1) ∧
    (∀ g : G, (∃ x y : G, x * y * x⁻¹ * y⁻¹ = g) ↔
      ∑ j, (τ j).character g / (τ j).character 1 ≠ 0) ∧
    pairs (1 : G) = Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ∧
    Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = Nat.card G * Nat.card (ConjClasses G) := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have commuting : pairs (1 : G) = Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => by
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul])
  refine ⟨formula H, fun g => ?_, commuting, ?_⟩
  · rw [← mul_ne_zero_iff_left ne, ← formula H, Nat.cast_ne_zero, pairs, Nat.card_ne_zero]
    simp only [nonempty_subtype, Prod.exists]
    exact ⟨fun h => ⟨h, inferInstance⟩, fun h => h.1⟩
  -- Step 3
  · have h := formula H 1
    simp only [div_self (degree_ne H _), sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    rw [← commuting, ← card_list H, Nat.card_eq_fintype_card (α := ι)]
    exact_mod_cast h

end Arche.Lessons.Next.N11Rows.CommutatorCoefficient
