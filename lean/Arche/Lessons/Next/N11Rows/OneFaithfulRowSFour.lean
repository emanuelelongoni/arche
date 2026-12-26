import Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.NewCharacters
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter

/-!
# The character table of `S₄`

The table that the last step of grp.rows.one-faithful-row.proof takes from grp.extensions.eg-table-of-s4:
the five classes with their sizes, five irreducible representations with the characters of the table, and
the fact that there are no others.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.OneFaithfulRowSFour
open Module Representation Finset Equiv
open Arche.Lessons.GroupProofs
open Arche.Lessons.GroupProofs.ExtensionsCharacters1 (CharacterDetermines.orth CharacterDetermines.test
  CharacterDetermines.coordinates CharacterProperties.iso)
open Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared (ip ip_smul_sum)
open Arche.Lessons.GroupProofs.ExtensionsCharacters2 (LinearCharacters.scalar
  LinearCharacters.scalar_character NewCharacters.twist NewCharacters.new_characters
  PermutationCharacter.S PermutationCharacter.char_S PermutationCharacter.fixed_points
  PermutationCharacter.regular_ip PermutationCharacter.regular_values)
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared (perm)

abbrev G := Perm (Fin 4)

/-- The number of the column of `g`, in the order `e`, `(1 2)`, `(1 2)(3 4)`, `(1 2 3)`, `(1 2 3 4)`. -/
def col (g : G) : Fin 5 :=
  if g = 1 then 0 else if g * g = 1 then (if Perm.sign g = 1 then 2 else 1)
  else if g * g * g = 1 then 3 else 4

/-- The representatives of the classes. -/
def rep : Fin 5 → G :=
  ![1, swap 0 1, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2, swap 0 1 * swap 1 2 * swap 2 3]

/-- The sizes of the classes. -/
def size : Fin 5 → ℕ := ![1, 6, 3, 8, 6]

/-- The character table: the trivial character, the sign, `χ₂`, `χ₃` and `χ₃'`. -/
def table : Fin 5 → Fin 5 → ℤ :=
  ![![1, 1, 1, 1, 1], ![1, -1, 1, 1, -1], ![2, 0, 2, -1, 0], ![3, 1, -1, 0, -1], ![3, -1, -1, 0, 1]]

/-- The columns are the conjugacy classes, with the stated representatives and sizes. -/
lemma columns : (∀ i, col (rep i) = i) ∧ (∀ g h : G, IsConj g h ↔ col g = col h) ∧
    ∀ i, #{g : G | col g = i} = size i := by
  have own : ∀ i, col (rep i) = i := by decide +kernel
  have inv : ∀ g h : G, col (h * g * h⁻¹) = col g := by decide +kernel
  have reach : ∀ g : G, ∃ h, h * rep (col g) * h⁻¹ = g := by decide +kernel
  refine ⟨own, fun g h => ⟨fun c => ?_, fun e => ?_⟩, by decide +kernel⟩
  · obtain ⟨x, rfl⟩ := isConj_iff.mp c
    exact (inv g x).symm
  · have near (g : G) : IsConj (rep (col g)) g := isConj_iff.mpr (reach g)
    exact (near g).symm.trans (e ▸ near h)

/-- A sum over the group is a sum over the columns. -/
lemma sum_columns (F : Fin 5 → ℂ) : ∑ g : G, F (col g) = F 0 + 6 * F 1 + 3 * F 2 + 8 * F 3 + 6 * F 4 := by
  rw [← sum_fiberwise univ col]
  have h (i : Fin 5) : ∑ g : G with col g = i, F (col g) = size i * F i := by
    rw [sum_congr rfl fun g hg => congrArg F (mem_filter.mp hg).2, sum_const, columns.2.2, nsmul_eq_mul]
  rw [sum_congr rfl fun i _ => h i]
  simp [Fin.sum_univ_five, size]

/-- The inner product of two functions that are given by rows. -/
lemma ip_rows (a b : Fin 5 → ℤ) : ip (fun g : G => (a (col g) : ℂ)) (fun g => (b (col g) : ℂ)) =
    ((a 0 * b 0 + 6 * (a 1 * b 1) + 3 * (a 2 * b 2) + 8 * (a 3 * b 3) + 6 * (a 4 * b 4) : ℤ) : ℂ) / 24 := by
  have c : Fintype.card G = 24 := by simp [Fintype.card_perm]; rfl
  have := sum_columns fun i => (a i : ℂ) * b i
  simp only [ip, map_intCast, this, c]
  push_cast
  ring

/-! ## The five rows -/

/-- The three ways to split four points into two pairs. A splitting is given by the permutation that
exchanges the two points in each pair. -/
abbrev Splitting := {t : G // t * t = 1 ∧ Perm.sign t = 1 ∧ t ≠ 1}

instance : MulAction G Splitting where
  smul g t := ⟨g * t.1 * g⁻¹, by
    obtain ⟨t, h, s, n⟩ := t
    refine ⟨?_, by simp [s], fun e => n (by simpa using e)⟩
    calc g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [h]; group⟩
  one_smul t := Subtype.ext (by change 1 * t.1 * 1⁻¹ = t.1; simp)
  mul_smul g h t := Subtype.ext (by
    change g * h * t.1 * (g * h)⁻¹ = g * (h * t.1 * h⁻¹) * g⁻¹; group)

/-- The sign as a homomorphism to `ℂˣ`. -/
def sgn : G →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Perm.sign

lemma sgn_val (g : G) : (sgn g : ℂ) = (Perm.sign g : ℤ) := rfl

/-- The representation of degree `3` on the vectors of coordinate sum `0`. -/
def three : Representation ℂ G (PermutationCharacter.S G (Fin 4)).toSubmodule :=
  (PermutationCharacter.S G (Fin 4)).toRepresentation

lemma three_character (g : G) : three.character g = table 3 (col g) := by
  have fix : ∀ g : G, (Fintype.card {x : Fin 4 // g • x = x} : ℤ) - 1 = table 3 (col g) := by
    decide +kernel
  rw [three, (PermutationCharacter.char_S G (Fin 4) g).2.2, PermutationCharacter.fixed_points,
    Nat.card_eq_fintype_card, ← fix]
  push_cast; rfl

instance : Nonempty Splitting := ⟨⟨swap 0 1 * swap 2 3, by decide +kernel⟩⟩

lemma two_character (g : G) :
    (PermutationCharacter.S G Splitting).toRepresentation.character g = table 2 (col g) := by
  have fix : ∀ g : G, (Fintype.card {t : Splitting // g * t.1 * g⁻¹ = t.1} : ℤ) - 1 = table 2 (col g) := by
    decide +kernel
  have e : Nat.card {t : Splitting // g • t = t} = Fintype.card {t : Splitting // g * t.1 * g⁻¹ = t.1} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun t => Subtype.ext_iff)
  rw [(PermutationCharacter.char_S G Splitting g).2.2, PermutationCharacter.fixed_points, e, ← fix]
  push_cast; rfl

/-- The norm of every row is `1`. -/
lemma norm_row (i : Fin 5) :
    ip (fun g : G => (table i (col g) : ℂ)) (fun g => (table i (col g) : ℂ)) = 1 := by
  rw [ip_rows]
  fin_cases i <;> norm_num [table]

/-- A representation whose character is a row is irreducible. -/
lemma irreducible {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (i : Fin 5) (h : ∀ g, ρ.character g = table i (col g)) :
    IsIrreducible ρ := by
  rw [CharacterDetermines.test, show ρ.character = _ from funext h]
  exact norm_row i

/-- Each row is the character of an irreducible representation. -/
lemma rows (i : Fin 5) : ∃ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)),
    IsIrreducible τ ∧ ∀ g, τ.character g = table i (col g) := by
  have pack {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
      (h : ∀ g, ρ.character g = table i (col g)) : ∃ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)),
        IsIrreducible τ ∧ ∀ g, τ.character g = table i (col g) := by
    obtain ⟨⟨d, τ, irr⟩, ⟨e⟩⟩ := CharacterDetermines.coordinates ρ (irreducible ρ i h)
    exact ⟨d, τ, irr, fun g => by rw [← h, CharacterProperties.iso e]⟩
  have sign : ∀ g : G, (Perm.sign g : ℤ) = table 1 (col g) := by decide +kernel
  fin_cases i
  · refine pack (LinearCharacters.scalar 1) fun g => ?_
    have : ∀ g : G, table 0 (col g) = 1 := by decide +kernel
    rw [LinearCharacters.scalar_character]
    simp [this]
  · refine pack (LinearCharacters.scalar sgn) fun g => ?_
    rw [LinearCharacters.scalar_character, sgn_val, sign]; rfl
  · exact pack _ two_character
  · exact pack _ three_character
  · refine pack (NewCharacters.twist sgn three) fun g => ?_
    have : ∀ g : G, table 1 (col g) * table 3 (col g) = table 4 (col g) := by decide +kernel
    rw [(NewCharacters.new_characters.2 three sgn).2.1, three_character, sgn_val, sign]
    exact_mod_cast this g

/-- There are no other irreducible characters: `∑ dᵢ χᵢ` is the regular character. -/
lemma complete {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) (irr : IsIrreducible σ) : ∃ i, ∀ g, σ.character g = table i (col g) := by
  classical
  by_contra! no
  have zero (i : Fin 5) : ip (fun g : G => (table i (col g) : ℂ)) σ.character = 0 := by
    obtain ⟨d, τ, hτ, h⟩ := rows i
    rw [← show τ.character = _ from funext h, CharacterDetermines.orth τ σ hτ irr, ite_eq_right]
    rintro ⟨e⟩
    obtain ⟨g, hg⟩ := no i
    exact hg (by rw [← h, CharacterProperties.iso e])
  have reg : (perm ℂ G G).character = fun g => ∑ i, (table i 0 : ℂ) * (table i (col g) : ℂ) := by
    funext g
    have val : ∀ g : G, ∑ i, table i 0 * table i (col g) = if g = 1 then 24 else 0 := by decide +kernel
    have val' : ∑ i, (table i 0 : ℂ) * (table i (col g) : ℂ) = if g = 1 then 24 else 0 := by
      exact_mod_cast val g
    rw [val']
    split_ifs with h
    · subst h
      rw [(PermutationCharacter.regular_values G).1]
      have c : Fintype.card G = 24 := by simp [Fintype.card_perm]; rfl
      rw [c]; norm_num
    · exact (PermutationCharacter.regular_values G).2 g h
  have dim := PermutationCharacter.regular_ip σ
  rw [reg, ip_smul_sum, sum_congr rfl fun i _ => by rw [zero i, mul_zero], sum_const_zero] at dim
  have := ExtensionsCharacters2.Shared.nontrivial irr
  exact finrank_pos.ne' (by exact_mod_cast dim.symm : finrank ℂ W = 0)

end Arche.Lessons.Next.N11Rows.OneFaithfulRowSFour
