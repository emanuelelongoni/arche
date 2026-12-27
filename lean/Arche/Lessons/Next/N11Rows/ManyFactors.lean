import Arche.Lessons.Characters.CentralCharacter
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.Next.N11Rows.Tables

/-!
`grp.rows.many-factors`: the number of ways to write an element as a product of factors from given classes,
and the four swaps of four cards.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.ManyFactors
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Coefficient Tables
open scoped ComplexConjugate

section
open scoped Classical
variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, FiniteDimensional ℂ (X j)] {τ : ∀ j, Representation ℂ G (X j)}

/-- The formula. Step 1: the sum of the class `C i` acts as `|C i| χ(c i) / χ(e)`, and `words` puts the
product of these numbers into `grp.rows.coefficient`. -/
theorem formula (H : Complete τ) {k : ℕ} (hk : 1 ≤ k) (C : Fin k → ConjClasses G) (c : Fin k → G)
    (hc : ∀ i, c i ∈ (C i).carrier) (h : G) :
    (Nat.card {x : Fin k → G // (∀ i, x i ∈ (C i).carrier) ∧ (List.ofFn x).prod = h} : ℂ) =
      (∏ i, (Nat.card (C i).carrier : ℂ)) / Nat.card G *
        ∑ j, (∏ i, (τ j).character (c i)) * conj ((τ j).character h) / (τ j).character 1 ^ (k - 1) := by
  let s (i : Fin k) : Finset G := Characters.Shared.cl (C i)
  have mem (i) (x : G) : x ∈ s i ↔ x ∈ (C i).carrier := by
    simp [s, Characters.Shared.cl, ConjClasses.mem_carrier_iff_mk_eq]
  have size (i) : (Nat.card (C i).carrier : ℂ) = (s i).card := by
    rw [Nat.card_eq_card_toFinset]
    congr 2
    ext x; rw [mem, Set.mem_toFinset]
  have act (j i) : ∑ x ∈ s i, τ j x =
      ((s i).card * (τ j).character (c i) / (τ j).character 1) • (1 : End ℂ (X j)) := by
    have := H.irr j
    exact (Characters.CentralCharacter.centralCharacter (τ j) (C i) (c i)
      (ConjClasses.mem_carrier_iff_mk_eq.mp (hc i))).1
  have number := words H (fun x : G => x) s _ act h
  have e : Nat.card {x : Fin k → G // (∀ i, x i ∈ (C i).carrier) ∧ (List.ofFn x).prod = h} =
      ((Fintype.piFinset s).filter fun x => (List.ofFn fun i => x i).prod = h).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [Fintype.mem_piFinset, mem]
  rw [e, number, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have ne := degree_ne H j
  rw [CharacterValues.inverse, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [size]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp
end

/-! ### The cards -/

/-- The group of the arrangements of four cards. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- The degrees of the five rows. -/
def deg : Fin 5 → ℕ := ![1, 1, 2, 3, 3]

/-- The splitting `{0, s + 1} | rest` of the four points goes to the splitting with this number. -/
def split (g : S4) (s : Fin 3) : Fin 4 :=
  let p := g 0
  let q := g s.succ
  if p = 0 then q else if q = 0 then p else ((univ.erase p).erase q).erase 0 |>.sum id

/-- The matrices of the five rows: the trivial one, the sign, the splittings into two pairs and the points,
each on the differences of basis vectors, and the last one times the sign. -/
def mat : ∀ j : Fin 5, S4 → Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt
  | 0 => fun _ => 1
  | 1 => fun g => Matrix.of fun _ _ => ((Equiv.Perm.sign g : ℤ) : GaussianInt)
  | 2 => fun g => Matrix.of fun (i k : Fin 2) => ((if split g k.castSucc = i.castSucc.succ then 1 else 0) -
      (if split g 2 = i.castSucc.succ then 1 else 0) : GaussianInt)
  | 3 => fun g => Matrix.of fun (i k : Fin 3) => ((if g k.castSucc = i.castSucc then 1 else 0) -
      (if g 3 = i.castSucc then 1 else 0) : GaussianInt)
  | 4 => fun g => Matrix.of fun (i k : Fin 3) => ((Equiv.Perm.sign g : ℤ) : GaussianInt) *
      ((if g k.castSucc = i.castSucc then 1 else 0) - (if g 3 = i.castSucc then 1 else 0) : GaussianInt)

/-- The five homomorphisms. -/
def hom (j : Fin 5) : S4 →* Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt where
  toFun := mat j
  map_one' := by revert j; decide +kernel
  map_mul' := by revert j; decide +kernel

/-- The rows of the character table of `S₄`. -/
def row (j : Fin 5) : Representation ℂ S4 (Fin (deg j) → ℂ) := lin (hom j)

lemma row_character (j : Fin 5) (g : S4) :
    (row j).character g = GaussianInt.toComplex (mat j g).trace := character_lin _ _

/-- They are all irreducible representations of `S₄`. -/
lemma rows_complete : Complete row := by
  refine complete hom ?_ ?_ ?_
  · change ∀ j, ∑ g, (mat j g).trace * star (mat j g).trace = _
    decide +kernel
  · change ∀ i j, (∀ g, (mat i g).trace = (mat j g).trace) → i = j
    decide +kernel
  · decide +kernel

/-- The class of the transpositions. -/
def swaps : ConjClasses S4 := ConjClasses.mk (Equiv.swap 0 1)

lemma mem_swaps (x : S4) : x ∈ swaps.carrier ↔ x.IsSwap := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, swaps, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
    rw [← hg, ← Equiv.swap_apply_apply]
    exact ⟨_, _, fun e => by simpa using g.injective e, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact Equiv.Perm.isConj_swap hab (by decide)

lemma card_swaps : Nat.card swaps.carrier = 6 := by
  have : Nat.card swaps.carrier = Nat.card {x : S4 // ∃ a b, a ≠ b ∧ x = Equiv.swap a b} :=
    Nat.card_congr (Equiv.subtypeEquivRight mem_swaps)
  rw [this, Nat.card_eq_fintype_card]
  decide +kernel

/-- The values at a transposition and the degrees. -/
lemma values : (∀ j, (row j).character (Equiv.swap 0 1) = (![1, -1, 0, 1, -1] : Fin 5 → ℂ) j) ∧
    ∀ j, (row j).character 1 = (![1, 1, 2, 3, 3] : Fin 5 → ℂ) j := by
  have a : ∀ j, (mat j (Equiv.swap 0 1)).trace = ((![1, -1, 0, 1, -1] : Fin 5 → ℤ) j : GaussianInt) := by
    decide +kernel
  have b : ∀ j, (mat j 1).trace = ((![1, 1, 2, 3, 3] : Fin 5 → ℤ) j : GaussianInt) := by decide +kernel
  constructor <;> intro j
  · rw [row_character, a, map_intCast]; fin_cases j <;> simp
  · rw [row_character, b, map_intCast]; fin_cases j <;> simp

/-- Certifies `grp.rows.many-factors.proof`. The formula, and the four swaps: the transpositions are a class
with `6` elements, the table of `S₄` has a complete list of rows with the stated degrees and values, the sum
of the formula is `120`, and this is the number of the `6⁴ = 1296` ways that bring the cards back in order.
Four swaps give an even arrangement; there are `12` of them, and `1296 = 12 · 108`. -/
theorem many_factors :
    (∀ {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι] {X : ι → Type*}
      [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, FiniteDimensional ℂ (X j)]
      {τ : ∀ j, Representation ℂ G (X j)}, Complete τ → ∀ {k : ℕ}, 1 ≤ k →
      ∀ (C : Fin k → ConjClasses G) (c : Fin k → G), (∀ i, c i ∈ (C i).carrier) → ∀ h : G,
      (Nat.card {x : Fin k → G // (∀ i, x i ∈ (C i).carrier) ∧ (List.ofFn x).prod = h} : ℂ) =
        (∏ i, (Nat.card (C i).carrier : ℂ)) / Nat.card G *
          ∑ j, (∏ i, (τ j).character (c i)) * conj ((τ j).character h) / (τ j).character 1 ^ (k - 1)) ∧
    ((∀ x : S4, x ∈ swaps.carrier ↔ x.IsSwap) ∧ Nat.card swaps.carrier = 6) ∧
    (Complete row ∧
      (∀ j, (row j).character (Equiv.swap 0 1) = (![1, -1, 0, 1, -1] : Fin 5 → ℂ) j) ∧
      ∀ j, (row j).character 1 = (![1, 1, 2, 3, 3] : Fin 5 → ℂ) j) ∧
    (6 : ℂ) ^ 4 / 24 * (1 + 1 + 0 + 3 / 27 + 3 / 27) = 120 ∧
    Nat.card {x : Fin 4 → S4 // ∀ i, (x i).IsSwap} = 1296 ∧
    Nat.card {x : Fin 4 → S4 // (∀ i, (x i).IsSwap) ∧ (List.ofFn x).prod = 1} = 120 ∧
    (∀ x : Fin 4 → S4, (∀ i, (x i).IsSwap) → (List.ofFn x).prod ∈ alternatingGroup (Fin 4)) ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧ 1296 = 12 * 108 := by
  refine ⟨fun H _ hk C c hc h => formula H hk C c hc h, ⟨mem_swaps, card_swaps⟩, ⟨rows_complete, values⟩,
    by norm_num, ?_, ?_, ?_, ?_, by norm_num⟩
  · have e : {x : Fin 4 → S4 // ∀ i, (x i).IsSwap} ≃ (Fin 4 → swaps.carrier) :=
      (Equiv.subtypeEquivRight fun (x : Fin 4 → S4) => forall_congr' fun i => (mem_swaps (x i)).symm).trans
        (Equiv.subtypePiEquivPi (p := fun _ x => x ∈ swaps.carrier))
    rw [Nat.card_congr e, Nat.card_fun, card_swaps, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  · have f := formula rows_complete (k := 4) (by norm_num) (fun _ => swaps) (fun _ => Equiv.swap 0 1)
      (fun _ => ConjClasses.mem_carrier_iff_mk_eq.mpr rfl) 1
    simp only [mem_swaps, card_swaps, values.1, values.2, prod_const, card_univ, Fintype.card_fin] at f
    have order : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide +kernel
    rw [order, Fin.sum_univ_five] at f
    have : (Nat.card {x : Fin 4 → S4 // (∀ i, (x i).IsSwap) ∧ (List.ofFn x).prod = 1} : ℂ) = 120 := by
      rw [f]; simp; norm_num [map_ofNat (starRingEnd ℂ)]
    exact_mod_cast this
  · intro x hx
    rw [Equiv.Perm.mem_alternatingGroup, map_list_prod, List.map_ofFn, List.prod_ofFn]
    have (i : Fin 4) : (Equiv.Perm.sign (x i)) = -1 := (hx i).sign_eq
    simp only [Function.comp_apply, this]
    decide
  · rw [Nat.card_eq_fintype_card]; decide +kernel

end Arche.Lessons.Next.N11Rows.ManyFactors
