import Arche.Developments.WhichHand.Claim2
import Arche.Developments.WhichHand.Claim7
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim8

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function
open Claim2 (Picks picks_bot)
open Claim7 (opOf opOf_iso_iff)

/-!
Certificate for the claim `m8` of `dev.logic.sentences.symmetry.which-hand`: the problem "A clock with
eight hours". The hours are the integers modulo 8.
-/

/-- The clock with the one sign `+`. -/
def clock : Str (Op False False) (ZMod 8) := opOf fun x y => x + y

/-- The formula `x + x = x`. -/
def f0 : Formula (Op False False) := .eq (plus (.var 0) (.var 0)) (.var 0)

/-- The formula `(x + x) + (x + x) = x + x`, and not `x + x = x`. -/
def f4 : Formula (Op False False) :=
  .and (.eq (plus (plus (.var 0) (.var 0)) (plus (.var 0) (.var 0))) (plus (.var 0) (.var 0))) f0.not

/-- The formula `¬ ∃ y, y + y = x`. -/
def fOdd : Formula (Op False False) := .not (.ex 1 (.eq (plus (.var 1) (.var 1)) (.var 0)))

/-- The denials of the three others. -/
def f2 : Formula (Op False False) := .and (.and f0.not f4.not) fOdd.not

theorem picks_f0 : Picks clock f0 {0} := by
  refine ⟨fun z => by simp [f0, Formula.free, vars_plus, Term.vars], fun a => ?_⟩
  change a 0 + a 0 = a 0 ↔ a 0 = 0
  simp

theorem picks_f4 : Picks clock f4 {4} := by
  refine ⟨fun z => by simp [f4, f0, Formula.not, Formula.free, vars_plus, Term.vars], fun a => ?_⟩
  change (a 0 + a 0 + (a 0 + a 0) = a 0 + a 0 ∧ ¬ a 0 + a 0 = a 0) ↔ a 0 = 4
  generalize a 0 = x
  revert x
  decide

theorem picks_fOdd : Picks clock fOdd {1, 3, 5, 7} := by
  refine ⟨fun z => by simp [fOdd, Formula.not, Formula.free, vars_plus, Term.vars], fun a => ?_⟩
  change (¬ ∃ y : ZMod 8, y + y = a 0) ↔ a 0 = 1 ∨ a 0 = 3 ∨ a 0 = 5 ∨ a 0 = 7
  generalize a 0 = x
  revert x
  decide

theorem picks_f2 : Picks clock f2 {2, 6} := by
  have h := (picks_f0.not.and picks_f4.not).and picks_fOdd.not
  refine ⟨h.1, fun a => (h.2 a).trans ?_⟩
  change ((¬ a 0 = 0 ∧ ¬ a 0 = 4) ∧ ¬ (a 0 = 1 ∨ a 0 = 3 ∨ a 0 = 5 ∨ a 0 = 7)) ↔ a 0 = 2 ∨ a 0 = 6
  generalize a 0 = x
  revert x
  decide

/-- Multiplication by `k` with `k · k = 1` is a symmetry: doing it twice leads back. -/
theorem times_iso {k : ZMod 8} (hk : k * k = 1) : IsIso clock clock fun x => k * x :=
  opOf_iso_iff.2 ⟨Involutive.bijective fun x => by rw [← mul_assoc, hk, one_mul],
    fun x y => mul_add k x y⟩

/-- The number of the piece in which an hour lies: `{0}`, `{4}`, `{2, 6}`, `{1, 3, 5, 7}`. -/
def piece (x : ZMod 8) : Fin 4 :=
  if x = 0 then 0 else if x = 4 then 1 else if x = 2 ∨ x = 6 then 2 else 3

/-- The union of the pieces with the numbers in `T`. -/
def union (T : Finset (Fin 4)) : Set (ZMod 8) := {x | piece x ∈ T}

theorem union_injective : Injective union := by
  intro T T' h
  ext i
  obtain ⟨x, rfl⟩ : ∃ x, piece x = i := by revert i; decide
  exact Set.ext_iff.1 h x

/-- Two hours of one piece are exchanged by a symmetry. -/
theorem same_piece {D : Set (ZMod 8)} (hD : ∀ h, IsIso clock clock h → ∀ x, x ∈ D ↔ h x ∈ D)
    {x y : ZMod 8} (hxy : piece x = piece y) : x ∈ D ↔ y ∈ D := by
  have h : ∀ x y : ZMod 8, piece x = piece y → ∃ k : ZMod 8, k * k = 1 ∧ k * x = y := by decide
  obtain ⟨k, hk, rfl⟩ := h x y hxy
  exact hD _ (times_iso hk) x

theorem picks_piece (i : Fin 4) : ∃ φ, Picks clock φ {x | piece x = i} := by
  have h : ∀ x : ZMod 8, (piece x = 0 ↔ x = 0) ∧ (piece x = 1 ↔ x = 4) ∧
      (piece x = 2 ↔ x = 2 ∨ x = 6) ∧ (piece x = 3 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) := by decide
  fin_cases i
  · exact ⟨f0, picks_f0.1, fun a => (picks_f0.2 a).trans (h _).1.symm⟩
  · exact ⟨f4, picks_f4.1, fun a => (picks_f4.2 a).trans (h _).2.1.symm⟩
  · exact ⟨f2, picks_f2.1, fun a => (picks_f2.2 a).trans (h _).2.2.1.symm⟩
  · exact ⟨fOdd, picks_fOdd.1, fun a => (picks_fOdd.2 a).trans (h _).2.2.2.symm⟩

theorem picks_union (T : Finset (Fin 4)) : ∃ φ, Picks clock φ (union T) := by
  induction T using Finset.induction_on with
  | empty =>
    have h : Picks clock .bot ∅ := picks_bot
    exact ⟨.bot, h.1, fun a => (h.2 a).trans (by simp [union])⟩
  | insert i T _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hψ⟩ := picks_piece i
    refine ⟨.or ψ φ, (hψ.or hφ).1, fun a => ((hψ.or hφ).2 a).trans ?_⟩
    simp [union]

/-- A set that every symmetry respects is a union of pieces. -/
theorem eq_union {D : Set (ZMod 8)} (hD : ∀ h, IsIso clock clock h → ∀ x, x ∈ D ↔ h x ∈ D) :
    ∃ T, union T = D := by
  classical
  refine ⟨Finset.univ.filter fun i => ∃ x ∈ D, piece x = i, ?_⟩
  ext y
  simp only [union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, h⟩ => (same_piece hD h).1 hx, fun hy => ⟨y, hy, rfl⟩⟩

theorem definable_iff_union (D : Set (ZMod 8)) :
    DefinableSet clock D ↔ D ∈ Set.range union := by
  constructor
  · exact fun hD => eq_union fun h hh x => invariant_set hD hh x
  · rintro ⟨T, rfl⟩
    exact (picks_union T).choose_spec.definable

/-- The claim `m8`. -/
theorem certificate :
    -- 1. multiplication by 3, by 5 and by 7 are symmetries, and each done twice leads back
    ((∀ k ∈ ({3, 5, 7} : Set (ZMod 8)), k * k = 1 ∧ IsIso clock clock fun x => k * x)) ∧
    -- 2. the hours that some symmetry carries to 1, and those that some symmetry carries to 2
    ({x | ∃ h, IsIso clock clock h ∧ h x = 1} = ({1, 3, 5, 7} : Set (ZMod 8)) ∧
      {x | ∃ h, IsIso clock clock h ∧ h x = 2} = ({2, 6} : Set (ZMod 8))) ∧
    -- 3. the four sets are defined by the given formulas, in which only `x` is free
    ((f0.free ⊆ {0} ∧ ∀ a, f0.Holds clock a ↔ a 0 ∈ ({0} : Set (ZMod 8))) ∧
      (f4.free ⊆ {0} ∧ ∀ a, f4.Holds clock a ↔ a 0 ∈ ({4} : Set (ZMod 8))) ∧
      (fOdd.free ⊆ {0} ∧ ∀ a, fOdd.Holds clock a ↔ a 0 ∈ ({1, 3, 5, 7} : Set (ZMod 8))) ∧
      f2.free ⊆ {0} ∧ ∀ a, f2.Holds clock a ↔ a 0 ∈ ({2, 6} : Set (ZMod 8))) ∧
    -- there are exactly 16 definable subsets, of 256
    ({D : Set (ZMod 8) | DefinableSet clock D}.ncard = 16 ∧ Nat.card (Set (ZMod 8)) = 256) ∧
    -- and there is no other obstacle than the symmetries
    ∀ D : Set (ZMod 8), DefinableSet clock D ↔ ∀ h, IsIso clock clock h → h '' D = D := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨picks_f0, picks_f4, picks_fOdd, picks_f2⟩, ⟨?_, ?_⟩, fun D =>
    ⟨fun hD h hh => ?_, fun H => ?_⟩⟩
  · rintro k (rfl | rfl | rfl) <;> exact ⟨by decide, times_iso (by decide)⟩
  · ext x
    constructor
    · rintro ⟨h, hh, h1⟩
      exact (invariant_set picks_fOdd.definable hh x).2 (Or.inl h1)
    · intro hx
      have : ∀ x : ZMod 8, x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 → x * x = 1 := by decide
      exact ⟨_, times_iso (this x hx), this x hx⟩
  · ext x
    constructor
    · rintro ⟨h, hh, h1⟩
      exact (invariant_set picks_f2.definable hh x).2 (Or.inl h1)
    · rintro (rfl | rfl)
      · exact ⟨_, times_iso (k := 1) (by decide), by decide⟩
      · exact ⟨_, times_iso (k := 3) (by decide), by decide⟩
  · have h : {D : Set (ZMod 8) | DefinableSet clock D} = Set.range union :=
      Set.ext definable_iff_union
    rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ union_injective, Set.ncard_univ]
    simp
  · rw [Nat.card_eq_fintype_card, Fintype.card_set, ZMod.card]
    norm_num
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (invariant_set hD hh x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ := hh.bij.surjective y
      exact ⟨x, (invariant_set hD hh x).2 hy, rfl⟩
  · rw [definable_iff_union]
    refine eq_union fun h hh x => ⟨fun hx => H h hh ▸ Set.mem_image_of_mem h hx, fun hx => ?_⟩
    rw [← H h hh] at hx
    obtain ⟨y, hy, e⟩ := hx
    exact hh.bij.injective e ▸ hy

end Arche.Developments.WhichHand.Claim8
