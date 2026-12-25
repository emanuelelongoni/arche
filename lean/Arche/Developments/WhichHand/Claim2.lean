import Arche.Lessons.First.W1Sentences.Symmetry

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim2

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m2` of `dev.logic.sentences.symmetry.which-hand`, stated in the section
"What can be pointed at", and lemmas on definable sets that the other certificates of this folder use.

`DefinableSet S D` is the notion of the atom `logic.sentences.definable`: a formula with at most one free
variable is true exactly for the elements of `D`. An element `m` is definable if the set `{m}` is.
`opStr True c R` is the ring `R` with `+` and `·`, and with `0` and `1` if `c` holds.
-/

section tools
universe u v w
variable {L : Language.{u, v}} {M : Type w} [Nonempty M] {S : Str L M}

/-- The formula `φ`, with no other free variable than number `0`, picks out `D`. -/
def Picks (S : Str L M) (φ : Formula L) (D : Set M) : Prop :=
  φ.free ⊆ {0} ∧ ∀ a : ℕ → M, φ.Holds S a ↔ a 0 ∈ D

theorem Picks.definable {φ : Formula L} {D : Set M} (h : Picks S φ D) : DefinableSet S D :=
  (definableSet_iff S D).2 ⟨φ, 0, h.1, fun a => (h.2 a).symm⟩

omit [Nonempty M] in
theorem Picks.or {φ ψ : Formula L} {D E : Set M} (h : Picks S φ D) (k : Picks S ψ E) :
    Picks S (.or φ ψ) (D ∪ E) :=
  ⟨Set.union_subset h.1 k.1, fun a => or_congr (h.2 a) (k.2 a)⟩

omit [Nonempty M] in
theorem Picks.and {φ ψ : Formula L} {D E : Set M} (h : Picks S φ D) (k : Picks S ψ E) :
    Picks S (.and φ ψ) (D ∩ E) :=
  ⟨Set.union_subset h.1 k.1, fun a => and_congr (h.2 a) (k.2 a)⟩

omit [Nonempty M] in
theorem Picks.not {φ : Formula L} {D : Set M} (h : Picks S φ D) : Picks S φ.not Dᶜ :=
  ⟨Set.union_subset h.1 (Set.empty_subset _), fun a => imp_congr (h.2 a) Iff.rfl⟩

omit [Nonempty M] in
theorem picks_bot : Picks S (.bot : Formula L) ∅ := ⟨Set.empty_subset _, fun _ => Iff.rfl⟩

end tools

/-- The formula `∃ z, y = x + z · z`, with `x`, `y`, `z` numbered `0`, `1`, `2`. -/
def leF : Formula (Op True False) := .ex 2 (.eq (.var 1) (plus (.var 0) (Symmetry.sq 2)))

theorem leF_free : leF.free = {0, 1} := by
  ext z
  simp only [leF, Symmetry.sq, Formula.free, vars_plus, vars_times, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_insert_iff]
  omega

theorem le_iff_square (x y : ℝ) : x ≤ y ↔ ∃ z, y = x + z * z := by
  constructor
  · intro h
    exact ⟨√(y - x), by rw [Real.mul_self_sqrt (sub_nonneg.2 h)]; ring⟩
  · rintro ⟨z, rfl⟩
    linarith [mul_self_nonneg z]

theorem holds_leF (a : ℕ → ℝ) : leF.Holds (opStr True False ℝ) a ↔ a 0 ≤ a 1 := by
  simp only [le_iff_square, leF, Symmetry.sq, Formula.Holds, value_plus, value_times, Term.value, update_self,
    update_of_ne (show (0 : ℕ) ≠ 2 by decide), update_of_ne (show (1 : ℕ) ≠ 2 by decide)]

/-- The claim `m2`. -/
theorem certificate :
    -- in `(ℕ, <)` the number `0` is defined by `¬ ∃ y, y < x`, and every single number is definable
    ((Formula.not (.ex 1 (ltF 1 0))).free = {0} ∧
      (∀ a, (Formula.not (.ex 1 (ltF 1 0))).Holds (ordStr ℕ) a ↔ a 0 = 0) ∧
      ∀ n : ℕ, DefinableSet (ordStr ℕ) {n}) ∧
    -- in `ℝ` with `+` and `·`: `x ≤ y` exactly if there is `z` with `y = x + z · z`; the formula says
    -- this, and so the order is a definable set of pairs
    ((∀ x y : ℝ, x ≤ y ↔ ∃ z, y = x + z * z) ∧ leF.free = {0, 1} ∧
      (∀ a, leF.Holds (opStr True False ℝ) a ↔ a 0 ≤ a 1) ∧
      Definable (opStr True False ℝ) {m : Fin 2 → ℝ | m 0 ≤ m 1}) ∧
    -- in `ℂ` with `0`, `1`, `+`, `·` the formula `x · x + 1 = 0` defines the set `{i, -i}`
    ((∀ z : ℂ, z ∈ ({Complex.I, -Complex.I} : Set ℂ) ↔ z * z + 1 = 0) ∧
      (∀ a, (Formula.eq (plus (Symmetry.sq 0) (.app (OpFn.one trivial) ![]))
          (.app (OpFn.zero trivial) ![])).Holds (opStr True True ℂ) a ↔
        a 0 ∈ ({Complex.I, -Complex.I} : Set ℂ)) ∧
      DefinableSet (opStr True True ℂ) {Complex.I, -Complex.I}) := by
  refine ⟨⟨?_, nat_order.1, nat_order.2.1⟩, ⟨le_iff_square, leF_free, holds_leF, leF,
    fun i => i, Fin.val_injective, ?_, fun m => ?_⟩, complex_roots, complex_numbers.1,
    complex_numbers.2.1⟩
  · ext z
    simp only [Formula.not, Formula.free, free_ltF, Set.mem_sdiff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
    omega
  · rw [leF_free]
    rintro z (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_assignment (x := fun i : Fin 2 => (i : ℕ)) Fin.val_injective m
      exact ⟨a, ha, (holds_leF a).2 (by rw [show a 0 = m 0 from ha 0, show a 1 = m 1 from ha 1]
                                        exact h)⟩
    · rintro ⟨a, ha, h⟩
      have h1 := (holds_leF a).1 h
      rwa [show a 0 = m 0 from ha 0, show a 1 = m 1 from ha 1] at h1

end Arche.Developments.WhichHand.Claim2
