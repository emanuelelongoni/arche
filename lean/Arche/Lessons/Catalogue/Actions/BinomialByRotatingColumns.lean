import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-! The congruence `C(pa, pb) ≡ C(a, b)` modulo a prime `p`, by rotating the columns of a board. -/

namespace Arche.Lessons.Catalogue.Actions.BinomialByRotatingColumns

open Finset MulAction
open scoped Pointwise

/-- `a` columns, each with the residues modulo `p` as its places. -/
abbrev Board (p a : ℕ) := Fin a × ZMod p

/-- The cyclic group of order `p`, written multiplicatively. -/
abbrev Turns (p : ℕ) := Multiplicative (ZMod p)

/-- The subsets with `n` elements. -/
abbrev Picks (α : Type) (n : ℕ) := {A : Finset α // A.card = n}

variable {p a : ℕ}

/-- `t` moves the place `c` of each column to the place `c + t`. -/
instance boardAction : MulAction (Turns p) (Board p a) where
  smul t s := (s.1, s.2 + t.toAdd)
  one_smul s := Prod.ext rfl (add_zero s.2)
  mul_smul t u s := Prod.ext rfl (by
    change s.2 + (t.toAdd + u.toAdd) = s.2 + u.toAdd + t.toAdd
    ring)

lemma turn_apply (t : Turns p) (i : Fin a) (c : ZMod p) :
    t • ((i, c) : Board p a) = (i, c + t.toAdd) := rfl

/-- The action on the subsets with `n` elements, element by element. -/
instance picksAction {n : ℕ} : MulAction (Turns p) (Picks (Board p a) n) where
  smul t A := ⟨t • A.1, (card_smul_finset _ _).trans A.2⟩
  one_smul A := Subtype.ext (one_smul (Turns p) A.1)
  mul_smul t u A := Subtype.ext (mul_smul t u A.1)

variable [hp : Fact p.Prime]

/-- The union of the columns with index in `C`. -/
def columns (p : ℕ) [Fact p.Prime] (C : Finset (Fin a)) : Finset (Board p a) := C ×ˢ univ

lemma mem_columns (C : Finset (Fin a)) (i : Fin a) (c : ZMod p) :
    ((i, c) : Board p a) ∈ columns p C ↔ i ∈ C := by simp [columns]

lemma columns_card (C : Finset (Fin a)) : (columns p C).card = p * C.card := by
  simp [columns, ZMod.card, mul_comm]

/-- A union of columns is carried to itself. -/
lemma columns_fixed (C : Finset (Fin a)) (t : Turns p) : t • columns p C = columns p C := by
  apply eq_of_subset_of_card_le _ (card_smul_finset _ _).ge
  rw [smul_finset_def]
  apply image_subset_iff.mpr
  rintro ⟨i, c⟩ h
  rw [turn_apply, mem_columns]
  exact (mem_columns C i c).mp h

/-- A fixed subset contains the whole column of each of its elements. -/
lemma whole_column {A : Finset (Board p a)} (fix : ∀ t : Turns p, t • A = A) {i : Fin a}
    {c : ZMod p} (h : (i, c) ∈ A) (d : ZMod p) : (i, d) ∈ A := by
  have h' := smul_mem_smul_finset (a := Multiplicative.ofAdd (d - c)) h
  rw [fix, turn_apply] at h'
  simpa using h'

/-- The fixed subsets with `pb` elements are the unions of `b` columns. -/
lemma fixed_count (b : ℕ) :
    Nat.card (fixedPoints (Turns p) (Picks (Board p a) (p * b))) = a.choose b := by
  classical
  let f : Picks (Fin a) b → fixedPoints (Turns p) (Picks (Board p a) (p * b)) := fun C =>
    ⟨⟨columns p C.1, by rw [columns_card, C.2]⟩, fun t => Subtype.ext (columns_fixed C.1 t)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro C D e
      have e : columns p C.1 = columns p D.1 := congrArg (fun z => z.1.1) e
      apply Subtype.ext
      ext i
      rw [← mem_columns (p := p) C.1 i 0, e, mem_columns]
    · rintro ⟨⟨A, hA⟩, fix⟩
      have fix (t : Turns p) : t • A = A := congrArg Subtype.val (fix t)
      let C : Finset (Fin a) := univ.filter fun i => (i, (0 : ZMod p)) ∈ A
      have e : columns p C = A := by
        ext ⟨i, c⟩
        rw [mem_columns]
        simp only [C, mem_filter, mem_univ, true_and]
        exact ⟨fun h => whole_column fix h c, fun h => whole_column fix h 0⟩
      have size : C.card = b := by
        have := columns_card (p := p) C
        rw [e, hA] at this
        exact (Nat.eq_of_mul_eq_mul_left hp.out.pos this).symm
      exact ⟨⟨C, size⟩, Subtype.ext (Subtype.ext e)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp [Picks, Nat.card_eq_fintype_card, Fintype.card_finset_len]

lemma step (a b : ℕ) : (p * a).choose (p * b) ≡ a.choose b [MOD p] := by
  have group : IsPGroup p (Turns p) := IsPGroup.of_card (n := 1) (by
    simp [Nat.card_eq_fintype_card, ZMod.card])
  have count : Nat.card (Picks (Board p a) (p * b)) = (p * a).choose (p * b) := by
    simp [Picks, Nat.card_eq_fintype_card, Fintype.card_finset_len, ZMod.card, mul_comm]
  rw [← count, ← fixed_count (p := p) b]
  exact group.card_modEq_card_fixedPoints _

/-- Atom: `grp.actions.lucas-congruence.proof-rotate-the-columns`. -/
theorem binomial_congruence (p : ℕ) (hp : p.Prime) :
    (∀ a b : ℕ, b ≤ a → (p * a).choose (p * b) ≡ a.choose b [MOD p]) ∧
    (∀ k m : ℕ, 1 ≤ m → (p ^ k * m).choose (p ^ k) ≡ m [MOD p]) ∧
    (∀ k m : ℕ, 1 ≤ m → m.Coprime p → ((p ^ k * m).choose (p ^ k)).Coprime p) := by
  have : Fact p.Prime := ⟨hp⟩
  have power (k m : ℕ) : (p ^ k * m).choose (p ^ k) ≡ m [MOD p] := by
    induction k with
    | zero => simp [Nat.ModEq.refl]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (step _ _).trans ih
  refine ⟨fun a b _ => step a b, fun k m _ => power k m, fun k m _ h => ?_⟩
  change Nat.gcd _ p = 1
  rw [(power k m).gcd_eq]
  exact h

end Arche.Lessons.Catalogue.Actions.BinomialByRotatingColumns
