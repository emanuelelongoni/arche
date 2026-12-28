import Arche.Lessons.Astra.ClaimsSmallGroups1.Rules

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Iso

open Arche.Lessons.Astra.ClaimsSmallGroups1.Rules

variable {r s : ℕ}

private def bit (i : Fin r) : V r := Pi.single i 1

private lemma diag (i : Fin r) :
    input (bit i) (bit i) = Pi.single (Sum.inl i : Idx r) 1 := by
  funext k
  cases k with
  | inl j =>
    simp [input, bit, Pi.single_apply]
  | inr p =>
    have := p.property
    simp [input, bit, Pi.single_apply]
    grind

private lemma above (p : Pair r) :
    input (bit p.val.1) (bit p.val.2) = 0 := by
  funext k
  have := p.property
  cases k with
  | inl j =>
    simp [input, bit, Pi.single_apply]
    grind
  | inr q =>
    have hq := q.property
    simp [input, bit, Pi.single_apply]
    grind

private lemma below (p : Pair r) :
    input (bit p.val.2) (bit p.val.1) = Pi.single (Sum.inr p : Idx r) 1 := by
  funext k
  have := p.property
  cases k with
  | inl j =>
    simp [input, bit, Pi.single_apply]
    grind
  | inr q =>
    have he : q = p ↔ q.val.1 = p.val.1 ∧ q.val.2 = p.val.2 :=
      Subtype.ext_iff.trans Prod.ext_iff
    simp [input, bit, Pi.single_apply, he]
    grind

private lemma generate (P : (Idx r → ZMod 2) → Prop) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hd : ∀ v, P (input v v)) :
    ∀ x, P x := by
  have hb (i : Idx r) : P (Pi.single i 1) := by
    cases i with
    | inl i => rw [← diag]; apply hd
    | inr p =>
      let a := bit p.val.1
      let b := bit p.val.2
      have hh := ha _ _ (ha _ _ (hd (a+b)) (hd a)) (hd b)
      rw [left, right, right, show input a b = 0 from above p, add_zero,
        show input b a = Pi.single (Sum.inr p : Idx r) 1 from below p] at hh
      convert hh using 1
      conv_rhs => rw [add_right_comm (input a a), twice, zero_add, add_assoc, twice, add_zero]
  intro x
  have hs (t : Finset (Idx r)) : P (∑ i ∈ t, Pi.single i (x i)) := by
    induction t using Finset.induction_on with
    | empty => simpa
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      refine ha _ _ ?_ ih
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (x i) with h|h
      · simpa [h] using h0
      · rw [h]; exact hb i
  have hx : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hx]
  exact hs _
#check Submonoid.closure_induction
#check Finite.surjective_of_injective
#check LinearEquiv.ofBijective
