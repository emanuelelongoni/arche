import Arche.Lessons.Next.N6Sides.Completion

/-!
# The lattice of all lower sets does not embed in each complete lattice around `P`
-/

namespace Arche.Lessons.Next.N6Sides.CompletionLowerSets

open Set Completion

universe u

/-- The set `D(P)` of all lower sets of `P`, ordered by inclusion. -/
abbrev D (P : Type u) [PartialOrder P] : Type u :=
  {A : Set P // ∀ a ∈ A, ∀ b, b ≤ a → b ∈ A}

/-- The lower set `↓x`. -/
def low {P : Type u} [PartialOrder P] (x : P) : D P := ⟨Iic x, fun _ ha _ hb => le_trans hb ha⟩

/-- The numbers `1, 2, 3, 6` with divisibility. -/
abbrev Six : Type := Dv {1, 2, 3, 6}

/-- The elements of `Six`. -/
def s1 : Six := ⟨1, by decide⟩
@[inherit_doc s1] def s2 : Six := ⟨2, by decide⟩
@[inherit_doc s1] def s3 : Six := ⟨3, by decide⟩
@[inherit_doc s1] def s6 : Six := ⟨6, by decide⟩

/-- Step 1: `Six` is a complete lattice, as the set of the divisors of `6`. -/
noncomputable instance : CompleteLattice Six :=
  Dv.completeLattice 6 fun d => by
    have : ({1, 2, 3, 6} : Finset ℕ) = Nat.divisors 6 := by decide
    rw [this, Nat.mem_divisors]; simp

/-- Step 1: the six lower sets. -/
theorem lower_iff (A : Set Six) : (∀ a ∈ A, ∀ b, b ≤ a → b ∈ A) ↔
    A = ∅ ∨ A = {s1} ∨ A = {s1, s2} ∨ A = {s1, s3} ∨ A = {s1, s2, s3} ∨ A = univ := by
  obtain ⟨F, rfl⟩ := exists_finset A
  have key : ∀ F : Finset Six, (∀ a ∈ F, ∀ b, b ≤ a → b ∈ F) ↔
      F = ∅ ∨ F = {s1} ∨ F = {s1, s2} ∨ F = {s1, s3} ∨ F = {s1, s2, s3} ∨
        F = Finset.univ := by decide
  simp only [← Finset.coe_empty, ← Finset.coe_singleton, ← Finset.coe_insert,
    ← Finset.coe_univ, Finset.coe_inj, Finset.mem_coe]
  exact key F

/-- Step 1: the six lower sets are different, so `D(P)` has six elements. -/
theorem card_D : Nat.card (D Six) = 6 := by
  let e : D Six ≃ {F : Finset Six // ∀ a ∈ F, ∀ b, b ≤ a → b ∈ F} :=
    { toFun := fun A => ⟨A.1.toFinite.toFinset, by simpa using A.2⟩
      invFun := fun F => ⟨(F.1 : Set Six), by simpa using F.2⟩
      left_inv := fun A => by simp
      right_inv := fun F => by simp }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- **cat.sides.false-lower-sets.witness.** -/
theorem falseLowerSets :
    -- the refuted claim, for ordered sets and complete lattices in `Type`
    (¬ ∀ (P : Type) [PartialOrder P] (L : Type) [CompleteLattice L] (j : P → L), IsEmb j →
      ∃ f : D P → L, IsEmb f) ∧
    -- Step 1
    (∀ S : Set Six, (∃ s, IsLUB S s) ∧ ∃ i, IsGLB S i) ∧
    IsEmb (id : Six → Six) ∧
    (∀ A : Set Six, (∀ a ∈ A, ∀ b, b ≤ a → b ∈ A) ↔
      A = ∅ ∨ A = {s1} ∨ A = {s1, s2} ∨ A = {s1, s3} ∨ A = {s1, s2, s3} ∨ A = univ) ∧
    Nat.card (D Six) = 6 ∧ Nat.card Six = 4 ∧ (¬ ∃ f : D Six → Six, IsEmb f) ∧
    -- Step 2
    IsLUB {s2, s3} s6 ∧
    (∃ B : D Six, B.1 = {s1, s2, s3} ∧ low s2 ≤ B ∧ low s3 ≤ B ∧ B < low s6) ∧
    ¬ IsLUB {low s2, low s3} (low s6) ∧
    lowerBounds (upperBounds {s1, s2, s3}) = (univ : Set Six) ∧ (univ : Set Six) = Iic s6 := by
  have h4 : Nat.card Six = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hid : IsEmb (id : Six → Six) := fun _ _ => Iff.rfl
  have hno : ¬ ∃ f : D Six → Six, IsEmb f := by
    rintro ⟨f, hf⟩
    have hi : Function.Injective f := fun a b h =>
      le_antisymm ((hf a b).2 h.le) ((hf b a).2 h.ge)
    have := Nat.card_le_card_of_injective f hi
    rw [card_D, h4] at this
    omega
  have hl : ∀ x : Six, (x ≤ s2 → x = s1 ∨ x = s2 ∨ x = s3) ∧ (x ≤ s3 → x = s1 ∨ x = s2 ∨ x = s3) ∧
      x ≤ s6 ∧ (s2 ≤ x → s3 ≤ x → x = s6) := by decide
  have h23 : s2 ≤ s6 ∧ s3 ≤ s6 ∧ s6 ≠ s1 ∧ s6 ≠ s2 ∧ s6 ≠ s3 := by decide
  have hu : (univ : Set Six) = Iic s6 := (Set.eq_univ_of_forall fun x => (hl x).2.2.1).symm
  let B : D Six := ⟨{s1, s2, s3}, (lower_iff _).2 (by simp)⟩
  have hB2 : low s2 ≤ B := fun x hx => (hl x).1 hx
  have hB3 : low s3 ≤ B := fun x hx => (hl x).2.1 hx
  have hB6 : ¬ low s6 ≤ B := fun h => by
    have : s6 ∈ ({s1, s2, s3} : Set Six) := h (show s6 ∈ Iic s6 from le_refl s6)
    simp only [mem_insert_iff, mem_singleton_iff] at this
    tauto
  refine ⟨fun h => hno (h Six Six id hid), fun S => ⟨⟨_, isLUB_sSup S⟩, _, isGLB_sInf S⟩, hid,
    lower_iff, card_D, h4, hno, ⟨?_, ?_⟩, ⟨B, rfl, hB2, hB3, ?_⟩, ?_, ?_, hu⟩
  · rintro x (rfl | rfl)
    exacts [h23.1, h23.2.1]
  · intro x hx
    exact ((hl x).2.2.2 (hx (by simp)) (hx (by simp))).ge
  · exact lt_of_le_not_ge (fun x _ => (hl x).2.2.1) hB6
  · intro h
    refine hB6 (h.2 ?_)
    rintro x (rfl | rfl)
    exacts [hB2, hB3]
  · refine eq_univ_of_forall fun x u hu' => ?_
    rw [(hl u).2.2.2 (hu' (by simp)) (hu' (by simp))]
    exact (hl x).2.2.1

end Arche.Lessons.Next.N6Sides.CompletionLowerSets
