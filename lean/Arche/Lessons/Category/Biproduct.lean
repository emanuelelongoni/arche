import Mathlib.CategoryTheory.Preadditive.Basic
import Arche.Lessons.Category.PairCodes

/-! The prose composite g f is f ≫ g. -/

open CategoryTheory
open Arche.PairCodes (Binary)

universe v u

namespace Arche.Lessons.Category.Biproduct

variable {C : Type u} [Category.{v} C] {A B S P : C}

/-- cat.biproduct.coproduct. Maps out of S are specified on the injections. -/
def Cobinary (i : A ⟶ S) (j : B ⟶ S) : Prop :=
  ∀ (Z : C) (f : A ⟶ Z) (g : B ⟶ Z), ∃! u : S ⟶ Z, i ≫ u = f ∧ j ≫ u = g

/-- cat.biproduct.additive. The three existence conditions beyond preadditivity. -/
structure Additive (C : Type u) [Category.{v} C] [Preadditive C] : Prop where
  zero : ∃ Z : C, (∀ X : C, ∃! _f : X ⟶ Z, True) ∧ (∀ X : C, ∃! _f : Z ⟶ X, True)
  product : ∀ A B : C, ∃ (P : C) (p : P ⟶ A) (q : P ⟶ B), Binary p q
  coproduct : ∀ A B : C, ∃ (S : C) (i : A ⟶ S) (j : B ⟶ S), Cobinary i j

variable [Preadditive C]

/-- cat.biproduct.comparison.proof, step 1. Cancel a copy of the composite g 0. -/
theorem absorb_left (X : C) (g : A ⟶ B) : (0 : X ⟶ A) ≫ g = 0 := by
  apply add_left_cancel (a := (0 : X ⟶ A) ≫ g)
  rw [← Preadditive.add_comp, zero_add, add_zero]

/-- cat.biproduct.comparison.proof, step 1. Cancel a copy of the composite 0 f. -/
theorem absorb_right (Y : C) (f : A ⟶ B) : f ≫ (0 : B ⟶ Y) = 0 := by
  apply add_left_cancel (a := f ≫ (0 : B ⟶ Y))
  rw [← Preadditive.comp_add, zero_add, add_zero]

variable {i : A ⟶ S} {j : B ⟶ S} {p : P ⟶ A} {q : P ⟶ B}
  {πA : S ⟶ A} {πB : S ⟶ B} {c : S ⟶ P}

/-- cat.biproduct.comparison.proof, step 2. Request the two identity-zero pairs. -/
theorem crossed (hS : Cobinary i j) :
    (∃! a : S ⟶ A, i ≫ a = 𝟙 A ∧ j ≫ a = 0) ∧
    (∃! b : S ⟶ B, i ≫ b = 0 ∧ j ≫ b = 𝟙 B) :=
  ⟨hS A (𝟙 A) 0, hS B 0 (𝟙 B)⟩

/-- cat.biproduct.comparison, part 1. The four entries in projection order. -/
def Entries (i : A ⟶ S) (j : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B) (c : S ⟶ P) : Prop :=
  i ≫ c ≫ p = 𝟙 A ∧ j ≫ c ≫ p = 0 ∧ i ≫ c ≫ q = 0 ∧ j ≫ c ≫ q = 𝟙 B

/-- cat.biproduct.comparison.proof, step 2. Recover both projections before comparing maps. -/
theorem matrix (hS : Cobinary i j) (hP : Binary p q)
    (ha : i ≫ πA = 𝟙 A ∧ j ≫ πA = 0) (hb : i ≫ πB = 0 ∧ j ≫ πB = 𝟙 B)
    (hp : c ≫ p = πA) (hq : c ≫ q = πB) :
    Entries i j p q c ∧ ∀ c', Entries i j p q c' → c' = c := by
  constructor
  · unfold Entries
    rw [hp, hq]
    exact ⟨ha.1, ha.2, hb⟩
  · rintro c' ⟨ia, ja, ib, jb⟩
    have a : c' ≫ p = πA := (hS A (𝟙 A) 0).unique ⟨ia, ja⟩ ha
    have b : c' ≫ q = πB := (hS B 0 (𝟙 B)).unique ⟨ib, jb⟩ hb
    exact (hP S πA πB).unique ⟨a, b⟩ ⟨hp, hq⟩

/-- cat.biproduct.comparison.proof, step 3. Test the sum on each injection. -/
theorem split (hS : Cobinary i j)
    (ha : i ≫ πA = 𝟙 A ∧ j ≫ πA = 0) (hb : i ≫ πB = 0 ∧ j ≫ πB = 𝟙 B) :
    πA ≫ i + πB ≫ j = 𝟙 S := by
  have hi : i ≫ (πA ≫ i + πB ≫ j) = i := by
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc i πB,
      ha.1, hb.1, Category.id_comp, absorb_left, add_zero]
  have hj : j ≫ (πA ≫ i + πB ≫ j) = j := by
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc j πB,
      ha.2, hb.2, absorb_left, Category.id_comp, zero_add]
  exact (hS S i j).unique ⟨hi, hj⟩ ⟨Category.comp_id i, Category.comp_id j⟩

/-- cat.biproduct.comparison.proof, step 4. Expand d c and invoke the splitting. -/
theorem coproduct_return (hp : c ≫ p = πA) (hq : c ≫ q = πB)
    (hs : πA ≫ i + πB ≫ j = 𝟙 S) : c ≫ (p ≫ i + q ≫ j) = 𝟙 S := by
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc c q, hp, hq, hs]

/-- cat.biproduct.comparison.proof, step 5. Test c d through each projection. -/
theorem product_return (hP : Binary p q)
    (ha : i ≫ πA = 𝟙 A ∧ j ≫ πA = 0) (hb : i ≫ πB = 0 ∧ j ≫ πB = 𝟙 B)
    (hp : c ≫ p = πA) (hq : c ≫ q = πB) :
    (p ≫ i + q ≫ j) ≫ c = 𝟙 P := by
  have lp : ((p ≫ i + q ≫ j) ≫ c) ≫ p = p := by
    rw [Category.assoc, hp, Preadditive.add_comp, Category.assoc, Category.assoc q,
      ha.1, ha.2, Category.comp_id, absorb_right, add_zero]
  have lq : ((p ≫ i + q ≫ j) ≫ c) ≫ q = q := by
    rw [Category.assoc, hq, Preadditive.add_comp, Category.assoc, Category.assoc q,
      hb.1, hb.2, absorb_right, Category.comp_id, zero_add]
  exact (hP P p q).unique ⟨lp, lq⟩ ⟨Category.id_comp p, Category.id_comp q⟩

/-- cat.biproduct.comparison, parts 1–3. All conclusions for fixed structure maps. -/
def Conclusions (i : A ⟶ S) (j : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B) : Prop :=
  (∃! a : S ⟶ A, i ≫ a = 𝟙 A ∧ j ≫ a = 0) ∧
  (∃! b : S ⟶ B, i ≫ b = 0 ∧ j ≫ b = 𝟙 B) ∧
  ∃ (πA : S ⟶ A) (πB : S ⟶ B) (c : S ⟶ P),
    (i ≫ πA = 𝟙 A ∧ j ≫ πA = 0) ∧ (i ≫ πB = 0 ∧ j ≫ πB = 𝟙 B) ∧
    c ≫ p = πA ∧ c ≫ q = πB ∧ (∀ c', c' ≫ p = πA ∧ c' ≫ q = πB → c' = c) ∧
    Entries i j p q c ∧ (∀ c', Entries i j p q c' → c' = c) ∧
    πA ≫ i + πB ≫ j = 𝟙 S ∧ c ≫ (p ≫ i + q ≫ j) = 𝟙 S ∧
    (p ≫ i + q ≫ j) ≫ c = 𝟙 P

/-- cat.biproduct.comparison.proof, steps 1–5. Pair the crossed maps and collect the identities. -/
theorem comparison (hS : Cobinary i j) (hP : Binary p q) : Conclusions i j p q := by
  obtain ⟨ua, ub⟩ := crossed hS
  refine ⟨ua, ub, ?_⟩
  obtain ⟨a, ha, _⟩ := ua
  obtain ⟨b, hb, _⟩ := ub
  obtain ⟨f, ⟨hp, hq⟩, only⟩ := hP S a b
  obtain ⟨entries, unique⟩ := matrix hS hP ha hb hp hq
  have hs := split hS ha hb
  exact ⟨a, b, f, ha, hb, hp, hq, only, entries, unique, hs,
    coproduct_return hp hq hs, product_return hP ha hb hp hq⟩

/-- cat.biproduct.comparison, including cat.biproduct.comparison.proof step 6.
Only the two existence fields are needed to supply choices for every pair. -/
theorem additive_comparison (C : Type u) [Category.{v} C] [Preadditive C] :
    (∀ (A B S P : C) (i : A ⟶ S) (j : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B),
      Cobinary i j → Binary p q → Conclusions i j p q) ∧
    (Additive C → ∀ A B : C,
      (∃ (S : C) (i : A ⟶ S) (j : B ⟶ S), Cobinary i j) ∧
      (∃ (P : C) (p : P ⟶ A) (q : P ⟶ B), Binary p q) ∧
      ∀ (S P : C) (i : A ⟶ S) (j : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B),
        Cobinary i j → Binary p q →
        ∃ c : S ⟶ P, Entries i j p q c ∧ (∀ c', Entries i j p q c' → c' = c) ∧
          ∃ e : S ≅ P, e.hom = c ∧ e.inv = p ≫ i + q ≫ j) := by
  constructor
  · intro A B S P i j p q hS hP
    exact comparison hS hP
  · intro h A B
    refine ⟨h.coproduct A B, h.product A B, ?_⟩
    intro S P i j p q hS hP
    obtain ⟨_, _, a, b, f, _, _, _, _, _, entries, unique, _, hs, ht⟩ := comparison hS hP
    exact ⟨f, entries, unique, ⟨f, p ≫ i + q ≫ j, hs, ht⟩, rfl, rfl⟩

end Arche.Lessons.Category.Biproduct
