import Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Marks
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

/-!
A centre is recorded with its stabilizer in the direct half. We index
mirror lines by their reflections (a reversing motion with a fixed point).
The two lists are recorded by multiplicity, so no ordering is required.
-/

scoped instance action (Γ : Group2) : MulAction Γ ℂ where
  smul g z := (g:Motion) z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

scoped instance continuous (Γ : Group2) : ContinuousConstSMul Γ ℂ where
  continuous_const_smul g := (g:Motion).continuous

abbrev Paper (Γ : Group2) := MulAction.orbitRel.Quotient Γ ℂ
def fold (Γ : Group2) (z : ℂ) : Paper Γ := Quotient.mk _ z

def Centre (Γ : Group2) (z : ℂ) := ∃ g ∈ half Γ, g ≠ 1 ∧ g z = z
def On (Γ : Group2) (z : ℂ) := ∃ g ∈ Γ, dt (lin g) = -1 ∧ g z = z

def Classes (Γ : Group2) (n : ℕ) (corner : Prop) : Set (Paper Γ) :=
  {u | ∃ z, Centre Γ z ∧ Count.order (half Γ) z = n ∧ (On Γ z ↔ corner) ∧ fold Γ z = u}

abbrev Mirror (Γ : Group2) :=
  {g : Motion // g ∈ Γ ∧ dt (lin g) = -1 ∧ ∃ z, g z = z}

def Step {Γ : Group2} (a b : Mirror Γ) : Prop :=
  (∃ z, a.val z = z ∧ b.val z = z) ∨ ∃ g ∈ Γ, g*a.val*g⁻¹ = b.val

def chain (Γ : Group2) : Setoid (Mirror Γ) := Relation.EqvGen.setoid Step
abbrev Border (Γ : Group2) := Quotient (chain Γ)
def border {Γ : Group2} (a : Mirror Γ) : Border Γ := Quotient.mk _ a

structure Data where
  free : ℕ → ℕ
  corners : ℕ → ℕ
  borders : ℕ

def marks (Γ : Group2) : Data :=
  ⟨fun n => (Classes Γ n False).ncard, fun n => (Classes Γ n True).ncard, Nat.card (Border Γ)⟩

def lists (free corners : List ℕ) (borders : ℕ) : Data :=
  ⟨fun n => free.count n, fun n => corners.count n, borders⟩

variable {Γ : Group2} {x y : ℂ} {g : Motion} {a b : Mirror Γ}

lemma fold_eq : fold Γ x = fold Γ y ↔ ∃ g ∈ Γ, g x = y := by
  rw [eq_comm,fold,fold,Quotient.eq]
  exact ⟨fun ⟨g,p⟩ => ⟨g,g.2,p⟩,fun ⟨g,t,p⟩ => ⟨⟨g,t⟩,p⟩⟩

lemma fold_surj (Γ : Group2) : Function.Surjective (fold Γ) :=
  Quotient.mk_surjective

lemma fold_quot (Γ : Group2) : Topology.IsQuotientMap (fold Γ) :=
  isQuotientMap_quotient_mk'

lemma border_eq : border a = border b ↔ Relation.EqvGen Step a b := Quotient.eq
lemma step_eq (p : Step a b) : border a = border b :=
  border_eq.mpr (Relation.EqvGen.rel _ _ p)

lemma at_most_one (w : ∀ a b : Mirror Γ, border a = border b) (h : Nonempty (Mirror Γ)) :
    Nat.card (Border Γ) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun p q => ?_⟩,h.map border⟩
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  exact w _ _

lemma disconnected (w : ∀ _ : Mirror Γ, False) : Nat.card (Border Γ) = 0 := by
  have : IsEmpty (Border Γ) := ⟨fun p => w p.out⟩
  simp

lemma reversal_fixed (h : g ∈ Γ) (s : dt (lin g) = -1) (t : g x = x) : On Γ x :=
  ⟨_,h,s,t⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Marks
