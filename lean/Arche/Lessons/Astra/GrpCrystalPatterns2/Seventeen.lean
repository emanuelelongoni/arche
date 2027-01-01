import Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneShapes

/-! The seventeen classes of crystallographic groups of the plane. The quotient is
by abstract group isomorphism, and the geometric conclusions concern every realization. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Seventeen

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Catalogue Rows Lattices Point PlaneTable PlanePoint
open scoped Classical
noncomputable section

abbrev Crystal := {Γ : Group2 // IsCrystallographic Γ}

def byIso : Setoid Crystal where
  r Γ Δ := Iso Γ.val Δ.val
  iseqv := ⟨fun _ => iso_refl _, fun i => iso_symm i, fun i j => iso_trans i j⟩

def named (k : Kind) : Quotient byIso := Quotient.mk byIso ⟨k.group,crystal k⟩

theorem bijection : Function.Bijective named := by
  constructor
  · intro s t e
    have i : Iso s.group t.group := Quotient.exact e
    exact distinct i
  · intro q
    induction q using Quotient.inductionOn with
    | _ G =>
      obtain ⟨k,i⟩ := Catalogue.classify G.property
      exact ⟨k,Quotient.sound (iso_symm i)⟩

lemma all_orders (d : Bool) (n : ℕ) (a : allowed n) :
    ∃ k : Kind, reflected k = d ∧ order k = n := by
  cases d
  · obtain ⟨r,e⟩ := direct_kind a
    exact ⟨.pos r,rfl,e⟩
  · rcases a with rfl|rfl|rfl|rfl|rfl
    · exact ⟨.pm,rfl,rfl⟩
    · exact ⟨.mixed .pmm,rfl,rfl⟩
    · exact ⟨.mixed .p3m1,rfl,rfl⟩
    · exact ⟨.mixed .p4m,rfl,rfl⟩
    · exact ⟨.mixed .p6m,rfl,rfl⟩

/-- Each row gives its generator order, cyclic or dihedral point group and cardinality,
and a real-independent integral basis of the stated shape. The two unrestricted rows
are realized on every basis. The cyclic cases include the semidirect product action. -/
theorem certificate :
    Nat.card (Quotient byIso) = 17 ∧ Function.Bijective named ∧ Counts ∧
    (∀ k : Kind, IsCrystallographic k.group ∧ Matches k.group k) ∧
    (∀ s t : Kind, Iso s.group t.group ↔ s = t) ∧
    (∀ Γ : Group2, IsCrystallographic Γ →
      (∃! k : Kind, Iso Γ k.group) ∧ (∀ k : Kind, Iso Γ k.group → Matches Γ k)) ∧
    (∀ d : Bool, ∀ n : ℕ, allowed n → ∃ k : Kind, reflected k = d ∧ order k = n) ∧
    (∀ p q : ℂ, LinearIndependent ℝ ![p,q] → ∀ n : ℕ, n = 1 ∨ n = 2 →
      ∃ Γ : Group2, IsCrystallographic Γ ∧ BasisFor Γ p q ∧ pointGroup Γ = C n) := by
  have match_all {Γ : Group2} (h : IsCrystallographic Γ) (k : Kind) (i : Iso Γ k.group) :
      Matches Γ k := ⟨point_of_iso h i,PlaneShapes.shapes h i⟩
  refine ⟨?_,bijection,counts,fun k => ⟨crystal k,match_all (crystal k) k (iso_refl _)⟩,
    fun _ _ => ⟨distinct, by rintro rfl; exact iso_refl _⟩,
    fun _ h => ⟨PlanePoint.unique h,match_all h⟩,all_orders, fun _ _ h _ => PlaneBases.arbitrary h⟩
  rw [← Nat.card_congr (Equiv.ofBijective named bijection),Nat.card_eq_fintype_card]
  exact counts.2.2.1

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Seventeen
