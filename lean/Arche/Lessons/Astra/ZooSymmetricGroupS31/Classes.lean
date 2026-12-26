import Mathlib


namespace Arche.Lessons.Astra.ZooSymmetricGroupS31.Classes

open Equiv Equiv.Perm
open scoped commutatorElement
abbrev S := Perm (Fin 3)
abbrev A := alternatingGroup (Fin 3)
abbrev a : S := c[0,1,2]
abbrev b : S := swap 0 1
def R : Finset S := {a,a^2}
def T : Finset S := {b,a*b,a^2*b}

lemma card : Nat.card S = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
lemma one : conjugatesOf (1 : S) = {1} := by
  ext g
  change IsConj (1 : S) g ↔ g = 1
  simp [eq_comm]

def Result : Prop :=
  Nat.card S = 6 ∧ 6 = 1+3+2 ∧ conjugatesOf (1 : S) = {1} ∧
  conjugatesOf b = ↑T ∧ conjugatesOf a = ↑R ∧
  T = ({swap 0 1,swap 0 2,swap 1 2} : Finset S) ∧ R = ({a,c[0,2,1]} : Finset S) ∧
  T.card = 3 ∧ R.card = 2 ∧ (∀ x : S, x = 1 ∨ x ∈ T ∨ x ∈ R) ∧
  Subgroup.center S = ⊥

lemma pack (ht : conjugatesOf b = ↑T) (hr : conjugatesOf a = ↑R)
    (hc : Subgroup.center S = ⊥) : Result :=
  ⟨card,rfl,one,ht,hr,by decide,by decide,by decide,by decide,by decide,hc⟩

lemma derived : commutator S = A ∧ Nat.card (S ⧸ commutator S) = 2 ∧
    IsCyclic (S ⧸ commutator S) := by
  have two : Nat.card (S ⧸ A) = 2 := alternatingGroup.index_eq_two
  have cy := isCyclic_of_prime_card two
  have upper : commutator S ≤ A :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp cy.isMulCommutative
  have he : ⁅a,b⁆ = a^2 := by decide
  have hm : a^2 ∈ commutator S := by
    rw [← he]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have lower : A ≤ commutator S := by
    intro g hg
    have key : ∀ x : S, sign x = 1 → x = 1 ∨ x = a^2 ∨ x = a^2*a^2 := by decide
    rcases key g (mem_alternatingGroup.mp hg) with rfl|rfl|rfl
    · exact (commutator S).one_mem
    · exact hm
    · exact (commutator S).mul_mem hm hm
  have hq : Nat.card (S ⧸ commutator S) = 2 := by rw [le_antisymm upper lower]; exact two
  exact ⟨le_antisymm upper lower,hq,isCyclic_of_prime_card hq⟩

theorem cycles : Result ∧ commutator S = A ∧ Nat.card (S ⧸ commutator S) = 2 ∧
    IsCyclic (S ⧸ commutator S) := by
  have ht : conjugatesOf b = ↑T := by
    ext x
    change IsConj b x ↔ x ∈ T
    rw [isConj_iff_cycleType_eq]
    decide +revert
  have hr : conjugatesOf a = ↑R := by
    ext x
    change IsConj a x ↔ x ∈ R
    rw [isConj_iff_cycleType_eq]
    decide +revert
  refine ⟨pack ht hr ?_,derived⟩
  apply eq_bot_iff.mpr
  intro g hg
  have small {k : S} (h : g ∈ conjugatesOf k) : (conjugatesOf k).ncard = 1 := by
    rw [(show IsConj k g from h).conjugatesOf_eq]
    suffices conjugatesOf g = {g} by rw [this,Set.ncard_singleton]
    ext y
    change IsConj g y ↔ y = g
    constructor
    · intro hy
      obtain ⟨u,rfl⟩ := isConj_iff.mp hy
      rw [Subgroup.mem_center_iff.mp hg u, mul_inv_cancel_right]
    · rintro rfl; exact IsConj.refl _
  rcases (by decide : ∀ x : S, x = 1 ∨ x ∈ T ∨ x ∈ R) g with h|h|h
  · exact h
  · have := small (k := b) (by rw [ht]; exact h)
    rw [ht,Set.ncard_coe_finset] at this
    exact absurd this (by decide)
  · have := small (k := a) (by rw [hr]; exact h)
    rw [hr,Set.ncard_coe_finset] at this
    exact absurd this (by decide)

abbrev C (x : S) := Subgroup.centralizer ({x} : Set S)
lemma orbit {x : S} {s : Finset S} {n : ℕ} (h : ∀ g : S, g*x = x*g ↔ g ∈ s)
    (hs : s.card = n) : (conjugatesOf x).ncard * n = 6 := by
  have hc : (C x : Set S) = ↑s := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact h g
  have he : Nat.card (C x) = n := by
    change Nat.card ↥(C x : Set S) = _
    rw [hc,Nat.card_coe_set_eq,Set.ncard_coe_finset,hs]
  rw [← he, ← Subgroup.index_centralizer_eq_ncard]
  exact (C x).index_mul_card.trans card

theorem centralisers : Result := by
  have ra : ∀ g : S, g*a = a*g ↔ g ∈ ({1,a,a^2} : Finset S) := by decide
  have rb : ∀ g : S, g*b = b*g ↔ g ∈ ({1,b} : Finset S) := by decide
  have ha := orbit (x := a) (n := 3) ra (by decide)
  have hb := orbit (x := b) (n := 2) rb (by decide)
  apply pack
  · symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro g hg
      simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl|rfl
      · exact mem_conjugatesOf_self
      · exact isConj_iff.mpr ⟨a^2,by decide⟩
      · exact isConj_iff.mpr ⟨a,by decide⟩
    · rw [Set.ncard_coe_finset,show T.card = 3 by decide]; omega
  · symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro g hg
      simp only [R,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl
      · exact mem_conjugatesOf_self
      · exact isConj_iff.mpr ⟨b,by decide⟩
    · rw [Set.ncard_coe_finset,show R.card = 2 by decide]; omega
  · refine eq_bot_iff.mpr fun g hg => ?_
    have key : ∀ y : S, y ∈ ({1,a,a^2} : Finset S) → y ∈ ({1,b} : Finset S) → y = 1 := by decide
    exact key g ((ra g).mp (Subgroup.mem_center_iff.mp hg a).symm)
      ((rb g).mp (Subgroup.mem_center_iff.mp hg b).symm)

end Arche.Lessons.Astra.ZooSymmetricGroupS31.Classes
