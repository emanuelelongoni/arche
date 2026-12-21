import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Arche.Lessons.Actions.CompareStabilisers

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check07
open Arche.Lessons.Actions.CompareStabilisers MulAction

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
abbrev V := Multiplicative (ZMod 2 × ZMod 2)

local instance : Fintype V := Fintype.ofEquiv (ZMod 2 × ZMod 2) Multiplicative.ofAdd

local instance : DecidableEq V := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

def sets : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter fun (S : Finset V) =>
  1 ∈ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)

def subgroup (S : ↥sets) : Subgroup V where
  carrier := S.val
  one_mem' := (Finset.mem_filter.mp S.property).2.1
  inv_mem' := (Finset.mem_filter.mp S.property).2.2.1 _
  mul_mem' := fun {x y} hx => (Finset.mem_filter.mp S.property).2.2.2 x hx y

def actionOf (S : ↥sets) := Quotient.mk (actions V) (cosets (subgroup S))

theorem certificate :
    Function.Bijective actionOf ∧
    (∀ S : ↥sets, Nat.card (V ⧸ subgroup S) = 4 / S.val.card) ∧
    (sets.filter (fun S => 4 / S.card = 1)).card = 1 ∧
    (sets.filter (fun S => 4 / S.card = 2)).card = 3 ∧
    (sets.filter (fun S => 4 / S.card = 4)).card = 1 ∧ sets.card = 5 := by
  refine ⟨⟨?_,?_⟩,?_,by decide,by decide,by decide,by decide⟩
  · intro S T h
    obtain ⟨a,ha⟩ := (criterion (subgroup S) (subgroup T)).mp
      (Quotient.exact (s := actions V) h)
    apply Subtype.ext
    ext x
    change x ∈ subgroup S ↔ x ∈ subgroup T
    simpa [mul_comm, mul_left_comm, mul_assoc] using ha x
  · classical
    intro q
    refine Quotient.inductionOn q ?_
    intro X
    obtain ⟨x⟩ := X.inhabited
    let H := stabilizer V x
    let S := (H : Set V).toFinset
    have hs : S ∈ sets := by
      simp only [sets,Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and,S,Set.mem_toFinset,SetLike.mem_coe]
      exact ⟨H.one_mem,fun _ => H.inv_mem,fun _ hx _ => H.mul_mem hx⟩
    have he : subgroup ⟨S,hs⟩ = H := by
      ext y
      change y ∈ S ↔ y ∈ H
      simp [S]
    refine ⟨⟨S,hs⟩,Quotient.sound ?_⟩
    change Same (cosets (subgroup ⟨S,hs⟩)) X
    rw [he]
    exact model x
  · intro S
    rw [← Subgroup.index_eq_card,Subgroup.index_eq_card_div]
    have hc : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
    have hs : Nat.card (subgroup S) = S.val.card := by
      change Nat.card ↥S.val = _
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    rw [hc,hs]
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check07
