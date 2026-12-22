import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check06

set_option maxHeartbeats 4000000

variable {G : Type} [Group G]

def meets (G : Type) [Group G] :=
  ∀ A B : Subgroup G, (∃ x ∈ A, x ≠ (1 : G)) → (∃ y ∈ B, y ≠ (1 : G)) →
    ∃ z ∈ A, z ∈ B ∧ z ≠ (1 : G)

lemma common (z : G) (hz : z ≠ 1)
    (all : ∀ x : G, x ≠ 1 → x = z ∨ x*x = z ∨ (x*x)*(x*x) = z) : meets G := by
  have inside (A : Subgroup G) (h : ∃ x ∈ A, x ≠ (1 : G)) : z ∈ A := by
    obtain ⟨x, hx, ne⟩ := h
    have h2 := A.mul_mem hx hx
    rcases all x ne with e|e|e
    · exact e ▸ hx
    · exact e ▸ h2
    · exact e ▸ A.mul_mem h2 h2
  exact fun A B a b => ⟨z, inside A a, inside B b, hz⟩

def closed (s : List G) := (1 : G) ∈ s ∧ (∀ x ∈ s, x⁻¹ ∈ s) ∧
  (∀ x ∈ s, ∀ y ∈ s, x*y ∈ s)

lemma separate (s t : List G) (a b : G) (hs : closed s) (ht : closed t)
    (ha : a ∈ s ∧ a ≠ 1) (hb : b ∈ t ∧ b ≠ 1)
    (d : ∀ x ∈ s, x ∈ t → x = 1) : ¬ meets G := by
  let sub (u : List G) (h : closed u) : Subgroup G :=
    { carrier := {x | x ∈ u}
      one_mem' := h.1
      inv_mem' := fun {x} => h.2.1 x
      mul_mem' := fun {x y} hx => h.2.2 x hx y }
  intro m
  obtain ⟨x,h,k,e⟩ := m (sub s hs) (sub t ht) ⟨a,ha⟩ ⟨b,hb⟩
  exact e (d x h k)

abbrev C8 := Multiplicative (ZMod 8)
abbrev C6 := Multiplicative (ZMod 6)
abbrev V := Multiplicative (ZMod 2 × ZMod 2)
abbrev S := Equiv.Perm (Fin 3)
open Multiplicative QuaternionGroup

theorem certificate :
    meets C8 ∧ ¬ meets C6 ∧ meets (QuaternionGroup 2) ∧ ¬ meets V ∧
    meets (Multiplicative ℤ) ∧ ¬ meets S := by
  refine ⟨common (ofAdd 4) (by decide) (by decide), ?_,
    common (a 2) (by decide) (by decide), ?_, ?_, ?_⟩
  · apply separate [1,ofAdd 3] [1,ofAdd 2,ofAdd 4] (ofAdd 3) (ofAdd 2)
    all_goals try unfold closed
    all_goals decide
  · apply separate [1,ofAdd (1,0)] [1,ofAdd (0,1)] (ofAdd (1,0)) (ofAdd (0,1))
    all_goals try unfold closed
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals decide
  · rintro A B ⟨x,hx,nx⟩ ⟨y,hy,ny⟩
    refine ⟨ofAdd (x.toAdd * y.toAdd), ?_, ?_, ?_⟩
    · rw [mul_comm, ← smul_eq_mul, ofAdd_zsmul]
      exact A.zpow_mem hx _
    · rw [← smul_eq_mul, ofAdd_zsmul]
      exact B.zpow_mem hy _
    · exact fun h => mul_ne_zero (show x.toAdd ≠ 0 from nx) (show y.toAdd ≠ 0 from ny)
        (congrArg toAdd h)
  · let p : S := Equiv.swap 0 1
    let q : S := Equiv.swap 1 2
    apply separate [1,p*q,q*p] [1,p] (p*q) p
    all_goals try unfold closed
    all_goals decide +revert

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check06
