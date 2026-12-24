import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check02

set_option maxHeartbeats 2000000

variable {G : Type*} [Group G]
def product (N H : Subgroup G) : Set G := {g | ∃ n ∈ N, ∃ h ∈ H, n*h = g}

abbrev S := Equiv.Perm (Fin 3)
def A : Finset S := {1, finRotate 3, (finRotate 3)⁻¹}
def T : Finset S := {1, Equiv.swap 0 1}
def P (X Y : Finset S) := (X ×ˢ Y).image fun p => p.1 * p.2
def U : Finset (ZMod 4) := {0,1}
def E : Finset (ZMod 4) := {0,2}

theorem certificate (N H : Subgroup G) :
    (product N H = N.carrier ↔ H ≤ N) ∧
    (product N H = H.carrier ↔ N ≤ H) ∧
    (N ⊓ H = H ↔ H ≤ N) ∧ (N ⊓ H = N ↔ N ≤ H) ∧
    (∀ x ∈ A, ∀ y ∈ A, x*y⁻¹ ∈ A) ∧ (∀ x ∈ T, ∀ y ∈ T, x*y⁻¹ ∈ T) ∧
    (∀ g ∈ P A T, ∀ a ∈ A, g*a*g⁻¹ ∈ A) ∧
    P A T = Finset.univ ∧ P T A = Finset.univ ∧ A ∩ T = {1} ∧
    P A T ≠ A ∧ P A T ≠ T ∧ A ∩ T ≠ A ∧ A ∩ T ≠ T ∧
    (Equiv.swap 0 2 : S) * Equiv.swap 0 1 * Equiv.swap 0 2 ∉ T ∧
    (E ×ˢ U).image (fun p => p.1 + p.2) = Finset.univ ∧
    E ∩ U = {0} ∧ 1 ∈ U ∧ 1 + 1 ∉ U := by
  refine ⟨?_, ?_, inf_eq_right, inf_eq_left, ?_⟩
  · constructor
    · intro e h hh
      change h ∈ N.carrier
      rw [← e]
      exact ⟨1,N.one_mem,h,hh,one_mul _⟩
    · intro h
      ext g
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact N.mul_mem hx (h hy)
      · exact fun hg => ⟨g,hg,1,H.one_mem,mul_one _⟩
  · constructor
    · intro e n hn
      change n ∈ H.carrier
      rw [← e]
      exact ⟨n,hn,1,H.one_mem,mul_one _⟩
    · intro h
      ext g
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact H.mul_mem (h hx) hy
      · exact fun hg => ⟨1,N.one_mem,g,hg,one_mul _⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check02
