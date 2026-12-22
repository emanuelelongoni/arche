import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsDirectNormalComplement.Check01

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

abbrev closed (B : Finset S) := (1 : S) ∈ B ∧ ∀ x ∈ B, ∀ y ∈ B, x*y ∈ B ∧ x⁻¹ ∈ B
abbrev normal (B : Finset S) := ∀ g : S, ∀ x ∈ B, g*x*g⁻¹ ∈ B
abbrev meet := ∀ x ∈ H, x ∈ A → x = 1

-- Swapping the two sets also tests the other bracketing.
theorem certificate {G : Type*} [Group G] (U V : Subgroup G)
    (u : U.Normal) (v : V.Normal) (d : U ⊓ V = ⊥)
    (h k : G) (hh : h ∈ U) (hk : k ∈ V) :
    k*h⁻¹*k⁻¹ ∈ U ∧ h*k*h⁻¹ ∈ V ∧
    h*k*h⁻¹*k⁻¹ ∈ U ⊓ V ∧ h*k*h⁻¹*k⁻¹ = 1 ∧ h*k = k*h ∧
    closed H ∧ closed A ∧ normal A ∧ meet ∧ t ∈ H ∧ c ∈ A ∧
    c*t⁻¹*c⁻¹ ∉ H ∧ c*t*c⁻¹ ∉ H ∧
    (∀ g : S, g*1*g⁻¹ = 1) ∧ c ≠ 1 := by
  have a := u.conj_mem _ (U.inv_mem hh) k
  have b := v.conj_mem _ hk h
  have m : h*k*h⁻¹*k⁻¹ ∈ U ⊓ V :=
    ⟨by change h*k*h⁻¹*k⁻¹ ∈ U; rw [mul_assoc h (k) (h⁻¹), mul_assoc h (k*h⁻¹)]; exact U.mul_mem hh a, V.mul_mem b (V.inv_mem hk)⟩
  have e := m
  rw [d, Subgroup.mem_bot] at e
  refine ⟨a,b,m,e,?_,by unfold closed normal meet; repeat' first | apply And.intro | decide⟩
  simpa [mul_assoc] using congrArg (fun x => x * (k*h)) e

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check01
