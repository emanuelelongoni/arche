import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check10
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
abbrev P := Equiv.Perm (Fin 4)
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 2 3
def c : P := Equiv.swap 0 2
def d : P := Equiv.swap 1 3
def e : P := Equiv.swap 1 2
def f : P := Equiv.swap 0 3
def V : Finset P := {1,a*b,c*d,e*f}
def W : Finset P := {1,a,b,a*b}
def U : Finset P := {1,c,d,c*d}

def conjugate (S T : Finset P) := ∃ g : P, S.image (fun x => g*x*g⁻¹) = T

theorem certificate :
    conjugate {1,a} {1,b} ∧ ¬ conjugate {1,a} {1,a*b} ∧
    conjugate {1,a*e,(a*e)^2} {1,e*b,(e*b)^2} ∧
    ¬ conjugate V W ∧ conjugate W U := by
  refine ⟨⟨c*d,by decide⟩, ?_, ⟨a*e*b,by decide⟩, ?_, ⟨e,by decide⟩⟩
  · rintro ⟨g,h⟩
    have mem : g*a*g⁻¹ ∈ ({1,a*b} : Finset P) := h ▸
      Finset.mem_image_of_mem (fun x => g*x*g⁻¹) (show a ∈ ({1,a} : Finset P) by decide)
    exact (by decide : ∀ t : P, t*a*t⁻¹ ∉ ({1,a*b} : Finset P)) g mem
  · rintro ⟨g,h⟩
    have mem : a ∈ V.image (fun x => g*x*g⁻¹) := by rw [h]; decide
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp mem
    have bad : ∀ t : P, t⁻¹*a*t ∉ V := by decide
    apply bad g
    rw [← he]
    simpa [mul_assoc] using hx
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check10
