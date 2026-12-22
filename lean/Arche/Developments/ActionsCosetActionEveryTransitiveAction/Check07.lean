import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check07
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 4)
abbrev P := Finset (Fin 4)
def move (g : S) (p : P) := p.image g
def pairs := (Finset.univ : P).powersetCard 2
def H : Finset S := {1,c[0,1],c[2,3],c[0,1]*c[2,3]}
def C : Finset S := {1,c[0,1,2,3],c[0,2]*c[1,3],c[0,3,2,1]}
def V : Finset S := {1,c[0,1]*c[2,3],c[0,2]*c[1,3],c[0,3]*c[1,2]}
def K : Finset S := Finset.univ.filter fun g => g 3 = 3
-- Equivariant bijection written on representatives. The fibres are exactly left cosets.
def Models (L : Finset S) := ∃ f : S → P, (∀ a b, f a = f b ↔ b⁻¹*a ∈ L) ∧
  (∀ a, f a ∈ pairs) ∧ (∀ p ∈ pairs, ∃ a, f a = p) ∧ ∀ g a, f (g*a) = move g (f a)

lemma obstruction (L : Finset S) (h : Models L) :
    ∃ p ∈ pairs, ∀ g : S, g ∈ L ↔ move g p = p := by
  obtain ⟨f,hf,hp,_,he⟩ := h
  refine ⟨f 1,hp _,fun g => ?_⟩
  rw [← he, mul_one, hf]
  simp

lemma comp (g a : S) (p : P) : move (g*a) p = move g (move a p) := by
  simp [move,Finset.image_image,Function.comp_def]

def tests : Finset S := {c[0,1,2,3],c[0,1],c[0,2],c[1,2],c[0,3],c[1,3],c[2,3]}
def p : P := {0,1}
theorem certificate : Models H ∧ ¬ Models C ∧ ¬ Models V ∧ ¬ Models K := by
  have badC : ¬ ∃ p ∈ pairs, ∀ g ∈ tests, g ∈ C ↔ move g p = p := by decide
  have badV : ¬ ∃ p ∈ pairs, ∀ g ∈ tests, g ∈ V ↔ move g p = p := by decide
  have badK : ¬ ∃ p ∈ pairs, ∀ g ∈ tests, g 3 = 3 ↔ move g p = p := by decide
  refine ⟨?_,?_,?_,?_⟩
  case refine_2 =>
    intro h
    obtain ⟨q,hq,e⟩ := obstruction C h
    exact badC ⟨q,hq,fun g _ => e g⟩
  case refine_3 =>
    intro h
    obtain ⟨q,hq,e⟩ := obstruction V h
    exact badV ⟨q,hq,fun g _ => e g⟩
  case refine_4 =>
    intro h
    obtain ⟨q,hq,e⟩ := obstruction K h
    exact badK ⟨q,hq,fun g _ => by simpa [K] using e g⟩

  refine ⟨fun a => move a p,?_,by decide,by decide,fun g a => comp g a p⟩
  have fix : ∀ g : S, move g p = p ↔ g ∈ H := by decide
  intro a b
  rw [← fix, comp]
  constructor
  · intro h
    change move a p = move b p at h
    rw [h, ← comp, inv_mul_cancel]
    simp [move]
  · intro h
    have e := congrArg (move b) h
    rwa [← comp, mul_inv_cancel, show move 1 (move a p) = move a p by simp [move]] at e

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check07
