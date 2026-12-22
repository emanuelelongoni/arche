import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check01

abbrev S := Equiv.Perm (Fin 3)
def a : S := Equiv.swap 0 1
def b : S := Equiv.swap 0 2
def c : S := Equiv.swap 1 2
def d : S := finRotate 3
def f : S := d⁻¹

theorem certificate :
    (∀ {α : Type*} (g x : Equiv.Perm α) (i : α), (g * x * g⁻¹) (g i) = g (x i)) ∧
    [a,b,c,d,f].Nodup ∧
    [d*a*d⁻¹, c*d*c⁻¹, a*b*a⁻¹, d*f*d⁻¹, b*f*b⁻¹] = [c,f,c,f,d] := by
  exact ⟨by intros; simp, by decide, by decide⟩

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check01
