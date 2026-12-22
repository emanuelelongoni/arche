import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check02

abbrev S := Equiv.Perm (Fin 3)
def a : S := Equiv.swap 0 1
def b : S := Equiv.swap 0 2
def c : S := Equiv.swap 1 2
def d : S := finRotate 3
def f : S := d⁻¹

def fibre (y : S) := Finset.univ.filter fun x : S => x*a*x⁻¹ = y

theorem certificate :
    (∀ {G : Type*} [Group G] (x y z : G),
      x*z*x⁻¹ = y*z*y⁻¹ ↔ y⁻¹*x ∈ Subgroup.centralizer ({z} : Set G)) ∧
    fibre a = {1,a} ∧ fibre c = {d,b} ∧ fibre b = {c,f} ∧ fibre d = ∅ ∧
    [(fibre a).card, (fibre c).card, (fibre b).card, (fibre d).card] = [2,2,2,0] := by
  refine ⟨?_, by decide⟩
  intro G _ x y z
  rw [Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  conv_rhs => rw [eq_comm, ← mul_inv_eq_iff_eq_mul, mul_inv_rev, inv_inv]
  constructor
  · intro h
    calc
      _ = y⁻¹ * (x*z*x⁻¹) * y := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = y * (y⁻¹*x*z*(x⁻¹*y)) * y⁻¹ := by group
      _ = _ := by rw [h]

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check02
