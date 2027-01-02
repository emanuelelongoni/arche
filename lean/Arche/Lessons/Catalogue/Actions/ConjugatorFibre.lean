import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! The elements that conjugate one given element to another form a left coset of a centraliser. -/

namespace Arche.Lessons.Catalogue.Actions.ConjugatorFibre

open MulAction

/-- The transporter lemma: if `h` carries `x` to `y`, the elements carrying `x` to `y` are the
products of `h` with the elements fixing `x`. The known solution `h` is undone on the left. -/
theorem transporter {G X : Type*} [Group G] [MulAction G X] {x y : X} {h : G} (hh : h • x = y) :
    {g : G | g • x = y} = {g | ∃ s ∈ stabilizer G x, g = h * s} := by
  ext g
  constructor
  · intro hg
    refine ⟨h⁻¹ * g, ?_, by group⟩
    rw [mem_stabilizer_iff, mul_smul, show g • x = y from hg, ← hh, inv_smul_smul]
  · rintro ⟨s, hs, rfl⟩
    show (h * s) • x = y
    rw [mul_smul, mem_stabilizer_iff.mp hs, hh]

/-- The elements of `G`, as the points on which `G` acts by conjugation. -/
def Points (G : Type*) := G

instance (G : Type*) [Group G] : MulAction G (Points G) where
  smul g a := (g * (show G from a) * g⁻¹ : G)
  one_smul a := (by simp : ∀ b : G, 1 * b * 1⁻¹ = b) a
  mul_smul g h a := (by intro b; group : ∀ b : G,
    g * h * b * (g * h)⁻¹ = g * (h * b * h⁻¹) * g⁻¹) a

/-- For conjugation the stabiliser of `a` consists of the elements commuting with `a`. -/
theorem mem_stabiliser {G : Type*} [Group G] (a g : G) :
    g ∈ stabilizer G (show Points G from a) ↔ g ∈ Subgroup.centralizer {a} := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h b hb
    have h' : g * a * g⁻¹ = a := h
    rw [Set.mem_singleton_iff.mp hb]
    exact (mul_inv_eq_iff_eq_mul.mp h').symm
  · intro h
    show g * a * g⁻¹ = a
    exact mul_inv_eq_iff_eq_mul.mpr (h a rfl).symm

/-- If `h a h⁻¹ = b`, the elements `g` with `g a g⁻¹ = b` form the left coset `h C_G(a)`.

Atom: `grp.actions.conjugator-fibre.proof`. -/
theorem certificate {G : Type*} [Group G] (a b h : G) (hh : h * a * h⁻¹ = b) :
    {g : G | g * a * g⁻¹ = b} = {g | ∃ c ∈ Subgroup.centralizer {a}, g = h * c} := by
  have key := transporter (G := G) (x := (show Points G from a)) (y := (show Points G from b))
    (h := h) hh
  simp only [mem_stabiliser] at key
  exact key

end Arche.Lessons.Catalogue.Actions.ConjugatorFibre
