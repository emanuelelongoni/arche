import Arche.Lessons.Actions.OrbitCounting
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Conjugate elements fix equally many points, and the number of orbits as a sum over classes. -/

namespace Arche.Lessons.Catalogue.Actions.FixedPointsOnClasses

open MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The chain of equivalences: `y` is fixed by `hgh⁻¹` exactly when `h⁻¹y` is fixed by `g`. -/
lemma fixed_iff (g h : G) (y : X) : y ∈ fixedBy X (h * g * h⁻¹) ↔ h⁻¹ • y ∈ fixedBy X g := by
  rw [mem_fixedBy, mem_fixedBy, mul_smul, mul_smul]
  constructor
  · intro e
    calc g • h⁻¹ • y = h⁻¹ • h • g • h⁻¹ • y := (inv_smul_smul h _).symm
      _ = h⁻¹ • y := by rw [e]
  · intro e
    rw [e, smul_inv_smul]

lemma translate (g h : G) : fixedBy X (h * g * h⁻¹) = (fun x => h • x) '' fixedBy X g := by
  ext y
  rw [fixed_iff]
  constructor
  · intro e
    exact ⟨h⁻¹ • y, e, smul_inv_smul h y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

lemma same_number {g g' : G} (c : IsConj g g') :
    Nat.card (fixedBy X g') = Nat.card (fixedBy X g) := by
  obtain ⟨h, rfl⟩ := isConj_iff.mp c
  rw [translate]
  exact Nat.card_image_of_injective (MulAction.injective h) _

/-- Atom: `grp.actions.fixed-points-constant-on-classes.proof-translate-the-fixed-set`.
The representatives of the classes are given by any function `rep` that picks an element of each. -/
theorem fixed_points_constant_on_classes (G X : Type*) [Group G] [MulAction G X] :
    (∀ g h : G, fixedBy X (h * g * h⁻¹) = (fun x => h • x) '' fixedBy X g) ∧
    (Finite X → ∀ g g' : G, IsConj g g' → Nat.card (fixedBy X g') = Nat.card (fixedBy X g)) ∧
    (Finite X → Finite G → ∀ [Fintype (ConjClasses G)] (rep : ConjClasses G → G),
      (∀ C, rep C ∈ C.carrier) →
      (Nat.card (orbitRel.Quotient G X) : ℚ) = 1 / Nat.card G *
        ∑ C : ConjClasses G, (Nat.card C.carrier : ℚ) * Nat.card (fixedBy X (rep C))) := by
  classical
  refine ⟨translate, fun _ _ _ => same_number, ?_⟩
  intro _ _ _ rep hrep
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  rw [Arche.OrbitCounting.countFirst G X]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (ConjClasses.mk (α := G))]
  refine Finset.sum_congr rfl fun C _ => ?_
  have const : ∀ g ∈ Finset.univ.filter (fun g : G => ConjClasses.mk g = C),
      (Nat.card (fixedBy X g) : ℚ) = Nat.card (fixedBy X (rep C)) := by
    intro g hg
    have hg : ConjClasses.mk g = C := (Finset.mem_filter.mp hg).2
    have hr : ConjClasses.mk (rep C) = C := ConjClasses.mem_carrier_iff_mk_eq.mp (hrep C)
    exact congrArg _ (same_number (ConjClasses.mk_eq_mk_iff_isConj.mp (hr.trans hg.symm)))
  rw [Finset.sum_congr rfl const, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => ConjClasses.mem_carrier_iff_mk_eq.symm)

end Arche.Lessons.Catalogue.Actions.FixedPointsOnClasses
