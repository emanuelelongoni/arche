import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Orbit counting with weights -/

namespace Arche.Lessons.Catalogue.Actions.WeightedOrbitCounting

open MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The value on an orbit of a function that is constant on each orbit. -/
def onOrbit {A : Type*} (w : X → A) (hw : ∀ (g : G) (x : X), w (g • x) = w x) :
    orbitRel.Quotient G X → A :=
  Quotient.lift w fun a b (h : a ∈ orbit G b) => by
    obtain ⟨g, rfl⟩ := h
    exact hw g b

variable [Fintype G] [Fintype X] [DecidableEq X] [Fintype (orbitRel.Quotient G X)]

lemma main {A : Type*} [AddCommGroup A] (w : X → A) (hw : ∀ (g : G) (x : X), w (g • x) = w x) :
    Fintype.card G • ∑ O, onOrbit w hw O = ∑ g : G, ∑ x with g • x = x, w x := by
  classical
  -- sorted by the point: each point counts once for every element of its stabiliser
  have byPoint : ∑ g : G, ∑ x with g • x = x, w x =
      ∑ x : X, Fintype.card (stabilizer G x) • w x := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, Fintype.card_subtype]
    simp only [mem_stabilizer_iff]
  rw [byPoint, Finset.smul_sum,
    ← Finset.sum_fiberwise Finset.univ (fun x : X => (Quotient.mk'' x : orbitRel.Quotient G X))]
  -- the contribution of one orbit
  refine Finset.sum_congr rfl fun O _ => ?_
  induction O using Quotient.inductionOn with
  | _ a =>
    have mem (x : X) : (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' a ↔
        x ∈ orbit G a := by
      rw [Quotient.eq'', orbitRel_apply]
    have size : (Finset.univ.filter fun x : X =>
        (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' a).card =
          Fintype.card (orbit G a) := by
      rw [Fintype.card_subtype]
      simp only [mem]
    have term : ∀ x ∈ Finset.univ.filter fun x : X =>
        (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' a,
        Fintype.card (stabilizer G x) • w x = Fintype.card (stabilizer G a) • w a := by
      intro x hx
      have hx' := (mem x).mp (Finset.mem_filter.mp hx).2
      have o : orbit G x = orbit G a := orbit_eq_iff.mpr hx'
      have cx := card_orbit_mul_card_stabilizer_eq_card_group G x
      have ca := card_orbit_mul_card_stabilizer_eq_card_group G a
      have oc : Fintype.card (orbit G x) = Fintype.card (orbit G a) :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun y => by rw [o])
      have : Nonempty (orbit G a) := ⟨⟨a, mem_orbit_self a⟩⟩
      rw [oc, ← ca] at cx
      rw [Nat.eq_of_mul_eq_mul_left Fintype.card_pos cx]
      obtain ⟨g, rfl⟩ := hx'
      exact congrArg _ (hw g a)
    rw [Finset.sum_congr rfl term, Finset.sum_const, size, smul_smul,
      card_orbit_mul_card_stabilizer_eq_card_group]
    rfl

/-- Orbit counting with weights, for a finite group acting on a finite set and a weight with values
in an abelian group that is constant on each orbit; the average for rational weights; and the
orbit-counting lemma as the case of weight one.
Atom: `grp.actions.weighted-orbit-counting.proof-count-pairs-with-weights`. -/
theorem certificate {A : Type*} [AddCommGroup A] :
    (∀ (w : X → A) (hw : ∀ (g : G) (x : X), w (g • x) = w x),
      (∀ x : X, onOrbit w hw (Quotient.mk'' x) = w x) ∧
      Fintype.card G • ∑ O, onOrbit w hw O = ∑ g : G, ∑ x with g • x = x, w x) ∧
    (∀ (w : X → ℚ) (hw : ∀ (g : G) (x : X), w (g • x) = w x),
      ∑ O, onOrbit w hw O =
        (∑ g : G, ∑ x with g • x = x, w x) / (Fintype.card G : ℚ)) ∧
    Fintype.card G * Fintype.card (orbitRel.Quotient G X) =
      ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card := by
  refine ⟨fun w hw => ⟨fun x => rfl, main w hw⟩, fun w hw => ?_, ?_⟩
  · have c : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← main w hw, nsmul_eq_mul, mul_div_cancel_left₀ _ c]
  · have h := main (G := G) (X := X) (fun _ => (1 : ℤ)) fun _ _ => rfl
    have one : ∀ O : orbitRel.Quotient G X, onOrbit (fun _ : X => (1 : ℤ)) (fun _ _ => rfl) O = 1 :=
      fun O => Quotient.inductionOn O fun _ => rfl
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h

end Arche.Lessons.Catalogue.Actions.WeightedOrbitCounting
