import Mathlib.Algebra.Torsor.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Ring.Int.Parity

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.affine.meet.when-flats-meet`, stated in the section "One
shift decides", its pause and its note.

A set `X` on which the commutative group `A` acts, with exactly one shift between any two points, is
Mathlib's `AddTorsor A X` (which has a point as well). `u +ᵥ P` is the point `P + u`, and `Q -ᵥ P`
is the shift `Q - P`.
-/

section
variable {A X : Type*} [AddCommGroup A] [AddTorsor A X]

/-- The set `P + U` of all points `P + u` with `u` in the subgroup `U`. -/
def coset (P : X) (U : AddSubgroup A) : Set X := {R | ∃ u ∈ U, R = u +ᵥ P}

theorem mem_coset {P R : X} {U : AddSubgroup A} : R ∈ coset P U ↔ R -ᵥ P ∈ U := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [vadd_vsub]
  · exact fun h => ⟨R -ᵥ P, h, (vsub_vadd R P).symm⟩

/-- Any point names its coset. -/
theorem coset_eq {P R : X} {U : AddSubgroup A} (hR : R ∈ coset P U) : coset P U = coset R U := by
  ext S
  rw [mem_coset, mem_coset, ← vsub_add_vsub_cancel S R P]
  exact U.add_mem_cancel_right (mem_coset.1 hR)

/-- A common point is `P + u = Q + w`, and then `u - w = Q - P`. -/
theorem meet_iff (P Q : X) (U W : AddSubgroup A) :
    (coset P U ∩ coset Q W).Nonempty ↔ Q -ᵥ P ∈ U ⊔ W := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨R, hU, hW⟩
    refine ⟨R -ᵥ P, mem_coset.1 hU, Q -ᵥ R, ?_, ?_⟩
    · rw [← neg_vsub_eq_vsub_rev]
      exact W.neg_mem (mem_coset.1 hW)
    · rw [add_comm, vsub_add_vsub_cancel]
  · rintro ⟨u, hu, w, hw, h⟩
    refine ⟨u +ᵥ P, ⟨u, hu, rfl⟩, -w, W.neg_mem hw, ?_⟩
    rw [← vsub_vadd Q P, ← h, vadd_vadd, add_comm u w, neg_add_cancel_left]

theorem inter_eq {P Q R : X} {U W : AddSubgroup A} (hR : R ∈ coset P U ∩ coset Q W) :
    coset P U ∩ coset Q W = coset R (U ⊓ W) := by
  rw [coset_eq hR.1, coset_eq hR.2]
  ext S
  simp only [Set.mem_inter_iff, mem_coset, AddSubgroup.mem_inf]

/-- Other points of the same two sets give the same answer. -/
theorem other_points {P Q P' Q' : X} {U W : AddSubgroup A} (hP : P' ∈ coset P U)
    (hQ : Q' ∈ coset Q W) : Q' -ᵥ P' ∈ U ⊔ W ↔ Q -ᵥ P ∈ U ⊔ W := by
  obtain ⟨u, hu, rfl⟩ := hP
  obtain ⟨w, hw, rfl⟩ := hQ
  have h : (w +ᵥ Q) -ᵥ (u +ᵥ P) = (Q -ᵥ P) + (w - u) := by
    rw [vadd_vsub_vadd_comm, add_comm]
  rw [h]
  exact (U ⊔ W).add_mem_cancel_right
    (sub_mem (AddSubgroup.mem_sup_right hw) (AddSubgroup.mem_sup_left hu))

end

theorem four_six : AddSubgroup.zmultiples (4 : ℤ) ⊔ AddSubgroup.zmultiples 6 =
    AddSubgroup.zmultiples 2 := by
  rw [Int.zmultiples_sup]; rfl

theorem mem_coset_int {r x n : ℤ} : x ∈ coset r (AddSubgroup.zmultiples n) ↔ n ∣ x - r := by
  rw [mem_coset, Int.mem_zmultiples_iff, vsub_eq_sub]

/-- The claim `m4`. -/
theorem certificate :
    (∀ (A X : Type*) [AddCommGroup A] [AddTorsor A X],
      -- from each point to each there is exactly one shift, written `Q - P`
      (∀ P Q : X, ∃! a : A, a +ᵥ P = Q) ∧ (∀ P Q : X, (Q -ᵥ P : A) +ᵥ P = Q) ∧
      ∀ (U W : AddSubgroup A) (P Q : X),
        -- `P + U` and `Q + W` have a common point if and only if `Q - P` is in `U + W`
        ((coset P U ∩ coset Q W).Nonempty ↔ Q -ᵥ P ∈ U ⊔ W) ∧
        (Q -ᵥ P ∈ U ⊔ W ↔ ∃ u ∈ U, ∃ w ∈ W, u + w = Q -ᵥ P) ∧
        -- if `R` is a common point, the common points are `R + (U ∩ W)`
        (∀ R ∈ coset P U ∩ coset Q W, coset P U ∩ coset Q W = coset R (U ⊓ W)) ∧
        -- other points of the same sets give the same answer
        (∀ P' ∈ coset P U, ∀ Q' ∈ coset Q W, (Q' -ᵥ P' ∈ U ⊔ W ↔ Q -ᵥ P ∈ U ⊔ W))) ∧
    -- whole numbers with given remainders on division by 4 and by 6
    (∀ r s : ℤ, (∃ x : ℤ, 4 ∣ x - r ∧ 6 ∣ x - s) ↔ Even (r - s)) ∧
    AddSubgroup.zmultiples (4 : ℤ) ⊔ AddSubgroup.zmultiples 6 = AddSubgroup.zmultiples 2 := by
  refine ⟨fun A X _ _ => ⟨fun P Q => ⟨Q -ᵥ P, vsub_vadd Q P, fun a ha => ?_⟩,
    fun P Q => vsub_vadd Q P, fun U W P Q => ⟨meet_iff P Q U W, AddSubgroup.mem_sup,
      fun R hR => inter_eq hR, fun P' hP Q' hQ => other_points hP hQ⟩⟩, fun r s => ?_, four_six⟩
  · rw [← ha, vadd_vsub]
  · have h := meet_iff r s (AddSubgroup.zmultiples (4 : ℤ)) (AddSubgroup.zmultiples 6)
    rw [four_six, Int.mem_zmultiples_iff, vsub_eq_sub, ← dvd_neg, neg_sub, ← even_iff_two_dvd] at h
    rw [← h]
    exact exists_congr fun x => (and_congr mem_coset_int mem_coset_int).symm

end Arche.Developments.WhenFlatsMeet.Claim4
