import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Subring.Basic

set_option autoImplicit false

namespace Arche.Witt

/-- Subring closure for ring.witt.centre-subring, ring.witt.centre-subring.proof
and x.ring.witt.centre-facts.subring.solution. -/
theorem centreSubring (R : Type*) [Ring R] :
    ∃ C : Subring R, ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c := by
  let central := fun c : R => ∀ r : R, c * r = r * c
  have constants : central 0 ∧ central 1 :=
    ⟨fun r => (zero_mul r).trans (mul_zero r).symm,
     fun r => (one_mul r).trans (mul_one r).symm⟩
  have differences : ∀ {c d : R}, central c → central d → central (c - d) := by
    intro c d hc hd r
    calc
      (c - d) * r = c * r - d * r := sub_mul c d r
      _ = r * c - r * d := by rw [hc r, hd r]
      _ = r * (c - d) := (mul_sub r c d).symm
  have negation : ∀ {d : R}, central d → central (-d) := by
    intro d hd
    rw [← zero_sub d]
    exact differences constants.1 hd
  have addition : ∀ {c d : R}, central c → central d → central (c + d) := by
    intro c d hc hd
    rw [← sub_neg_eq_add, ← zero_sub d]
    exact differences hc (differences constants.1 hd)
  have products : ∀ {c d : R}, central c → central d → central (c * d) := by
    intro c d hc hd r
    calc
      (c * d) * r = c * (d * r) := mul_assoc c d r
      _ = c * (r * d) := by rw [hd r]
      _ = (c * r) * d := (mul_assoc c r d).symm
      _ = (r * c) * d := by rw [hc r]
      _ = r * (c * d) := mul_assoc r c d
  exact ⟨{ carrier := {c | central c}
           zero_mem' := constants.1
           one_mem' := constants.2
           neg_mem' := negation
           add_mem' := addition
           mul_mem' := products }, fun _ => Iff.rfl⟩

/-- Field criterion for ring.witt.centre-field, ring.witt.centre-field.proof
and x.ring.witt.centre-facts.field.solution, given the subring from part one. -/
theorem centreField {R : Type*} [Ring R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x)
    (C : Subring R) (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) : IsField C := by
  have commutative : ∀ c d : C, c * d = d * c :=
    fun c d => Subtype.ext ((hC c).mp c.property d)
  have nonzero : (0 : C) ≠ 1 :=
    fun h => hne (congrArg (fun x : C => (x : R)) h)
  have inverse_central : ∀ c : R, c ∈ C → c ≠ 0 →
      ∃ u : R, u * c = 1 ∧ c * u = 1 ∧ u ∈ C := by
    intro c hc hne_c
    obtain ⟨v, hv⟩ := inv c hne_c
    let u : R := ↑(v⁻¹)
    have uc : u * c = 1 := hv ▸ v.inv_val
    have cu : c * u = 1 := hv ▸ v.val_inv
    refine ⟨u, uc, cu, (hC u).mpr ?_⟩
    intro r
    symm
    calc
      r * u = (u * c) * (r * u) := by rw [uc, one_mul]
      _ = u * (c * r) * u := by rw [← mul_assoc (u * c), mul_assoc u c r]
      _ = u * (r * c) * u := by rw [(hC c).mp hc r]
      _ = (u * r) * (c * u) := by rw [← mul_assoc u r c, mul_assoc (u * r)]
      _ = u * r := by rw [cu, mul_one]
  have inverse_inside : ∀ c : C, c ≠ 0 → ∃ u : C, u * c = 1 ∧ c * u = 1 := by
    intro c hc
    obtain ⟨u, uc, cu, hu⟩ := inverse_central c c.property (fun h => hc (Subtype.ext h))
    exact ⟨⟨u, hu⟩, Subtype.ext uc, Subtype.ext cu⟩
  refine ⟨⟨0, 1, nonzero⟩, commutative, ?_⟩
  intro c hc
  obtain ⟨u, _, cu⟩ := inverse_inside c hc
  exact ⟨u, cu⟩

/-- Both parts of x.ring.witt.centre-facts.solution use the same subring. -/
theorem centreFacts (R : Type*) [Ring R] :
    ∃ C : Subring R, (∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) ∧
      ((0 : R) ≠ 1 → (∀ x : R, x ≠ 0 → IsUnit x) → IsField C) := by
  have subring := centreSubring R
  obtain ⟨C, hC⟩ := subring
  have field : (0 : R) ≠ 1 → (∀ x : R, x ≠ 0 → IsUnit x) → IsField C :=
    fun hne inv => centreField hne inv C hC
  exact ⟨C, hC, field⟩

end Arche.Witt
