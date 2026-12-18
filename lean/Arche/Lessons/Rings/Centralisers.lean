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

/-- ring.witt.centraliser-subring, ring.witt.centraliser-subring.proof
and x.ring.witt.centraliser-facts.subring.solution. -/
theorem centraliserSubring {R : Type*} [Ring R] (x : R) :
    ∃ Z : Subring R, ∀ r : R, r ∈ Z ↔ x * r = r * x := by
  let P := fun r : R => x * r = r * x
  have constants : P 0 ∧ P 1 :=
    ⟨(mul_zero x).trans (zero_mul x).symm, (mul_one x).trans (one_mul x).symm⟩
  have differences : ∀ {r s : R}, P r → P s → P (r - s) := by
    intro r s hr hs
    calc
      x * (r - s) = x * r - x * s := mul_sub x r s
      _ = r * x - s * x := congrArg₂ (· - ·) hr hs
      _ = (r - s) * x := (sub_mul r s x).symm
  have negation : ∀ {s : R}, P s → P (-s) := by
    intro s hs
    rw [← zero_sub s]
    exact differences constants.1 hs
  have addition : ∀ {r s : R}, P r → P s → P (r + s) := by
    intro r s hr hs
    rw [← sub_neg_eq_add, ← zero_sub s]
    exact differences hr (differences constants.1 hs)
  have products : ∀ {r s : R}, P r → P s → P (r * s) := by
    intro r s hr hs
    calc
      x * (r * s) = (x * r) * s := (mul_assoc x r s).symm
      _ = (r * x) * s := congrArg (· * s) hr
      _ = r * (x * s) := mul_assoc r x s
      _ = r * (s * x) := congrArg (r * ·) hs
      _ = (r * s) * x := (mul_assoc r s x).symm
  exact ⟨{ carrier := {r | P r}
           zero_mem' := constants.1
           one_mem' := constants.2
           neg_mem' := negation
           add_mem' := addition
           mul_mem' := products }, fun _ => Iff.rfl⟩

/-- ring.witt.centre-intersection, ring.witt.centre-intersection.proof
and x.ring.witt.centraliser-facts.intersection.solution. -/
theorem centreIsIntersection (R : Type*) [Ring R] :
    {c : R | ∀ r : R, c * r = r * c} = ⋂ x : R, {r : R | x * r = r * x} := by
  have central_in_all : {c : R | ∀ r : R, c * r = r * c} ⊆
      ⋂ x : R, {r : R | x * r = r * x} := by
    intro c hc
    exact Set.mem_iInter.mpr fun x => (hc x).symm
  have in_all_central : (⋂ x : R, {r : R | x * r = r * x}) ⊆
      {c : R | ∀ r : R, c * r = r * c} := by
    intro c hc r
    have hr : r * c = c * r := Set.mem_iInter.mp hc r
    exact hr.symm
  exact Set.Subset.antisymm central_in_all in_all_central

/-- Step 2 of ring.witt.centraliser-division.proof and
x.ring.witt.centraliser-facts.division.solution. -/
theorem centraliserInverse {R : Type*} [Ring R] {x y u : R}
    (hy : x * y = y * x) (uy : u * y = 1) (yu : y * u = 1) : x * u = u * x := by
  symm
  calc
    u * x = (u * x) * (y * u) := by rw [yu, mul_one]
    _ = u * (x * y) * u := by rw [← mul_assoc (u * x), mul_assoc u x y]
    _ = u * (y * x) * u := by rw [hy]
    _ = (u * y) * (x * u) := by rw [← mul_assoc u y x, mul_assoc (u * y)]
    _ = x * u := by rw [uy, one_mul]

/-- ring.witt.centraliser-division, ring.witt.centraliser-division.proof
and x.ring.witt.centraliser-facts.division.solution, given the subring from step 1. -/
theorem centraliserDivision {R : Type*} [Ring R] (inv : ∀ y : R, y ≠ 0 → IsUnit y)
    (x : R) (Z : Subring R) (hZ : ∀ r : R, r ∈ Z ↔ x * r = r * x) :
    (∀ y : Z, y ≠ 0 → IsUnit y) ∧ ((0 : R) ≠ 1 → (0 : Z) ≠ 1) := by
  have inverse_commutes : ∀ y : R, y ∈ Z → y ≠ 0 →
      ∃ u : R, u * y = 1 ∧ y * u = 1 ∧ u ∈ Z := by
    intro y hy hne
    obtain ⟨v, hv⟩ := inv y hne
    let u : R := ↑(v⁻¹)
    have uy : u * y = 1 := hv ▸ v.inv_val
    have yu : y * u = 1 := hv ▸ v.val_inv
    exact ⟨u, uy, yu, (hZ u).mpr (centraliserInverse ((hZ y).mp hy) uy yu)⟩
  have inverse_inside : ∀ y : Z, y ≠ 0 → IsUnit y := by
    intro y hne
    obtain ⟨u, uy, yu, hu⟩ := inverse_commutes y y.property (fun h => hne (Subtype.ext h))
    exact ⟨⟨y, ⟨u, hu⟩, Subtype.ext yu, Subtype.ext uy⟩, rfl⟩
  have distinct : (0 : R) ≠ 1 → (0 : Z) ≠ 1 :=
    fun hne h => hne (congrArg (fun z : Z => (z : R)) h)
  exact ⟨inverse_inside, distinct⟩

/-- All three parts of x.ring.witt.centraliser-facts.solution for one family of subrings. -/
theorem centraliserFacts (R : Type*) [Ring R] :
    ∃ Z : R → Subring R, (∀ x r : R, r ∈ Z x ↔ x * r = r * x) ∧
      ({c : R | ∀ r : R, c * r = r * c} = ⋂ x : R, (Z x : Set R)) ∧
      ((∀ y : R, y ≠ 0 → IsUnit y) →
        ∀ x : R, (∀ y : Z x, y ≠ 0 → IsUnit y) ∧ ((0 : R) ≠ 1 → (0 : Z x) ≠ 1)) := by
  have subring : ∃ Z : R → Subring R, ∀ x r : R, r ∈ Z x ↔ x * r = r * x :=
    Classical.axiomOfChoice (fun x : R => centraliserSubring x)
  obtain ⟨Z, hZ⟩ := subring
  have intersection : {c : R | ∀ r : R, c * r = r * c} = ⋂ x : R, (Z x : Set R) := by
    rw [centreIsIntersection R]
    exact congrArg Set.iInter (funext fun x => Set.ext fun r => (hZ x r).symm)
  have division : (∀ y : R, y ≠ 0 → IsUnit y) →
      ∀ x : R, (∀ y : Z x, y ≠ 0 → IsUnit y) ∧ ((0 : R) ≠ 1 → (0 : Z x) ≠ 1) :=
    fun inv x => centraliserDivision inv x (Z x) (hZ x)
  exact ⟨Z, hZ, intersection, division⟩

end Arche.Witt
