import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card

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

/-- Steps 1 to 4 of ring.witt.centre-field.proof for a given subring of central elements.
The exact statement is divisionRingCentre. -/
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

/-- ring.witt.centre-field, ring.witt.centre-field.proof and
x.ring.witt.centre-facts.field.solution: the centre of a division ring with 0 ≠ 1
is a subring and a field. -/
theorem divisionRingCentre (R : Type*) [Ring R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    ∃ C : Subring R, (∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) ∧ IsField C := by
  have subring := centreSubring R
  obtain ⟨C, hC⟩ := subring
  exact ⟨C, hC, centreField hne inv C hC⟩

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

/-- Steps 2 to 4 of ring.witt.centraliser-division.proof for a given subring of elements
commuting with x. The exact statement is divisionRingCentraliser. -/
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

/-- ring.witt.centraliser-division, ring.witt.centraliser-division.proof and
x.ring.witt.centraliser-facts.division.solution: the centraliser of any element of a
division ring is a subring and a division ring, and inherits 0 ≠ 1. -/
theorem divisionRingCentraliser {R : Type*} [Ring R] (inv : ∀ y : R, y ≠ 0 → IsUnit y)
    (x : R) : ∃ Z : Subring R, (∀ r : R, r ∈ Z ↔ x * r = r * x) ∧
      (∀ y : Z, y ≠ 0 → IsUnit y) ∧ ((0 : R) ≠ 1 → (0 : Z) ≠ 1) := by
  have subring := centraliserSubring x
  obtain ⟨Z, hZ⟩ := subring
  exact ⟨Z, hZ, centraliserDivision inv x Z hZ⟩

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

/-- Additive Lagrange for ring.witt.square.proof and
x.ring.witt.square.centre.solution and x.ring.witt.square.whole.solution. -/
private theorem squareOrders {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (S : Subring R) :
    Nat.card S = 1 ∨ Nat.card S = p ∨ Nat.card S = p ^ 2 := by
  have dvd : Nat.card S ∣ p ^ 2 := by
    rw [← card]
    exact S.toAddSubgroup.card_addSubgroup_dvd_card
  obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow hp).mp dvd
  rcases Nat.eq_or_lt_of_le hk with h | h
  · exact Or.inr (Or.inr (h ▸ eq))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h | h
  · exact Or.inr (Or.inl (eq.trans (by rw [h, pow_one])))
  exact Or.inl (eq.trans (by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h), pow_zero]))

/-- Equal finite sizes in ring.witt.square.proof,
x.ring.witt.square.centre.solution and x.ring.witt.square.whole.solution. -/
private theorem fullSubring {R : Type*} [Ring R] [Finite R] (S : Subring R)
    (eq : Nat.card S = Nat.card R) : ∀ s : R, s ∈ S := by
  intro s
  have inj : Function.Injective (fun x : S => (x : R)) := Subtype.val_injective
  obtain ⟨x, hx⟩ := (inj.bijective_of_nat_card_le eq.ge).2 s
  exact hx ▸ x.property

/-- Distinct constants in ring.witt.square.proof, x.ring.witt.square.centre.solution
and x.ring.witt.square.solution. -/
private theorem squareDistinct {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) : (0 : R) ≠ 1 := by
  have many : 1 < Nat.card R := card.symm ▸ one_lt_pow₀ hp.one_lt (by simp : (2 : ℕ) ≠ 0)
  have outside : ∃ x : R, x ≠ 0 := by
    by_contra h
    exact many.ne' (Nat.card_eq_one_iff_exists.mpr ⟨0, fun x => by
      by_contra hx
      exact h ⟨x, hx⟩⟩)
  obtain ⟨x, hx⟩ := outside
  intro eq
  apply hx
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [eq]
    _ = 0 := mul_zero x

/-- Step 1 of ring.witt.square.proof and x.ring.witt.square.centre.solution. -/
theorem primeSquareCentre {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c)
    (noncommutative : ¬ ∀ a b : R, a * b = b * a) : Nat.card C = p := by
  let : Finite R := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ hp.ne_zero))
  have orders := squareOrders hp card C
  have not_whole : Nat.card C ≠ p ^ 2 := by
    intro eq
    have all_mem := fullSubring C (eq.trans card.symm)
    exact noncommutative fun a => (hC a).mp (all_mem a)
  have distinct : (0 : R) ≠ 1 := squareDistinct hp card
  have not_trivial : Nat.card C ≠ 1 := by
    intro eq
    obtain ⟨c, hc⟩ := Nat.card_eq_one_iff_exists.mp eq
    exact distinct (congrArg (fun x : C => (x : R)) ((hc 0).trans (hc 1).symm))
  exact (orders.resolve_left not_trivial).resolve_right not_whole

/-- Step 2 of ring.witt.square.proof and x.ring.witt.square.contain.solution. -/
theorem primeSquareContain {R : Type*} [Ring R] (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) (r : R) (Z : Subring R)
    (hZ : ∀ s : R, s ∈ Z ↔ r * s = s * r) : (r ∈ Z ∧ C ≤ Z) ∧ (r ∉ C → C < Z) := by
  have contains_r : r ∈ Z := (hZ r).mpr rfl
  have contains_centre : C ≤ Z := by
    intro c hc
    have mem : c ∈ {y : R | ∀ x : R, y * x = x * y} := (hC c).mp hc
    rw [centreIsIntersection R] at mem
    exact (hZ c).mpr (Set.mem_iInter.mp mem r)
  have strict : r ∉ C → C < Z :=
    fun hr => lt_of_le_not_ge contains_centre (fun le => hr (le contains_r))
  exact ⟨⟨contains_r, contains_centre⟩, strict⟩

/-- Step 3 of ring.witt.square.proof and x.ring.witt.square.whole.solution. -/
theorem primeSquareWhole {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) (r : R) (hr : r ∉ C) (Z : Subring R)
    (hZ : ∀ s : R, s ∈ Z ↔ r * s = s * r) : ∀ s : R, s ∈ Z := by
  let : Finite R := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ hp.ne_zero))
  have noncommutative : ¬ ∀ a b : R, a * b = b * a := fun h => hr ((hC r).mpr (h r))
  have centre_order := primeSquareCentre hp card C hC noncommutative
  have containments := primeSquareContain C hC r Z hZ
  have larger : p < Nat.card Z := by
    rw [← centre_order]
    have strict := containments.2 hr
    let f : C → Z := fun c => ⟨c, strict.le c.property⟩
    have inj : Function.Injective f :=
      fun _ _ h => Subtype.ext (congrArg (fun z : Z => (z : R)) h)
    apply lt_of_not_ge
    intro le
    apply strict.not_ge
    intro s hs
    obtain ⟨c, hc⟩ := (inj.bijective_of_nat_card_le le).2 ⟨s, hs⟩
    have eq : (c : R) = s := congrArg Subtype.val hc
    exact eq ▸ c.property
  have orders := squareOrders hp card Z
  have full_order : Nat.card Z = p ^ 2 :=
    (orders.resolve_left (hp.one_lt.trans larger).ne').resolve_left larger.ne'
  exact fullSubring Z (full_order.trans card.symm)

/-- The four steps of ring.witt.square.proof for any ring with identity of order p².
The exact statement is primeSquareDivisionRing. -/
theorem primeSquareCommutative {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) : ∀ a b : R, a * b = b * a := by
  by_contra noncommutative
  have centre := centreSubring R
  obtain ⟨C, hC⟩ := centre
  have outside : ∃ r : R, r ∉ C := by
    by_contra h
    apply noncommutative
    intro a
    apply (hC a).mp
    by_contra ha
    exact h ⟨a, ha⟩
  obtain ⟨r, hr⟩ := outside
  have centraliser := centraliserSubring r
  obtain ⟨Z, hZ⟩ := centraliser
  have whole := primeSquareWhole hp card C hC r hr Z hZ
  have central : r ∈ C := (hC r).mpr fun s => (hZ s).mp (whole s)
  exact hr central

/-- ring.witt.square, ring.witt.square.proof and x.ring.witt.square.contradiction.solution:
a division ring of order p² is commutative. The argument never takes an inverse. -/
theorem primeSquareDivisionRing {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (_inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    ∀ a b : R, a * b = b * a :=
  primeSquareCommutative hp card

/-- x.ring.witt.square.centre.solution: under the contradiction hypothesis the centre is a
proper subring with p elements. -/
theorem primeSquareCentrePart {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (_inv : ∀ x : R, x ≠ 0 → IsUnit x)
    (noncommutative : ¬ ∀ a b : R, a * b = b * a) :
    ∃ C : Subring R, (∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) ∧ C ≠ ⊤ ∧ Nat.card C = p := by
  have subring := centreSubring R
  obtain ⟨C, hC⟩ := subring
  have proper : C ≠ ⊤ := fun eq =>
    noncommutative fun a => (hC a).mp (eq.symm ▸ Subring.mem_top a)
  exact ⟨C, hC, proper, primeSquareCentre hp card C hC noncommutative⟩

/-- x.ring.witt.square.contain.solution: for every r, its centraliser
contains r and the centre, with strict inclusion if r is noncentral. -/
theorem primeSquareContainPart {R : Type*} [Ring R] {p : ℕ} (_hp : p.Prime)
    (_card : Nat.card R = p ^ 2) (_inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    ∃ C : Subring R, (∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) ∧
      ∀ r : R, ∃ Z : Subring R, (∀ s : R, s ∈ Z ↔ r * s = s * r) ∧
        r ∈ Z ∧ C ≤ Z ∧ (r ∉ C → C < Z) := by
  have subring := centreSubring R
  obtain ⟨C, hC⟩ := subring
  refine ⟨C, hC, fun r => ?_⟩
  -- Form the centraliser for arbitrary r.
  have centraliser := centraliserSubring r
  obtain ⟨Z, hZ⟩ := centraliser
  -- Both memberships precede the conditional strictness.
  have contain := primeSquareContain C hC r Z hZ
  exact ⟨Z, hZ, contain.1.1, contain.1.2, contain.2⟩

/-- x.ring.witt.square.whole.solution: for every r outside the centre, its centraliser is
the whole ring. -/
theorem primeSquareWholePart {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (_inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    ∃ C : Subring R, (∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) ∧
      ∀ r : R, r ∉ C → ∃ Z : Subring R, (∀ s : R, s ∈ Z ↔ r * s = s * r) ∧ Z = ⊤ := by
  have subring := centreSubring R
  obtain ⟨C, hC⟩ := subring
  refine ⟨C, hC, fun r hr => ?_⟩
  have centraliser := centraliserSubring r
  obtain ⟨Z, hZ⟩ := centraliser
  have whole := primeSquareWhole hp card C hC r hr Z hZ
  exact ⟨Z, hZ, (Subring.eq_top_iff' Z).mpr whole⟩

/-- x.ring.witt.square.solution, including the final field criterion. -/
theorem primeSquareField {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (card : Nat.card R = p ^ 2) (inv : ∀ x : R, x ≠ 0 → IsUnit x) : IsField R := by
  have commutative := primeSquareCommutative hp card
  have distinct : (0 : R) ≠ 1 := squareDistinct hp card
  have inverses : ∀ x : R, x ≠ 0 → ∃ y : R, x * y = 1 := by
    intro x hx
    obtain ⟨u, hu⟩ := inv x hx
    exact ⟨↑(u⁻¹), hu ▸ u.val_inv⟩
  exact ⟨⟨0, 1, distinct⟩, commutative, fun {x} => inverses x⟩

end Arche.Witt
