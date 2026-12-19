import Mathlib

set_option autoImplicit false

namespace Arche.PrimeElements

universe u

/-- ring.factors.prime-irreducible, prime clause via the principal ideal. -/
def IsPrimeElement {R : Type u} [CommRing R] (a : R) : Prop :=
  (Ideal.span ({a} : Set R)).IsPrime

/-- ring.factors.prime-irreducible, irreducible clause via factorisations. -/
def IsIrreducibleElement {R : Type u} [CommRing R] (a : R) : Prop :=
  ¬ IsUnit a ∧ ∀ b c : R, a = b * c → IsUnit b ∨ IsUnit c

variable {R : Type u}

/-- ring.factors.associates, mutual divisibility gives exactly equality of ideals. -/
theorem associates_iff [CommRing R] (a b : R) :
    Ideal.span {a} = Ideal.span {b} ↔ (∃ c, b = a * c) ∧ (∃ d, a = b * d) := by
  rw [le_antisymm_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, and_comm]
  rfl

/-- ring.factors.prime-irreducible, division test and comparison with Mathlib. -/
theorem definitions_agree [CommRing R] [IsDomain R] (a : R) :
    (IsPrimeElement a ↔ ¬ IsUnit a ∧ ∀ b c : R, a ∣ b * c → a ∣ b ∨ a ∣ c) ∧
    (a ≠ 0 → (IsPrimeElement a ↔ Prime a)) ∧
    (IsIrreducibleElement a ↔ Irreducible a) := by
  have mem (x : R) : x ∈ Ideal.span {a} ↔ a ∣ x := Ideal.mem_span_singleton
  have top : Ideal.span {a} = ⊤ ↔ IsUnit a := by
    rw [Ideal.eq_top_iff_one, mem, isUnit_iff_exists_inv]
    exact exists_congr fun _ => eq_comm
  have division : IsPrimeElement a ↔ ¬ IsUnit a ∧ ∀ b c : R, a ∣ b * c → a ∣ b ∨ a ∣ c := by
    constructor
    · intro hp
      exact ⟨fun h => hp.ne_top' (top.mpr h), fun b c h =>
        (hp.mem_or_mem' ((mem (b * c)).mpr h)).imp (mem b).mp (mem c).mp⟩
    · rintro ⟨hn, hd⟩
      exact ⟨fun h => hn (top.mp h), fun {b c} h =>
        (hd b c ((mem _).mp h)).imp (mem b).mpr (mem c).mpr⟩
  refine ⟨division, ?_, ?_⟩
  · intro h
    unfold Prime
    exact division.trans ⟨fun x => ⟨h, x⟩, fun x => x.2⟩
  · exact ⟨fun h => ⟨h.1, fun {b c} => h.2 b c⟩,
      fun h => ⟨h.not_isUnit, fun _ _ e => h.isUnit_or_isUnit e⟩⟩

/-- ring.factors.prime-is-irreducible.proof, step 1 (nonunit). -/
theorem nonunit [CommRing R] {a : R} (ha : IsPrimeElement a) : ¬ IsUnit a := by
  intro hu
  obtain ⟨d, hd⟩ := hu.exists_right_inv
  have one : (1 : R) ∈ Ideal.span {a} := Ideal.mem_span_singleton.mpr ⟨d, hd.symm⟩
  exact ha.ne_top' ((Ideal.eq_top_iff_one _).mpr one)

/-- ring.factors.prime-is-irreducible.proof, step 2 (factor). -/
theorem factor [CommRing R] {a b c : R} (ha : IsPrimeElement a) (h : a = b * c) :
    b ∈ Ideal.span {a} ∨ c ∈ Ideal.span {a} := by
  have product : b * c ∈ Ideal.span {a} := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton a)
  exact ha.mem_or_mem' product

/-- ring.factors.prime-is-irreducible.proof, step 3 (associates). -/
theorem associates [CommRing R] {a b c : R} (h : a = b * c) (hb : b ∈ Ideal.span {a}) :
    Ideal.span {a} = Ideal.span {b} := by
  have ba : Ideal.span {b} ≤ Ideal.span {a} := (Ideal.span_singleton_le_iff_mem _).mpr hb
  have ab : Ideal.span {a} ≤ Ideal.span {b} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨c, h⟩)
  exact le_antisymm ab ba

/-- ring.factors.prime-is-irreducible.proof, step 4 (cancel). -/
theorem cancel [CommRing R] [IsDomain R] {a b c : R} (ha : a ≠ 0) (h : a = b * c)
    (hab : Ideal.span {a} = Ideal.span {b}) : ∃ d, b = a * d ∧ d * c = 1 ∧ c * d = 1 := by
  have hb : b ∈ Ideal.span {a} := by
    rw [hab]
    exact Ideal.subset_span (Set.mem_singleton b)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hb
  have product : a * (1 - d * c) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hd, ← h, sub_self]
  have dc : d * c = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left ha)).symm
  exact ⟨d, hd, dc, (mul_comm c d).trans dc⟩

/-- ring.factors.prime-is-irreducible.proof, steps 1–4 with both choices of factor. -/
theorem prime_is_irreducible (R : Type u) [CommRing R] [IsDomain R] (a : R)
    (ha : IsPrimeElement a) (h0 : a ≠ 0) : IsIrreducibleElement a := by
  refine ⟨nonunit ha, ?_⟩
  intro b c h
  rcases factor ha h with hb | hc
  · obtain ⟨d, _, _, cd⟩ := cancel h0 h (associates h hb)
    exact Or.inr (isUnit_iff_exists_inv.mpr ⟨d, cd⟩)
  · have swapped : a = c * b := h.trans (mul_comm b c)
    obtain ⟨d, _, _, bd⟩ := cancel h0 swapped (associates swapped hc)
    exact Or.inl (isUnit_iff_exists_inv.mpr ⟨d, bd⟩)

/-- ring.factors.false-every-prime.witness, steps 1–3 in every domain. -/
theorem zero_witness (R : Type u) [CommRing R] [IsDomain R] :
    ¬ IsUnit (0 : R) ∧ IsPrimeElement (0 : R) ∧ ¬ IsIrreducibleElement (0 : R) := by
  have nonunitZero : ¬ IsUnit (0 : R) := by
    intro hu
    obtain ⟨d, hd⟩ := hu.exists_right_inv
    exact zero_ne_one ((zero_mul d).symm.trans hd)
  have primeZero : IsPrimeElement (0 : R) := by
    have mem (x : R) : x ∈ Ideal.span {(0 : R)} ↔ x = 0 := by
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨d, hd⟩
        exact hd.trans (zero_mul d)
      · exact fun h => ⟨0, h.trans (zero_mul _).symm⟩
    constructor
    · intro top
      exact one_ne_zero ((mem 1).mp ((Ideal.eq_top_iff_one _).mp top))
    · intro b c h
      exact (mul_eq_zero.mp ((mem _).mp h)).imp (mem b).mpr (mem c).mpr
  have reducible : ¬ IsIrreducibleElement (0 : R) := by
    intro hi
    exact (hi.2 0 0 (zero_mul _).symm).elim nonunitZero nonunitZero
  exact ⟨nonunitZero, primeZero, reducible⟩

/-- ring.factors.false-every-prime.witness, specialise steps 1–3 to refute the claim. -/
theorem false_every_prime :
    (IsPrimeElement (0 : ℤ) ∧ ¬ IsIrreducibleElement (0 : ℤ)) ∧
    ¬ ∀ (R : Type u) [CommRing R] [IsDomain R] (a : R), IsPrimeElement a → IsIrreducibleElement a := by
  refine ⟨(zero_witness ℤ).2, ?_⟩
  intro all
  let e : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  let : IsDomain (ULift.{u} ℤ) := e.injective.isDomain e
  have h := (zero_witness (ULift.{u} ℤ)).2
  exact h.2 (all _ 0 h.1)

/-- ring.factors.false-every-prime.witness, steps 1–3 and the universal refutation. -/
theorem every_prime_fails :
    (∀ (R : Type u) [CommRing R] [IsDomain R],
      ¬ IsUnit (0 : R) ∧ IsPrimeElement (0 : R) ∧ ¬ IsIrreducibleElement (0 : R)) ∧
    (IsPrimeElement (0 : ℤ) ∧ ¬ IsIrreducibleElement (0 : ℤ)) ∧
    ¬ ∀ (R : Type u) [CommRing R] [IsDomain R] (a : R), IsPrimeElement a → IsIrreducibleElement a :=
  ⟨zero_witness, false_every_prime⟩

end Arche.PrimeElements
