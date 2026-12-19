import Mathlib

set_option autoImplicit false

namespace Arche.PrimitiveProducts

open Polynomial

universe u

variable {R : Type u} [CommRing R]

/-- ring.content.gauss-ufd, definition. A gcd in the divisibility order. -/
def IsGcdOfCoeffs (d : R) (f : R[X]) : Prop :=
  (∀ i, d ∣ f.coeff i) ∧ ∀ c, (∀ i, c ∣ f.coeff i) → c ∣ d

/-- ring.content.gauss-ufd, definition. One is a gcd of the coefficients. -/
def Primitive (f : R[X]) : Prop := IsGcdOfCoeffs 1 f

/-- ring.content.gauss-ufd, first reading. Common divisors are units. -/
theorem primitive_iff {f : R[X]} :
    Primitive f ↔ ∀ d : R, (∀ i, d ∣ f.coeff i) → IsUnit d :=
  ⟨fun h d hd => isUnit_iff_dvd_one.mpr (h.2 d hd),
   fun h => ⟨fun _ => one_dvd _, fun d hd => isUnit_iff_dvd_one.mp (h d hd)⟩⟩

/-- ring.content.gauss-ufd, second reading. Compare with the integer atom's convention. -/
theorem primitive_iff_isPrimitive {f : R[X]} : Primitive f ↔ f.IsPrimitive := by
  rw [primitive_iff]
  exact ⟨fun h d hd => h d ((C_dvd_iff_dvd_coeff d f).mp hd),
    fun h d hd => h d ((C_dvd_iff_dvd_coeff d f).mpr hd)⟩

/-- ring.content.gauss-ufd, degenerate cases. Test zero and constants. -/
theorem degenerate_cases [IsDomain R] :
    ¬ Primitive (0 : R[X]) ∧ ∀ c : R, Primitive (C c) ↔ IsUnit c := by
  constructor
  · intro h
    exact not_isUnit_zero (primitive_iff.mp h 0 (fun i => by rw [coeff_zero]))
  · intro c
    rw [primitive_iff]
    constructor
    · exact fun h => h c ((C_dvd_iff_dvd_coeff c (C c)).mp dvd_rfl)
    · intro hc d hd
      have hdc : d ∣ c := by simpa using hd 0
      exact isUnit_iff_dvd_one.mpr (hdc.trans (isUnit_iff_dvd_one.mp hc))

/-- ring.content.gauss-ufd, field case and ring.content.gauss-ufd.proof, closing remark. -/
theorem field_case {K : Type u} [Field K] :
    (∀ f : K[X], Primitive f ↔ f ≠ 0) ∧ ¬ ∃ p : K, Prime p := by
  constructor
  · intro f
    constructor
    · exact fun hf h => (degenerate_cases (R := K)).1 (h ▸ hf)
    · intro hf
      apply primitive_iff.mpr
      intro d hd
      apply isUnit_iff_ne_zero.mpr
      rintro rfl
      apply hf
      ext i
      exact (zero_dvd_iff.mp (hd i)).trans (coeff_zero i).symm
  · rintro ⟨p, hp⟩
    exact hp.not_isUnit (isUnit_iff_ne_zero.mpr hp.ne_zero)

/-- ring.content.gauss-ufd.proof, step 1. Find a nonzero coefficient of the product. -/
theorem divisor_ne_zero [IsDomain R] (f g : R[X]) (hf : Primitive f) (hg : Primitive g)
    (d : R) (hd : ∀ i, d ∣ (f * g).coeff i) : f * g ≠ 0 ∧ d ≠ 0 := by
  have hf0 : f ≠ 0 := fun h => (degenerate_cases (R := R)).1 (h ▸ hf)
  have hg0 : g ≠ 0 := fun h => (degenerate_cases (R := R)).1 (h ▸ hg)
  have hfg := mul_ne_zero hf0 hg0
  have hex : ∃ i, (f * g).coeff i ≠ 0 := by
    by_contra! h
    apply hfg
    ext i
    rw [h i, coeff_zero]
  obtain ⟨i, hi⟩ := hex
  exact ⟨hfg, ne_zero_of_dvd_ne_zero hi (hd i)⟩

/-- ring.content.gauss-ufd.proof, step 2. Choose a factor and use unique factorisation. -/
theorem common_prime [IsDomain R] [UniqueFactorizationMonoid R] (d : R) (h0 : d ≠ 0)
    (hu : ¬ IsUnit d) (h : R[X]) (hd : ∀ i, d ∣ h.coeff i) :
    ∃ p : R, Prime p ∧ p ∣ d ∧ ∀ i, p ∣ h.coeff i := by
  have factorisation := WfDvdMonoid.exists_factors d h0
  obtain ⟨s, hirr, hassoc⟩ := factorisation
  have nonempty : s ≠ 0 := by
    intro he
    apply hu
    apply isUnit_iff_dvd_one.mpr
    simpa [he] using hassoc.symm.dvd
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero nonempty
  have irreducible_p : Irreducible p := hirr p hp
  have prime_p : Prime p := irreducible_p.prime
  have divides_d : p ∣ d := (Multiset.dvd_prod hp).trans hassoc.dvd
  exact ⟨p, prime_p, divides_d, fun i => divides_d.trans (hd i)⟩

/-- ring.content.gauss-ufd.proof, step 3. Apply primality to representatives. -/
theorem residue_domain (p : R) (hp : Prime p) :
    (1 : R ⧸ Ideal.span {p}) ≠ 0 ∧
    ∀ a b : R ⧸ Ideal.span {p}, a * b = 0 → a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hm : Ideal.Quotient.mk (Ideal.span {p}) 1 = 0 := by rw [map_one, h]
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)))
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hp.dvd_or_dvd

/-- ring.content.gauss-ufd.proof, step 3. Reduce coefficients modulo p. -/
noncomputable abbrev red (p : R) (h : R[X]) := h.map (Ideal.Quotient.mk (Ideal.span {p}))

/-- ring.content.gauss-ufd.proof, step 3. Test vanishing coefficient by coefficient. -/
theorem reduction_zero (p : R) (h : R[X]) : red p h = 0 ↔ ∀ i, p ∣ h.coeff i := by
  have test (i : ℕ) : (red p h).coeff i = 0 ↔ p ∣ h.coeff i := by
    rw [red, coeff_map, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro he i
    exact (test i).mp (by rw [he, coeff_zero])
  · intro hd
    ext i
    rw [coeff_zero]
    exact (test i).mpr (hd i)

/-- ring.content.gauss-ufd.proof, step 3. Reduction preserves the product. -/
theorem reduced_product (p : R) (f g : R[X]) (h : ∀ i, p ∣ (f * g).coeff i) :
    red p f * red p g = 0 := by
  calc
    _ = red p (f * g) := by unfold red; rw [Polynomial.map_mul]
    _ = 0 := (reduction_zero p _).mpr h

/-- ring.content.gauss-ufd.proof, step 4. A factor vanishes over the residue domain. -/
theorem one_factor (p : R) (f g : R[X]) (hp : Prime p) (h : red p f * red p g = 0) :
    (∀ i, p ∣ f.coeff i) ∨ ∀ i, p ∣ g.coeff i := by
  obtain ⟨one, zero⟩ := residue_domain p hp
  let : Nontrivial (R ⧸ Ideal.span {p}) := ⟨1, 0, one⟩
  let : NoZeroDivisors (R ⧸ Ideal.span {p}) := ⟨fun e => zero _ _ e⟩
  let : IsDomain (R ⧸ Ideal.span {p}) := NoZeroDivisors.to_isDomain _
  exact (mul_eq_zero.mp h).imp (reduction_zero p f).mp (reduction_zero p g).mp

/-- ring.content.gauss-ufd.proof, steps 1–4. Either factor contradicts primitivity. -/
theorem gauss_ufd (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (f g : R[X]) (hf : Primitive f) (hg : Primitive g) : Primitive (f * g) := by
  apply primitive_iff.mpr
  intro d hd
  by_contra hu
  obtain ⟨_, h0⟩ := divisor_ne_zero f g hf hg d hd
  obtain ⟨p, hp, _, hprod⟩ := common_prime d h0 hu (f * g) hd
  have hz := reduced_product p f g hprod
  rcases one_factor p f g hp hz with h | h
  · exact hp.not_isUnit (primitive_iff.mp hf p h)
  · exact hp.not_isUnit (primitive_iff.mp hg p h)

end Arche.PrimitiveProducts
