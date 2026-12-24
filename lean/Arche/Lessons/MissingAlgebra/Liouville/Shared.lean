import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! Orders at an irreducible polynomial `p` for the elements of `F(t)`, where `t` is transcendental
over the differential field `F` and `t'` is a polynomial `q(t)`. The field `Ω` is any differential
field that contains `F(t)`. The logarithmic derivative `u'/u` is Mathlib's `Differential.logDeriv`. -/

open Polynomial Differential IntermediateField

namespace Arche.Lessons.MissingAlgebra.Liouville.Shared

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {t : Ω} {p : F[X]}

/-- `g` has no pole at `p`: it is `0` or its order is at least `0`. -/
def Reg (t : Ω) (p : F[X]) (g : Ω) : Prop :=
  ∃ A B : F[X], ¬ p ∣ B ∧ g = aeval t A / aeval t B

/-- `g` has the order `k` at `p`: `g = p^k A/B` with `A` and `B` not divisible by `p`. -/
def Ord (t : Ω) (p : F[X]) (g : Ω) (k : ℤ) : Prop :=
  ∃ A B : F[X], ¬ p ∣ A ∧ ¬ p ∣ B ∧ g = aeval t p ^ k * (aeval t A / aeval t B)

theorem ev_ne (ht : Transcendental F t) {B : F[X]} (h : B ≠ 0) : aeval t B ≠ 0 :=
  fun h0 => h ((transcendental_iff.1 ht) B h0)

theorem ev_inj (ht : Transcendental F t) {A B : F[X]} (h : aeval t A = aeval t B) : A = B :=
  (transcendental_iff_injective.1 ht) h

theorem ne_of_not_dvd {B : F[X]} (h : ¬ p ∣ B) : B ≠ 0 := fun h0 => h (h0 ▸ dvd_zero p)

theorem Reg.poly (hp : Irreducible p) (A : F[X]) : Reg t p (aeval t A) :=
  ⟨A, 1, fun h => hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩

theorem Reg.const (hp : Irreducible p) (a : F) : Reg t p (algebraMap F Ω a) := by
  simpa using Reg.poly (t := t) hp (C a)

theorem Reg.add (ht : Transcendental F t) (hp : Irreducible p) {g h : Ω} (hg : Reg t p g)
    (hh : Reg t p h) : Reg t p (g + h) := by
  obtain ⟨A, B, hB, rfl⟩ := hg
  obtain ⟨A', B', hB', rfl⟩ := hh
  refine ⟨A * B' + B * A', B * B', fun h => (hp.prime.dvd_or_dvd h).elim hB hB', ?_⟩
  have h1 := ev_ne ht (ne_of_not_dvd hB)
  have h2 := ev_ne ht (ne_of_not_dvd hB')
  simp only [map_add, map_mul]
  field_simp

theorem Reg.mul (hp : Irreducible p) {g h : Ω} (hg : Reg t p g)
    (hh : Reg t p h) : Reg t p (g * h) := by
  obtain ⟨A, B, hB, rfl⟩ := hg
  obtain ⟨A', B', hB', rfl⟩ := hh
  refine ⟨A * A', B * B', fun h => (hp.prime.dvd_or_dvd h).elim hB hB', ?_⟩
  simp only [map_mul, div_mul_div_comm]

theorem Reg.neg {g : Ω} (hg : Reg t p g) : Reg t p (-g) := by
  obtain ⟨A, B, hB, rfl⟩ := hg
  exact ⟨-A, B, hB, by simp [neg_div]⟩

theorem Reg.sub (ht : Transcendental F t) (hp : Irreducible p) {g h : Ω} (hg : Reg t p g)
    (hh : Reg t p h) : Reg t p (g - h) := sub_eq_add_neg g h ▸ hg.add ht hp hh.neg

theorem Reg.sum (ht : Transcendental F t) (hp : Irreducible p) {ι : Type*} (s : Finset ι)
    (g : ι → Ω) (h : ∀ i ∈ s, Reg t p (g i)) : Reg t p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reg.const (t := t) hp 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add ht hp (ih fun i hi => h i (by simp [hi]))

theorem Ord.reg {g : Ω} {k : ℤ} (h : Ord t p g k) (hk : 0 ≤ k) :
    Reg t p g := by
  obtain ⟨A, B, -, hB, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  exact ⟨p ^ n * A, B, hB, by simp [mul_div_assoc]⟩

/-- An element of negative order has a pole. -/
theorem Ord.not_reg (ht : Transcendental F t) (hp : Irreducible p) {g : Ω} {k : ℤ}
    (h : Ord t p g k) (hk : k < 0) : ¬ Reg t p g := by
  rintro ⟨A', B', hB', e⟩
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
  have h1 := ev_ne ht (ne_of_not_dvd hB)
  have h2 := ev_ne ht (ne_of_not_dvd hB')
  have h3 := ev_ne ht hp.ne_zero
  have e2 : A * B' = p ^ (n + 1) * (A' * B) := by
    apply ev_inj ht
    simp only [map_mul, map_pow]
    rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, Nat.succ_eq_add_one] at e
    field_simp at e
    linear_combination e
  have : p ∣ A * B' := e2 ▸ (dvd_pow_self p n.succ_ne_zero).mul_right _
  exact (hp.prime.dvd_or_dvd this).elim hA hB'

theorem Ord.up (ht : Transcendental F t) (hp : Irreducible p) {g : Ω} {k : ℤ}
    (h : Ord t p g k) : Ord t p (aeval t p * g) (k + 1) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  exact ⟨A, B, hA, hB, by rw [zpow_add_one₀ (ev_ne ht hp.ne_zero)]; ring⟩

theorem mem_iff {g : Ω} : g ∈ F⟮t⟯ ↔ ∃ A B : F[X], g = aeval t A / aeval t B :=
  IntermediateField.mem_adjoin_simple_iff F g

/-- Every nonzero element of `F(t)` has an order. -/
theorem exists_ord (ht : Transcendental F t) (hp : Irreducible p) {g : Ω} (hg : g ∈ F⟮t⟯)
    (h0 : g ≠ 0) : ∃ k, Ord t p g k := by
  obtain ⟨A, B, rfl⟩ := mem_iff.1 hg
  have hA : A ≠ 0 := by rintro rfl; simp at h0
  have hB : B ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨A', hA', e⟩ := (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hA).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity p A = n at hA'
  obtain ⟨B', hB', e'⟩ := (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hB).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity p B = m at hB'
  · refine ⟨(n : ℤ) - m, _, _, e, e', ?_⟩
    have h3 := ev_ne ht hp.ne_zero
    rw [zpow_sub₀ h3, zpow_natCast, zpow_natCast]
    conv_lhs => rw [hA', hB']
    simp only [map_mul, map_pow]
    rw [mul_div_mul_comm]

/-- An element of `F(t)` without a pole at `p` for all `p` outside `bad` has a denominator that is
divisible by no such `p`. -/
theorem denominator (ht : Transcendental F t) {v : Ω} (hv : v ∈ F⟮t⟯) (bad : F[X] → Prop)
    (h : ∀ p : F[X], Irreducible p → p.Monic → ¬ bad p → Reg t p v) :
    ∃ A B : F[X], B ≠ 0 ∧ v = aeval t A / aeval t B ∧
      ∀ p : F[X], Irreducible p → p.Monic → p ∣ B → bad p := by
  classical
  obtain ⟨A, B, rfl⟩ := mem_iff.1 hv
  by_cases hB : B = 0
  · subst hB
    exact ⟨0, 1, one_ne_zero, by simp, fun p hp _ hd => (hp.not_isUnit (isUnit_of_dvd_one hd)).elim⟩
  have hg : EuclideanDomain.gcd A B ≠ 0 := fun h => hB (EuclideanDomain.gcd_eq_zero_iff.1 h).2
  have hc := EuclideanDomain.gcd_eq_gcd_ab A B
  have eA := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left A B)
  have eB := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right A B)
  generalize EuclideanDomain.gcd A B = g at hg hc eA eB
  generalize A / g = A' at eA
  generalize B / g = B' at eB
  generalize EuclideanDomain.gcdA A B = x at hc
  generalize EuclideanDomain.gcdB A B = y at hc
  replace hc : IsCoprime A' B' := ⟨x, y, mul_left_cancel₀ hg (by
    rw [← eA, ← eB] at hc; linear_combination -hc)⟩
  have hB' : B' ≠ 0 := by rintro rfl; exact hB (by rw [← eB, mul_zero])
  have hg' := ev_ne ht hg
  have e : aeval t A / aeval t B = aeval t A' / aeval t B' := by
    rw [← eA, ← eB, map_mul, map_mul, mul_div_mul_left _ _ hg']
  refine ⟨A', B', hB', e, fun p hp hm hd => ?_⟩
  by_contra hb
  obtain ⟨A₁, B₁, h1, e1⟩ := h p hp hm hb
  rw [e] at e1
  have e2 : A' * B₁ = B' * A₁ := by
    apply ev_inj ht
    have := ev_ne ht (ne_of_not_dvd h1)
    have := ev_ne ht hB'
    simp only [map_mul]
    field_simp at e1
    linear_combination e1
  have : p ∣ A' * B₁ := e2 ▸ hd.mul_right _
  have hA : p ∣ A' := (hp.prime.dvd_or_dvd this).resolve_right h1
  exact hp.not_isUnit (hc.isUnit_of_dvd' hA hd)

/-- A nonzero polynomial without monic irreducible divisors is a constant. -/
theorem unit_of_no_factor {B : F[X]} (hB : B ≠ 0)
    (h : ∀ p : F[X], Irreducible p → p.Monic → ¬ p ∣ B) : ∃ c : F, c ≠ 0 ∧ B = C c := by
  classical
  have hu : IsUnit B := by
    by_contra hu
    obtain ⟨r, hr, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hB
    have ha : Associated (normalize r) r := normalize_associated r
    exact h _ (ha.symm.irreducible hr) (monic_normalize hr.ne_zero) (ha.dvd.trans hd)
  obtain ⟨c, hc, rfl⟩ := isUnit_iff.1 hu
  exact ⟨c, hc.ne_zero, rfl⟩

section Derivative
variable [Differential F] [Differential Ω] [DifferentialAlgebra F Ω] {q : F[X]}

omit [Field Ω] [Algebra F Ω] [Differential Ω] [DifferentialAlgebra F Ω] in
/-- The coefficients of the derivative of `∑ a_i t^i` for `t' = β t` are `a_i' + i a_i β`. -/
theorem coeff_exp (β : F) (W : F[X]) (i : ℕ) :
    (implicitDeriv (C β * X) W).coeff i = (W.coeff i)′ + β * (i * W.coeff i) := by
  cases i with
  | zero => simp [implicitDeriv, mul_assoc]
  | succ m =>
    simp only [implicitDeriv, add_apply, coeff_add, coeff_mapCoeffs, smul_apply,
      Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, mul_assoc, coeff_C_mul,
      coeff_X_mul, coeff_derivative]
    push_cast; ring

/-- The derivative of a quotient of polynomials in `t`, with `δ = implicitDeriv q`. -/
theorem deriv_quot (hq : t′ = aeval t q) (A B : F[X]) (hB : aeval t B ≠ 0) :
    (aeval t A / aeval t B)′ =
      aeval t (implicitDeriv q A * B - A * implicitDeriv q B) / aeval t (B * B) := by
  rw [Derivation.leibniz_div, deriv_aeval_eq_implicitDeriv t q hq, deriv_aeval_eq_implicitDeriv t q hq]
  simp only [map_mul, map_sub, smul_eq_mul]
  field_simp

theorem Reg.deriv (ht : Transcendental F t) (hq : t′ = aeval t q) (hp : Irreducible p) {g : Ω}
    (hg : Reg t p g) : Reg t p g′ := by
  obtain ⟨A, B, hB, rfl⟩ := hg
  exact ⟨_, B * B, fun h => (hp.prime.dvd_or_dvd h).elim hB hB,
    deriv_quot hq A B (ev_ne ht (ne_of_not_dvd hB))⟩

/-- fld.liouville.poles.proof, step 2: if `p` does not divide `p'`, the derivative lowers an order
`k ≠ 0` by exactly one. -/
theorem Ord.deriv [CharZero F] (ht : Transcendental F t) (hq : t′ = aeval t q)
    (hp : Irreducible p) (hd : ¬ p ∣ implicitDeriv q p) {g : Ω} {k : ℤ} (hk : k ≠ 0)
    (hg : Ord t p g k) : Ord t p g′ (k - 1) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hg
  have h1 := ev_ne ht (ne_of_not_dvd hB)
  have h3 := ev_ne ht hp.ne_zero
  refine ⟨C (k : F) * implicitDeriv q p * (A * B) +
    p * (implicitDeriv q A * B - A * implicitDeriv q B), B * B, fun h => ?_,
    fun h => (hp.prime.dvd_or_dvd h).elim hB hB, ?_⟩
  · -- the first summand is not divisible by `p`, the second one is
    have h' := (dvd_add_left (dvd_mul_right p _)).1 h
    rcases hp.prime.dvd_or_dvd h' with h' | h'
    · rcases hp.prime.dvd_or_dvd h' with h' | h'
      · exact hp.not_isUnit (isUnit_of_dvd_unit h'
          (isUnit_C.2 (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hk))))
      · exact hd h'
    · exact (hp.prime.dvd_or_dvd h').elim hA hB
  · rw [Derivation.leibniz, Derivation.leibniz_zpow, deriv_quot hq A B h1,
      deriv_aeval_eq_implicitDeriv t q hq]
    simp only [map_mul, map_add, map_sub, smul_eq_mul, zsmul_eq_mul, map_intCast]
    rw [zpow_sub_one₀ h3]
    field_simp
    ring

/-- `p'/p` has the order `-1`, also after multiplication by a constant `d ≠ 0`. -/
theorem ord_logDeriv (hq : t′ = aeval t q) (hp : Irreducible p) (hd : ¬ p ∣ implicitDeriv q p)
    {d : F} (h0 : d ≠ 0) : Ord t p (algebraMap F Ω d * Differential.logDeriv (aeval t p)) (-1) := by
  refine ⟨C d * implicitDeriv q p, 1, fun h => ?_, fun h => hp.not_isUnit (isUnit_of_dvd_one h), ?_⟩
  · rcases hp.prime.dvd_or_dvd h with h | h
    · exact hp.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.2 (isUnit_iff_ne_zero.2 h0)))
    · exact hd h
  · simp only [Differential.logDeriv, deriv_aeval_eq_implicitDeriv t q hq, map_mul, aeval_C, map_one, div_one]
    rw [zpow_neg_one]; ring

/-- The logarithmic derivative of another irreducible polynomial has no pole at `p`. -/
theorem reg_logDeriv (hq : t′ = aeval t q) {r : F[X]} (h : ¬ p ∣ r) :
    Reg t p (Differential.logDeriv (aeval t r)) :=
  ⟨implicitDeriv q r, r, h, by rw [Differential.logDeriv, deriv_aeval_eq_implicitDeriv t q hq]⟩

/-- fld.liouville.poles.proof, step 3, the first claim: the logarithmic derivative of an element of
`F(t)` is one of an element of `F` plus an integral combination of those of different monic
irreducible polynomials. -/
theorem logRep (ht : Transcendental F t) {u : Ω} (hu : u ∈ F⟮t⟯) (h0 : u ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ ∃ e : F[X] →₀ ℤ, (∀ p ∈ e.support, Irreducible p ∧ p.Monic) ∧
      Differential.logDeriv u = algebraMap F Ω (Differential.logDeriv a) + e.sum fun p k => (k : Ω) * Differential.logDeriv (aeval t p) := by
  classical
  have key : ∀ A : F[X], A ≠ 0 → ∃ a : F, a ≠ 0 ∧ ∃ e : F[X] →₀ ℤ,
      (∀ p ∈ e.support, Irreducible p ∧ p.Monic) ∧ Differential.logDeriv (aeval t A) =
        algebraMap F Ω (Differential.logDeriv a) + e.sum fun p k => (k : Ω) * Differential.logDeriv (aeval t p) := by
    intro A
    induction A using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => (h rfl).elim
    | h₂ x hx =>
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hx
      exact fun _ => ⟨c, hc.ne_zero, 0, by simp, by simp [Differential.logDeriv_algebraMap]⟩
    | h₃ A r hA hr ih =>
      intro _
      obtain ⟨a, ha, e, he, hs⟩ := ih hA
      have hl : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hr.ne_zero
      have hu : IsUnit (C r.leadingCoeff⁻¹) := isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hl))
      have hm : (r * C r.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hr.ne_zero
      have hi : Irreducible (r * C r.leadingCoeff⁻¹) := (irreducible_mul_isUnit hu).2 hr.irreducible
      have er : r = C r.leadingCoeff * (r * C r.leadingCoeff⁻¹) := by
        rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hl, C_1, mul_one]
      refine ⟨r.leadingCoeff * a, mul_ne_zero hl ha, e + Finsupp.single (r * C r.leadingCoeff⁻¹) 1,
        fun p hp => ?_, ?_⟩
      · rcases Finset.mem_union.1 (Finsupp.support_add hp) with hp | hp
        · exact he p hp
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
          exact ⟨hi, hm⟩
      · rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
          Finsupp.sum_single_index (by simp), Differential.logDeriv_mul _ _ hl ha, map_add]
        have h1 : Differential.logDeriv (aeval t r) =
            algebraMap F Ω (Differential.logDeriv r.leadingCoeff) +
              Differential.logDeriv (aeval t (r * C r.leadingCoeff⁻¹)) := by
          conv_lhs => rw [er]
          rw [map_mul, aeval_C, Differential.logDeriv_mul _ _ ((_root_.map_ne_zero _).2 hl)
            (ev_ne ht hi.ne_zero), logDeriv_algebraMap]
        rw [map_mul, Differential.logDeriv_mul _ _ (ev_ne ht hr.ne_zero) (ev_ne ht hA), h1, hs]
        push_cast
        ring
  obtain ⟨A, B, rfl⟩ := mem_iff.1 hu
  have hA : A ≠ 0 := by rintro rfl; simp at h0
  have hB : B ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨a, ha, e, he, hs⟩ := key A hA
  obtain ⟨b, hb, e', he', hs'⟩ := key B hB
  refine ⟨a / b, div_ne_zero ha hb, e - e', fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_sub hp) with hp | hp
    exacts [he p hp, he' p hp]
  · rw [Finsupp.sum_sub_index (by intros; push_cast; ring), Differential.logDeriv_div _ _ ha hb, map_sub,
      Differential.logDeriv_div _ _ (ev_ne ht hA) (ev_ne ht hB), hs, hs']
    ring

end Derivative

end Arche.Lessons.MissingAlgebra.Liouville.Shared
