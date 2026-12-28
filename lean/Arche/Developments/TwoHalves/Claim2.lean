import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.NNRat.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoHalves.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.factors.pid-unique.two-halves`, stated in
the section "Two things are needed", in the question about rational exponents.
-/

noncomputable section

open AddMonoidAlgebra

/-- The ring of the "polynomials" over `K` with rational exponents at least `0`. `single q c` is
`c X^q`. -/
abbrev P (K : Type*) [Field K] := AddMonoidAlgebra K ℚ≥0

variable {K : Type*} [Field K]

/-- The power `X^q`. -/
def pow (q : ℚ≥0) : P K := single q 1

theorem pow_ne_zero (q : ℚ≥0) : (pow q : P K) ≠ 0 := by
  rw [pow, Ne, single_eq_zero]
  exact one_ne_zero

theorem pow_add (q r : ℚ≥0) : (pow (q + r) : P K) = pow q * pow r := by
  simp [pow, single_mul_single]

/-- A factor of a term `c X^q` with `c ≠ 0` is a term of this kind. -/
theorem factor {f g : P K} {q : ℚ≥0} {c : K} (hc : c ≠ 0) (h : f * g = single q c) :
    ∃ r d, d ≠ 0 ∧ r ≤ q ∧ f = single r d := by
  have h0 : f * g ≠ 0 := by rw [h, Ne, single_eq_zero]; exact hc
  have hf : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun e => left_ne_zero_of_mul h0 (by ext k; rw [e]; rfl)
  have hg : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun e => right_ne_zero_of_mul h0 (by ext k; rw [e]; rfl)
  -- a sum of exponents that occurs only once is `q`
  have key {a b : ℚ≥0} (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
      (hu : UniqueAdd f.coeff.support g.coeff.support a b) : a + b = q := by
    have h1 := coeff_mul_add_of_uniqueAdd hu
    rw [h, coeff_single, Finsupp.single_apply] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) h1.symm
  have hcard : f.coeff.support.card * g.coeff.support.card ≤ 1 := by
    by_contra! hlt
    obtain ⟨p, hp, p', hp', hne, u, u'⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hlt
    rw [Finset.mem_product] at hp hp'
    have e : p'.1 + p'.2 = p.1 + p.2 := by rw [key hp.1 hp.2 u, key hp'.1 hp'.2 u']
    obtain ⟨e1, e2⟩ := u hp'.1 hp'.2 e
    exact hne (Prod.ext e1.symm e2.symm)
  have h1 : f.coeff.support.card = 1 := by
    have := hf.card_pos
    have := hg.card_pos
    nlinarith
  obtain ⟨r, d, hd, e⟩ := Finsupp.card_support_eq_one'.mp h1
  have e' : f = single r d := by ext k; rw [e]; rfl
  obtain ⟨b, hb⟩ := hg
  refine ⟨r, d, hd, ?_, e'⟩
  have h2 : f.coeff.support = {r} := by rw [e, Finsupp.support_single r hd]
  have h3 : g.coeff.support = {b} := by
    have := Finset.card_pos.mpr ⟨b, hb⟩
    rw [h1, one_mul] at hcard
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show g.coeff.support.card = 1 by omega)
    rw [hx, Finset.mem_singleton] at hb
    rw [hx, hb]
  have h4 := key (a := r) (b := b) (by simp [h2]) hb fun x y hx hy _ => by
    rw [h2, Finset.mem_singleton] at hx
    rw [h3, Finset.mem_singleton] at hy
    exact ⟨hx, hy⟩
  rw [← h4]
  exact le_self_add

theorem not_isUnit {q : ℚ≥0} (hq : 0 < q) : ¬ IsUnit (pow q : P K) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_right_inv
  obtain ⟨r, d, _, hr, e⟩ := factor (q := 0) one_ne_zero (hg.trans one_def)
  have h1 : r = q := by
    rw [pow, single_inj] at e
    rcases e with e | e
    · exact e.1.symm
    · exact (one_ne_zero e.1).elim
  exact absurd hr (by rw [h1]; exact not_le.mpr hq)

/-- No factor of `X` is irreducible: a term `d X^r` is a unit for `r = 0`, and it can be split for
`r > 0`. -/
theorem not_irreducible {f : P K} (h : f ∣ pow 1) : ¬ Irreducible f := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨r, d, hd, _, rfl⟩ := factor one_ne_zero hg.symm
  intro hi
  have hu : IsUnit (single 0 d : P K) :=
    IsUnit.of_mul_eq_one (single 0 d⁻¹) (by rw [single_mul_single, mul_inv_cancel₀ hd, add_zero]; rfl)
  rcases eq_or_ne r 0 with rfl | hr
  · exact hi.not_isUnit hu
  · have hr2 : 0 < r / 2 := by positivity
    have e : (single r d : P K) = (single 0 d * pow (r / 2)) * pow (r / 2) := by
      simp [pow, single_mul_single]
    refine (hi.isUnit_or_isUnit e).elim (fun h => ?_) (not_isUnit hr2)
    exact not_isUnit hr2 (isUnit_of_mul_isUnit_right h)

/-- The claim `m2`, for every field `K`. Also: the ring is an integral domain, and the factors of `X` are
exactly the terms `d X^r` with a constant `d ≠ 0` and an exponent `r` from `0` to `1`. -/
theorem certificate (K : Type*) [Field K] :
    IsDomain (P K) ∧
    (∀ q : ℚ≥0, 0 < q → (pow q : P K) ≠ 0 ∧ ¬ IsUnit (pow q : P K) ∧
      (pow q : P K) = pow (q / 2) * pow (q / 2)) ∧
    (¬ ∃ s : Multiset (P K), (∀ p ∈ s, Irreducible p) ∧ s.prod = pow 1) ∧
    (∀ f : P K, f ∣ pow 1 ↔ ∃ (r : ℚ≥0) (d : K), d ≠ 0 ∧ r ≤ 1 ∧ f = single r d) := by
  refine ⟨inferInstance, fun q hq => ⟨pow_ne_zero q, not_isUnit hq, ?_⟩, ?_, fun f => ⟨?_, ?_⟩⟩
  · rw [← pow_add, add_halves]
  · rintro ⟨s, hs, h⟩
    rcases s.empty_or_exists_mem with rfl | ⟨p, hp⟩
    · rw [Multiset.prod_zero] at h
      exact not_isUnit one_pos (h ▸ isUnit_one)
    · exact not_irreducible (h ▸ Multiset.dvd_prod hp) (hs p hp)
  · rintro ⟨g, hg⟩
    exact factor one_ne_zero hg.symm
  · rintro ⟨r, d, hd, hr, rfl⟩
    refine ⟨single (1 - r) d⁻¹, ?_⟩
    rw [single_mul_single, mul_inv_cancel₀ hd, add_tsub_cancel_of_le hr, pow]

end

end Arche.Developments.TwoHalves.Claim2
