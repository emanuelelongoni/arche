import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic

/-!
# When does a fourth power plus a constant factor?

The comparison of coefficients in a product of two quadratic polynomials, and the polynomials
`X ^ 4 + c` over a field.
-/

namespace Arche.Lessons.Next.N1Factoring.Quartic

open Polynomial

/-- The polynomial is a product of two polynomials of positive degree. -/
def Factors {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∃ g h : R[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ f = g * h

/-! ## Factors with leading coefficient one -/

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The leading coefficients of two factors of a monic polynomial have the product `1`, so both
factors may be taken monic. -/
theorem monic_pair {f g h : R[X]} (hf : f.Monic) (e : f = g * h) :
    ∃ g' h' : R[X], g'.Monic ∧ h'.Monic ∧ g'.natDegree = g.natDegree ∧
      h'.natDegree = h.natDegree ∧ f = g' * h' := by
  have hl : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← e]; exact hf
  have hg : g.leadingCoeff ≠ 0 := left_ne_zero_of_mul_eq_one hl
  have hh : h.leadingCoeff ≠ 0 := right_ne_zero_of_mul_eq_one hl
  refine ⟨C h.leadingCoeff * g, C g.leadingCoeff * h, ?_, ?_, natDegree_C_mul hh,
    natDegree_C_mul hg, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm, hl]
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hl]
  · have : (C g.leadingCoeff * C h.leadingCoeff : R[X]) = 1 := by rw [← C_mul, hl, C_1]
    rw [e]; linear_combination -(g * h) * this

/-- A monic polynomial of positive degree without a factorisation into polynomials of positive
degree is irreducible: a constant factor divides the leading coefficient `1`. -/
theorem irreducible_of_not_factors {f : R[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (h : ¬ Factors f) : Irreducible f := by
  refine ⟨fun hu ↦ hd.ne' (natDegree_eq_zero_of_isUnit hu), fun {g k} e ↦ ?_⟩
  have hl : g.leadingCoeff * k.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← e]; exact hf
  have unit_of {p : R[X]} (h0 : p.natDegree = 0) (hu : IsUnit p.leadingCoeff) : IsUnit p := by
    rw [eq_C_of_natDegree_eq_zero h0] at hu ⊢
    rw [leadingCoeff_C] at hu
    exact isUnit_C.2 hu
  by_contra hc
  rw [not_or] at hc
  refine h ⟨g, k, Nat.pos_of_ne_zero fun h0 ↦ hc.1 (unit_of h0 (.of_mul_eq_one _ hl)),
    Nat.pos_of_ne_zero fun h0 ↦ hc.2 (unit_of h0 (.of_mul_eq_one _ (by rwa [mul_comm]))), e⟩

/-- The degrees `1, 3` and `2, 2` are the only cases for a polynomial of degree `4`. -/
theorem cases_four {f : R[X]} (hf : f.Monic) (hd : f.natDegree = 4) (h : Factors f) :
    (∃ r, f.eval r = 0) ∨
      ∃ g k : R[X], g.Monic ∧ k.Monic ∧ g.natDegree = 2 ∧ k.natDegree = 2 ∧ f = g * k := by
  obtain ⟨g, k, hg, hk, e⟩ := h
  obtain ⟨g', k', mg, mk, dg, dk, e'⟩ := monic_pair hf e
  have hs : g'.natDegree + k'.natDegree = 4 := by rw [← mg.natDegree_mul mk, ← e', hd]
  have root {p : R[X]} (mp : p.Monic) (h1 : p.natDegree = 1) (hp : p ∣ f) :
      ∃ r, f.eval r = 0 := by
    refine ⟨-p.coeff 0, ?_⟩
    obtain ⟨t, rfl⟩ := hp
    have : p = X + C (p.coeff 0) := mp.eq_X_add_C h1
    rw [eval_mul, this]; simp
  rcases (by omega : g'.natDegree = 1 ∨ k'.natDegree = 1 ∨
      (g'.natDegree = 2 ∧ k'.natDegree = 2)) with h1 | h1 | h1
  · exact .inl (root mg h1 ⟨k', e'⟩)
  · exact .inl (root mk h1 ⟨g', by rw [e', mul_comm]⟩)
  · exact .inr ⟨g', k', mg, mk, h1.1, h1.2, e'⟩

omit [IsDomain R] in
theorem monic_two {g : R[X]} (hg : g.Monic) (hd : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have h2 : g.coeff 2 = 1 := by rw [← hd]; exact hg
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hd]
  simp [Finset.sum_range_succ, h2]
  ring

omit [IsDomain R] in
/-- The comparison of coefficients. The coefficient of `X ^ 3` is `0`, so the middle terms are
opposite, and three equations remain. -/
theorem compare {m c : R} {g k : R[X]} (hg : g.Monic) (hk : k.Monic) (dg : g.natDegree = 2)
    (dk : k.natDegree = 2) (e : X ^ 4 + C m * X ^ 2 + C c = g * k) :
    ∃ u v w : R, g = X ^ 2 + C u * X + C v ∧ k = X ^ 2 - C u * X + C w ∧
      v + w - u ^ 2 = m ∧ u * (w - v) = 0 ∧ v * w = c := by
  have eg := monic_two hg dg
  have ek := monic_two hk dk
  generalize g.coeff 1 = u at eg
  generalize g.coeff 0 = v at eg
  generalize k.coeff 1 = u' at ek
  generalize k.coeff 0 = w at ek
  have e' : (X ^ 4 + C m * X ^ 2 + C c : R[X]) =
      X ^ 4 + C (u + u') * X ^ 3 + C (v + w + u * u') * X ^ 2 + C (u * w + u' * v) * X
        + C (v * w) := by
    rw [e, eg, ek]; simp only [map_add, map_mul]; ring
  have h3 := congrArg (fun t : R[X] ↦ t.coeff 3) e'
  have h2 := congrArg (fun t : R[X] ↦ t.coeff 2) e'
  have h1 := congrArg (fun t : R[X] ↦ t.coeff 1) e'
  have h0 := congrArg (fun t : R[X] ↦ t.coeff 0) e'
  simp [-map_add, -map_mul, coeff_X, coeff_C, coeff_X_pow] at h3 h2 h1 h0
  have hu : u' = -u := by linear_combination -h3
  subst hu
  refine ⟨u, v, w, eg, ?_, ?_, ?_, h0.symm⟩
  · rw [ek, map_neg]; ring
  · linear_combination -h2
  · linear_combination -h1

end Domain

/-! ## The four steps -/

section Field

variable {K : Type*} [Field K]

/-- Step 1, the first identity. -/
theorem identity_a (s : K) : (X ^ 4 + C (-s ^ 2) : K[X]) = (X ^ 2 - C s) * (X ^ 2 + C s) := by
  simp only [map_neg, map_pow]; ring

/-- Step 1, the second identity: a difference of two squares. -/
theorem identity_b {R : Type*} [CommRing R] (b : R) : (X ^ 4 + C (4 * b ^ 4) : R[X]) =
    (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2)) * (X ^ 2 + C (2 * b) * X + C (2 * b ^ 2)) := by
  have h : (X ^ 4 + C (4 * b ^ 4) : R[X]) = (X ^ 2 + C (2 * b ^ 2)) ^ 2 - (C (2 * b) * X) ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [h]; ring

theorem monic_four (c : K) : (X ^ 4 + C c : K[X]).Monic := monic_X_pow_add_C c four_ne_zero

theorem natDegree_four (c : K) : (X ^ 4 + C c : K[X]).natDegree = 4 := natDegree_X_pow_add_C

/-- Step 2. A root `r` gives `c = -(r ^ 2) ^ 2`. -/
theorem of_root {c r : K} (h : (X ^ 4 + C c : K[X]).eval r = 0) : c = -(r ^ 2) ^ 2 := by
  simp at h; linear_combination h

/-- Step 3. Two quadratic factors. -/
theorem of_quadratics {c : K} {g k : K[X]} (hg : g.Monic) (hk : k.Monic) (dg : g.natDegree = 2)
    (dk : k.natDegree = 2) (e : X ^ 4 + C c = g * k) :
    (∃ s : K, c = -s ^ 2) ∨ ∃ b : K, c = 4 * b ^ 4 := by
  obtain ⟨u, v, w, -, -, h2, h1, h0⟩ :=
    compare (m := 0) (c := c) hg hk dg dk (by rw [← e]; simp)
  by_cases hu : u = 0
  · subst hu
    exact .inl ⟨v, by rw [← h0]; linear_combination v * h2⟩
  · have hw : w = v := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    subst hw
    have h2u : 2 * w = u ^ 2 := by linear_combination h2
    have two : (2 : K) ≠ 0 := by
      intro h; rw [h, zero_mul] at h2u; exact hu (pow_eq_zero_iff two_ne_zero |>.1 h2u.symm)
    have hv : w = 2 * (u / 2) ^ 2 := by
      field_simp; linear_combination h2u
    refine .inr ⟨u / 2, ?_⟩
    rw [← h0]; nth_rw 1 2 [hv]; ring

/-- Steps 1 to 3 together. -/
theorem factors_iff (c : K) :
    Factors (X ^ 4 + C c : K[X]) ↔ (∃ s : K, c = -s ^ 2) ∨ ∃ b : K, c = 4 * b ^ 4 := by
  constructor
  · intro h
    rcases cases_four (monic_four c) (natDegree_four c) h with ⟨r, hr⟩ | ⟨g, k, hg, hk, dg, dk, e⟩
    · exact .inl ⟨r ^ 2, of_root hr⟩
    · exact of_quadratics hg hk dg dk e
  · rintro (⟨s, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨_, _, ?_, ?_, identity_a s⟩ <;> [rw [natDegree_X_pow_sub_C]; rw [natDegree_X_pow_add_C]]
        <;> norm_num
    · refine ⟨_, _, ?_, ?_, identity_b b⟩
      · have : (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2) : K[X]).natDegree = 2 := by compute_degree!
        omega
      · have : (X ^ 2 + C (2 * b) * X + C (2 * b ^ 2) : K[X]).natDegree = 2 := by compute_degree!
        omega

/-- Step 4. The constant `1`. -/
theorem one_iff : ((∃ s : K, 1 = -s ^ 2) ∨ ∃ b : K, 1 = 4 * b ^ 4) ↔
    (∃ s : K, s ^ 2 = -1) ∨ (∃ s : K, s ^ 2 = 2) ∨ ∃ s : K, s ^ 2 = -2 := by
  constructor
  · rintro (⟨s, hs⟩ | ⟨b, hb⟩)
    · exact .inl ⟨s, by linear_combination hs⟩
    · have h : (2 * b ^ 2 - 1) * (2 * b ^ 2 + 1) = 0 := by linear_combination -hb
      rcases mul_eq_zero.1 h with h | h
      · exact .inr (.inl ⟨2 * b, by linear_combination 2 * h⟩)
      · exact .inr (.inr ⟨2 * b, by linear_combination 2 * h⟩)
  · intro h
    have key {s : K} (h4 : s ^ 4 = 4) : (∃ s : K, 1 = -s ^ 2) ∨ ∃ b : K, 1 = 4 * b ^ 4 := by
      by_cases two : (2 : K) = 0
      · exact .inl ⟨1, by linear_combination two⟩
      · have four : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero two two
        refine .inr ⟨s / 2, ?_⟩
        have : 4 * (s / 2) ^ 4 = s ^ 4 / 4 := by field_simp; ring
        rw [this, h4, div_self four]
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · exact .inl ⟨s, by linear_combination hs⟩
    · exact key (s := s) (by linear_combination (s ^ 2 + 2) * hs)
    · exact key (s := s) (by linear_combination (s ^ 2 - 2) * hs)

end Field

theorem one_factors (K : Type*) [Field K] : Factors (X ^ 4 + 1 : K[X]) ↔
    (∃ s : K, s ^ 2 = -1) ∨ (∃ s : K, s ^ 2 = 2) ∨ ∃ s : K, s ^ 2 = -2 := by
  rw [← one_iff, ← factors_iff, C_1]

theorem rat_two (s : ℚ) : s ^ 2 ≠ 2 := by
  intro h
  have : IsSquare ((2 : ℕ) : ℚ) := ⟨s, by push_cast; linear_combination -h⟩
  rw [Rat.isSquare_natCast_iff] at this
  exact Nat.prime_two.prime.not_isSquare this

/-- ring.factoring.quartic.proof. The two identities, the equivalence for `X ^ 4 + c` over every
field, the case `c = 1`, and the two polynomials over the rational numbers. -/
theorem quartic.{u} :
    (∀ (K : Type u) [Field K],
      (∀ c : K, Factors (X ^ 4 + C c : K[X]) ↔ (∃ s : K, c = -s ^ 2) ∨ ∃ b : K, c = 4 * b ^ 4) ∧
      (∀ s : K, (X ^ 4 + C (-s ^ 2) : K[X]) = (X ^ 2 - C s) * (X ^ 2 + C s)) ∧
      (∀ b : K, (X ^ 4 + C (4 * b ^ 4) : K[X]) =
        (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2)) * (X ^ 2 + C (2 * b) * X + C (2 * b ^ 2))) ∧
      (Factors (X ^ 4 + 1 : K[X]) ↔
        (∃ s : K, s ^ 2 = -1) ∨ (∃ s : K, s ^ 2 = 2) ∨ ∃ s : K, s ^ 2 = -2)) ∧
    ¬ Factors (X ^ 4 + 1 : ℚ[X]) ∧
    (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by
  refine ⟨fun K _ ↦ ⟨factors_iff, identity_a, identity_b, one_factors K⟩, ?_, by ring⟩
  rw [one_factors ℚ]
  rintro (⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩)
  · nlinarith [sq_nonneg s]
  · exact rat_two s hs
  · nlinarith [sq_nonneg s]

end Arche.Lessons.Next.N1Factoring.Quartic
