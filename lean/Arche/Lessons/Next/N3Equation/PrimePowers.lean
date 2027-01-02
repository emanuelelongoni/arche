import Arche.Lessons.Next.N3Equation.Values
import Arche.Lessons.Catalogue.Actions.FermatByRotatingWords
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The sum of the `p`-th powers of the roots of a polynomial with integer coefficients. -/

namespace Arche.Lessons.Next.N3Equation.PrimePowers

open Finset
open MvPolynomial (aeval IsSymmetric)

/-- If no `kᵢ` is `p`, then `p` divides `p! / (k₁! ⋯ kₙ!)`: it divides the numerator and not the
denominator. -/
lemma dvd_multinomial {n p : ℕ} (hp : p.Prime) {k : Fin n → ℕ} (sum : ∑ i, k i = p)
    (hk : ∀ i, k i ≠ p) : p ∣ Nat.multinomial univ k := by
  have small (i) : k i < p :=
    lt_of_le_of_ne (sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (hk i)
  have spec := Nat.multinomial_spec univ k
  rw [sum] at spec
  have num : p ∣ (∏ i, (k i).factorial) * Nat.multinomial univ k := by
    rw [spec]; exact Nat.dvd_factorial hp.pos le_rfl
  refine (hp.dvd_mul.mp num).resolve_left fun h => ?_
  obtain ⟨i, -, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  exact absurd ((Nat.Prime.dvd_factorial hp).mp hi) (not_le.mpr (small i))

/-- Step 1. The mixed terms are `p` times a symmetric polynomial with integer coefficients. -/
lemma mixed_terms (n : ℕ) {p : ℕ} (hp : p.Prime) : ∃ g : MvPolynomial (Fin n) ℤ, g.IsSymmetric ∧
    (∑ i, MvPolynomial.X i) ^ p = ∑ i, MvPolynomial.X i ^ p + (p : MvPolynomial (Fin n) ℤ) * g := by
  classical
  let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
  let T : Finset (Fin n → ℕ) := piAntidiag univ p
  have mem (k : Fin n → ℕ) : k ∈ T ↔ ∑ i, k i = p := by simp [T]
  let g : MvPolynomial (Fin n) ℤ :=
    ∑ k ∈ T with ¬ ∃ i, k i = p, ((Nat.multinomial univ k / p : ℕ) : MvPolynomial _ ℤ) *
      ∏ i, x i ^ k i
  -- the exponents in which some `kᵢ` is `p`
  have pure : (T.filter fun k => ∃ i, k i = p) = univ.image fun i : Fin n => Pi.single i p := by
    ext k
    simp only [mem_filter, mem, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨sum, i, hi⟩
      refine ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [hi]
      · rw [Pi.single_eq_of_ne hj]
        rw [← add_sum_erase _ _ (mem_univ i), hi] at sum
        have z : ∑ l ∈ univ.erase i, k l = 0 := by omega
        exact ((sum_eq_zero_iff.mp z) j (mem_erase.mpr ⟨hj, mem_univ j⟩)).symm
    · rintro ⟨i, rfl⟩
      exact ⟨by simp, i, by simp⟩
  have inj : Function.Injective fun i : Fin n => (Pi.single i p : Fin n → ℕ) := by
    intro i j h
    by_contra ne
    have := congrFun h i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
    exact hp.ne_zero this
  have expand : (∑ i, x i) ^ p = ∑ i, x i ^ p + (p : MvPolynomial (Fin n) ℤ) * g := by
    rw [sum_pow_eq_sum_piAntidiag, ← sum_filter_add_sum_filter_not T fun k => ∃ i, k i = p, pure,
      sum_image inj.injOn, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have one : Nat.multinomial univ (Pi.single i p : Fin n → ℕ) = 1 := by
        have spec := Nat.multinomial_spec univ (Pi.single i p : Fin n → ℕ)
        rw [prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at spec
        simp only [Pi.single_eq_same, sum_pi_single', mem_univ, ite_true] at spec
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p) (by simpa using spec)
      rw [one, Nat.cast_one, one_mul,
        prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same]
    · refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk, no⟩ := mem_filter.mp hk
      have d := dvd_multinomial hp ((mem k).mp hk) fun i hi => no ⟨i, hi⟩
      rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' d]
  refine ⟨g, fun σ => ?_, expand⟩
  -- the other terms are symmetric, so `g` is
  have h := congrArg (MvPolynomial.rename σ) expand
  have s (m : ℕ) : ∑ i, x (σ i) ^ m = ∑ i, x i ^ m := Equiv.sum_comp σ fun i => x i ^ m
  have s1 : ∑ i, x (σ i) = ∑ i, x i := Equiv.sum_comp σ x
  simp only [map_pow, map_sum, map_add, map_mul, map_natCast, x, MvPolynomial.rename_X] at h
  change (∑ i, x (σ i)) ^ p = ∑ i, x (σ i) ^ p + _ at h
  rw [s, s1, expand] at h
  have p0 : (p : MvPolynomial (Fin n) ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact (mul_left_cancel₀ p0 (add_left_cancel h)).symm

/-- A symmetric polynomial with integer coefficients has an integer value at the roots: this is
fld.equation.values for the subring `ℤ` of `ℂ`. -/
lemma integer_value {n : ℕ} (f : Polynomial ℤ) (hf : f.Monic) (α : Fin n → ℂ)
    (hα : f.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (α i)))
    (P : MvPolynomial (Fin n) ℤ) (hP : P.IsSymmetric) : ∃ a : ℤ, aeval α P = (a : ℂ) := by
  let R : Subring ℂ := (Int.castRingHom ℂ).range
  let ι : ℤ →+* R := (Int.castRingHom ℂ).rangeRestrict
  have comp : R.subtype.comp ι = Int.castRingHom ℂ := RingHom.ext_int _ _
  have h := (Values.main R (f.map ι) (hf.map ι) α (by rw [Polynomial.map_map, comp, hα])).1
    (MvPolynomial.map ι P) (hP.map ι)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rw [← eq_intCast (Int.castRingHom ℂ) a, ha, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map]
  exact congrArg (fun φ => MvPolynomial.eval₂ φ α P) (RingHom.ext_int _ _)

/-- Certifies `fld.equation.prime-powers.proof`. The numbers `α₁, …, αₙ` are the complex roots of
`f`, each written as often as it occurs. -/
theorem main (f : Polynomial ℤ) (hf : f.Monic) {n : ℕ} (α : Fin n → ℂ)
    (hα : (f.map (Int.castRingHom ℂ)).roots = univ.val.map α) (p : ℕ) (hp : p.Prime) :
    ∃ a b : ℤ, ∑ i, α i ^ p = a ∧ ∑ i, α i = b ∧ a ≡ b [ZMOD p] := by
  have prod : f.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (α i)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hf.map _), hα, Multiset.map_map]
    rfl
  obtain ⟨g, hg, step1⟩ := mixed_terms n hp
  have sym (m : ℕ) : (∑ i, MvPolynomial.X i ^ m : MvPolynomial (Fin n) ℤ).IsSymmetric := by
    intro σ
    simp only [map_sum, map_pow, MvPolynomial.rename_X]
    exact Equiv.sum_comp σ fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ m
  obtain ⟨c, hc⟩ := integer_value f hf α prod g hg
  obtain ⟨a, ha⟩ := integer_value f hf α prod _ (sym p)
  obtain ⟨b, hb⟩ := integer_value f hf α prod _ (sym 1)
  simp only [map_sum, map_pow, MvPolynomial.aeval_X, pow_one] at ha hb
  have h := congrArg (aeval α) step1
  simp only [map_pow, map_sum, map_add, map_mul, map_natCast, MvPolynomial.aeval_X, ha, hb, hc] at h
  have h' : b ^ p = a + p * c := by exact_mod_cast h
  refine ⟨a, b, ha, hb, ?_⟩
  have e : b ^ p ≡ a [ZMOD p] := by
    rw [h']; exact Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩
  exact e.symm.trans (Catalogue.Actions.FermatByRotatingWords.fermat p hp b)

end Arche.Lessons.Next.N3Equation.PrimePowers
