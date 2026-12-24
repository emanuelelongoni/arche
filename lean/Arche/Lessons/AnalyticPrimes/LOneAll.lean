import Mathlib

namespace Arche.Lessons.AnalyticPrimes.LOneAll
open Complex LSeries
open scoped ComplexOrder

/-- nt.analytic.l-one.proof-by-all-characters, harmonic comparison in step 2.
Even just the bases congruent to one suffice. -/
theorem harmonic (q : ℕ) (hq : 0 < q) :
    ¬ Summable (fun n : ℕ => if n.Coprime q then (1 : ℝ) / n else 0) := by
  intro h
  have inj : Function.Injective (fun i => q*i+1) := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.succ.inj e)
  have H := (h.comp_injective inj).mul_left (q : ℝ)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine H.of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  have c : (q*n+1).Coprime q := by rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right]; simp
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  rw [ite_eq_left c]
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- nt.analytic.l-one.proof-by-all-characters. The lower bound on the m-th
powers already diverges at the proposed evaluation point. -/
theorem powers (q m : ℕ) (hq : 0 < q) (hm : 0 < m) :
    ¬ Summable (fun k : ℕ => if k.Coprime q then
      (1 : ℝ) / ((k^m : ℕ) : ℝ) ^ ((1 : ℝ) / m) else 0) := by
  convert harmonic q hq using 2
  funext k
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel
    (by positivity : (m : ℝ) ≠ 0), Real.rpow_one]

/-- nt.analytic.l-one.proof-by-all-characters, step 1. Expand the local
factor of order f and multiplicity m/f in powers of the prime variable. -/
theorem localExpansion (m f : ℕ) (hm : 0 < m) (hf : 0 < f) (hd : f ∣ m)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (((n + (m/f-1)).choose (m/f-1) : ℕ) : ℂ) * z^(f*n))
        ((1-z^f)⁻¹ ^ (m/f)) ∧
    ∀ j : ℕ, ∃ n : ℕ, f*n = j*m ∧ 1 ≤ (n + (m/f-1)).choose (m/f-1) := by
  have H := Nat.div_pos (Nat.le_of_dvd hm hd) hf
  have hz' : ‖z^f‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hf.ne'
  constructor
  · have h := hasSum_choose_mul_geometric_of_norm_lt_one (m/f-1) hz'
    simpa only [Nat.sub_add_cancel H, ← pow_mul, one_div, inv_pow] using h
  intro j
  refine ⟨j*(m/f), ?_, Nat.choose_pos (by omega)⟩
  rw [mul_left_comm, Nat.mul_div_cancel' hd]

def coefficient (m : ℕ) (good : ℕ → Prop) [DecidablePred good] (ord : ℕ → ℕ)
    (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors,
    if good p ∧ ord p ∣ n.factorization p then
      (n.factorization p / ord p + (m / ord p - 1)).choose (m / ord p - 1)
    else 0

/-- nt.analytic.l-one.proof-by-all-characters, step 1. The product of local
binomial coefficients is positive on powers of bases coprime to the modulus. -/
theorem lower (q : ℕ) [NeZero q] (k : ℕ) (hk : k.Coprime q) :
    1 ≤ coefficient (Fintype.card (ZMod q)ˣ) (fun p => p.Coprime q)
      (fun p => orderOf (p : ZMod q)) (k ^ Fintype.card (ZMod q)ˣ) := by
  unfold coefficient
  apply Finset.one_le_prod₀
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have pk := pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  have cp := hk.coprime_dvd_left pk
  have u := (ZMod.isUnit_iff_coprime p q).mpr cp
  have dv : orderOf (p : ZMod q) ∣ Fintype.card (ZMod q)ˣ := by
    have H : orderOf u.unit ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rwa [← orderOf_units, u.unit_spec] at H
  have D : orderOf (p : ZMod q) ∣ (k ^ Fintype.card (ZMod q)ˣ).factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left dv _
  rw [ite_eq_left (And.intro cp D)]
  exact Nat.choose_pos (Nat.le_add_left _ _)

/-- nt.analytic.l-one.proof-by-all-characters, step 2. The proposed coefficients
cannot give an absolutely convergent Dirichlet series at the reciprocal group order. -/
theorem divergence (q : ℕ) [NeZero q] :
    let m := Fintype.card (ZMod q)ˣ
    let a := coefficient m (fun p => p.Coprime q) (fun p => orderOf (p : ZMod q))
    ¬ LSeriesSummable (fun n => (a n : ℂ)) ((1 / (m : ℝ) : ℝ) : ℂ) := by
  intro m a h
  have hm : 0 < m := Fintype.card_pos
  have hs : Summable (fun n => ‖term (fun i => (a i : ℂ)) ((1 / (m : ℝ) : ℝ) : ℂ) n‖) :=
    Summable.norm h
  apply powers q m (NeZero.pos q) hm
  refine (hs.comp_injective (Nat.pow_left_injective hm.ne')).of_nonneg_of_le ?_ ?_
  · intro k
    split <;> positivity
  intro k
  simp only [Function.comp_apply, norm_term_eq, ofReal_re, norm_natCast]
  by_cases hk : k = 0
  · subst k
    simp [zero_pow hm.ne', Real.zero_rpow (by positivity : (m : ℝ)⁻¹ ≠ 0)]
  rw [ite_eq_right (pow_ne_zero m hk)]
  split
  · rename_i hc
    exact div_le_div_of_nonneg_right (by exact_mod_cast lower q k hc)
      (Real.rpow_nonneg (by positivity) _)
  · positivity

end Arche.Lessons.AnalyticPrimes.LOneAll
