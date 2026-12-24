import Mathlib
import Arche.Lessons.AnalyticPrimes.LOneAll

namespace Arche.Lessons.AnalyticPrimes.Dirichlet
open Complex Filter EulerProduct
open scoped LSeries.notation Topology
noncomputable section

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def z (s : ℝ) (p : Nat.Primes) : ℂ := χ p * (p : ℂ)^(-(s : ℂ))
def P (s : ℝ) := ∑' p, z χ s p
def ell (s : ℝ) := ∑' p, -log (1 - z χ s p)

private lemma major (s : ℝ) (p : Nat.Primes) : ‖z χ s p‖ ≤ (p : ℝ)^(-s) := by
  rw [z, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re, ofReal_re]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

lemma summable {s : ℝ} (hs : 1 < s) : Summable (z χ s) :=
  ((Nat.Primes.summable_rpow.mpr (neg_lt_neg hs)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (major χ s)).of_norm

/-- nt.analytic.dirichlet.proof, step 1. Exponentiating the logarithmic prime sum. -/
theorem exponential {s : ℝ} (hs : 1 < s) : exp (ell χ s) = LSeries ↗χ s := by
  have H : 1 < (s : ℂ).re := hs
  rw [← tsum_dirichletSummand χ H]
  exact exp_tsum_primes_log_eq_tsum (f := dirichletSummandHom χ (ne_zero_of_one_lt_re H))
    (summable_dirichletSummand χ H)

private def diff (n : ℕ) : ℝ := 1 / (n+1 : ℝ) - 1 / ((n : ℝ)+1+1)

private lemma telescopes : HasSum diff 1 := by
  have pos (n : ℕ) : 0 ≤ diff n := by
    unfold diff
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg pos]
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have E (N : ℕ) : ∑ n ∈ Finset.range N, diff n = 1 - 1 / ((N : ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, diff, Nat.cast_succ]; ring
  simp_rw [E]
  simpa using t.const_sub 1

private lemma remainder {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    ‖-log (1 - z χ s p) - z χ s p‖ ≤ diff (p.val - 2) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h : ‖z χ s p‖ ≤ (p : ℝ)⁻¹ := by
    refine (major χ s p).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs.le)
  have half := h.trans (inv_anti₀ (by norm_num) hp)
  have ht := norm_log_one_add_sub_self_le (z := -z χ s p)
    (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, ← norm_neg (log _ - _), neg_sub] at ht
  rw [sub_eq_neg_add] at ht
  have B : ‖-log (1 - z χ s p) - z χ s p‖ ≤ ‖z χ s p‖ ^ 2 := by
    have hh : (1 - ‖z χ s p‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    convert ht.trans (show ‖z χ s p‖ ^ 2 * (1 - ‖z χ s p‖)⁻¹ / 2 ≤ ‖z χ s p‖ ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z χ s p‖)]) using 2
  refine B.trans ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_)
  rw [diff, Nat.cast_sub p.prop.two_le, Nat.cast_ofNat, show (p : ℝ)-2+1 = p-1 by ring,
    sub_add_cancel]
  have h1 : 0 < (p : ℝ)-1 := by linarith
  field_simp
  linarith

/-- nt.analytic.dirichlet.proof, step 1. Uniform bound for all higher prime powers. -/
theorem errorBound {s : ℝ} (hs : 1 < s) : ‖ell χ s - P χ s‖ ≤ 1 := by
  have H := summable χ hs
  have logs := H.clog_one_sub.neg
  rw [ell, P, ← logs.tsum_sub H]
  refine le_trans ?_ telescopes.tsum_eq.le
  refine (norm_tsum_le_tsum_norm (logs.sub H).norm).trans
    (Summable.tsum_le_tsum_of_inj (fun p : Nat.Primes => p.val-2) ?_ ?_
      (remainder χ hs) (logs.sub H).norm telescopes.summable)
  · intro p r h
    exact Subtype.ext (by have := p.prop.two_le; have := r.prop.two_le; dsimp at h; omega)
  · intro n _
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- nt.analytic.dirichlet.proof, step 2. Orthogonality picks out exactly the desired primes. -/
theorem filterPrimes [NeZero q] {a : ZMod q} (ha : IsUnit a) {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, if a = (p : ZMod q) then (p : ℂ)^(-(s : ℂ)) else 0) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, ψ a⁻¹ * P ψ s := by
  have H (ψ : DirichletCharacter ℂ q) (_ : ψ ∈ Finset.univ) :=
    (summable ψ hs).mul_left (ψ a⁻¹)
  simp_rw [P, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum H, ← tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [z, ← mul_assoc, ← Finset.sum_mul,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  have ht : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  split <;> simp [ht]

private lemma small {s : ℝ} (hs : 1 < s) (p : Nat.Primes) : ‖z χ s p‖ ≤ 1/2 := by
  refine (major χ s p).trans ((Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.prop.one_le) (neg_le_neg hs.le)).trans ?_)
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast p.prop.two_le)

/-- nt.analytic.dirichlet.proof, step 1. The logarithmic prime sum is continuous. -/
theorem continuousEll : ContinuousOn (ell χ) (Set.Ioi 1) := by
  intro s hs
  obtain ⟨b, hb, hbs⟩ := exists_between (show (1 : ℝ) < s from hs)
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt (s := Set.Ioi b) ?_
    (Ioi_mem_nhds hbs))
  refine continuousOn_tsum (u := fun p : Nat.Primes => 3/2 * (p : ℝ)^(-b)) (fun p => ?_)
    ((Nat.Primes.summable_rpow.mpr (neg_lt_neg hb)).mul_left _) (fun p t ht => ?_)
  · have c : Continuous fun t : ℝ => z χ t p := by
      have : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
      unfold z
      fun_prop (disch := simp [this])
    have d : Continuous fun t : ℝ => 1 - z χ t p := continuous_const.sub c
    refine (ContinuousOn.clog d.continuousOn fun t ht => ?_).neg
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one (by
      rw [norm_neg]; linarith [small χ (hb.trans ht) p])
  · have ht' : b < t := ht
    rw [norm_neg, sub_eq_add_neg]
    refine (norm_log_one_add_half_le_self (by rw [norm_neg]; exact small χ (hb.trans ht') p)).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left ((major χ t p).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast p.prop.one_le) (neg_le_neg ht'.le))) (by norm_num)

/-- A continuous function without zeros on [1,2] has a continuous logarithm there. -/
private lemma continuousLog (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 1 2))
    (h0 : ∀ s ∈ Set.Icc (1 : ℝ) 2, f s ≠ 0) :
    ∃ h : ℝ → ℂ, ContinuousOn h (Set.Icc 1 2) ∧ ∀ s ∈ Set.Icc (1 : ℝ) 2, exp (h s) = f s := by
  have mem (t : unitInterval) : 1 + (t : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨f (1 + t), h0 _ (mem t)⟩, Continuous.subtype_mk
      (hf.comp_continuous (by fun_prop) mem) _⟩
  have start : γ 0 = ⟨exp (log (f 1)), exp_ne_zero _⟩ := by
    apply Subtype.ext
    change f (1 + ((0 : unitInterval) : ℝ)) = _
    rw [Set.Icc.coe_zero, add_zero]
    exact (exp_log (h0 1 (by norm_num))).symm
  obtain ⟨Γ, hΓ, -⟩ := isCoveringMap_exp.exists_path_lifts γ (log (f 1)) start
  have lift (t : unitInterval) : exp (Γ t) = f (1 + t) := congrArg Subtype.val (congrFun hΓ t)
  refine ⟨fun s => Γ (Set.projIcc 0 1 zero_le_one (s-1)), (Γ.continuous.comp
    (continuous_projIcc.comp (continuous_id.sub continuous_const))).continuousOn, fun s hs => ?_⟩
  rw [lift, Set.projIcc_of_mem _ (show s - 1 ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith [hs.1], by linarith [hs.2]⟩), add_sub_cancel]

/-- nt.analytic.dirichlet.proof, step 1. For a nonprincipal character the logarithmic
prime sum differs from a continuous logarithm on [1,2] by a constant. -/
theorem nonprincipalBound [NeZero q] (h : χ ≠ 1) :
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ‖ell χ s‖ ≤ C := by
  have cont : ContinuousOn (fun s : ℝ => Shared.value χ s) (Set.Icc 1 2) := by
    refine (Shared.value_differentiableOn χ h).continuousOn.comp
      continuous_ofReal.continuousOn fun s hs => ?_
    change 0 < (s : ℂ).re
    rw [ofReal_re]; linarith [hs.1]
  have eq {s : ℝ} (hs : 1 < s) : exp (ell χ s) = Shared.value χ s := by
    rw [exponential χ hs, Shared.value_eq χ h (by exact_mod_cast hs)]
  obtain ⟨g, gc, ge⟩ := continuousLog _ cont fun s hs => by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, ofReal_one]; exact LOneAll.nonzero h
    · rw [← eq e]; exact exp_ne_zero _
  have disc : DiscreteTopology (Set.range fun n : ℤ => (n : ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  have const := isPreconnected_Ioc.constant_of_mapsTo (S := Set.Ioc (1 : ℝ) 2)
    (f := fun s => ((ell χ s - g s) / (2 * Real.pi * I)).re)
    (T := Set.range fun n : ℤ => (n : ℝ)) ⟨disc⟩
    (continuous_re.comp_continuousOn ((((continuousEll χ).mono Set.Ioc_subset_Ioi_self).sub
      (gc.mono Set.Ioc_subset_Icc_self)).div_const _))
  have int (s : ℝ) (hs : s ∈ Set.Ioc (1 : ℝ) 2) :
      ∃ n : ℤ, ell χ s = g s + n * (2 * Real.pi * I) :=
    exp_eq_exp_iff_exists_int.mp ((eq hs.1).trans (ge s (Set.Ioc_subset_Icc_self hs)).symm)
  have quot (s : ℝ) (n : ℤ) (e : ell χ s = g s + n * (2 * Real.pi * I)) :
      ((ell χ s - g s) / (2 * Real.pi * I)).re = n := by
    rw [e, add_sub_cancel_left, mul_div_cancel_right₀ _ two_pi_I_ne_zero]
    simp
  obtain ⟨N, hN⟩ := int 2 (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn gc
  refine ⟨B + ‖(N : ℂ) * (2 * Real.pi * I)‖, fun s hs => ?_⟩
  obtain ⟨n, hn⟩ := int s hs
  have c := const (fun t ht => by
    obtain ⟨k, hk⟩ := int t ht
    exact ⟨k, (quot t k hk).symm⟩) hs (show (2 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 by norm_num)
  simp only [quot s n hn, quot 2 N hN] at c
  rw [hn, show n = N by exact_mod_cast c]
  exact (norm_add_le _ _).trans (add_le_add (hB s (Set.Ioc_subset_Icc_self hs)) le_rfl)

/-- nt.analytic.dirichlet.proof, step 1. For the principal character the sum is real, so
it is the logarithm of the series, and the pole gives the main term. -/
theorem principalBound (q : ℕ) [NeZero q] :
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      ‖ell (1 : DirichletCharacter ℂ q) s - (Real.log (1 / (s-1)) : ℂ)‖ ≤ C := by
  have ne (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) 2) : Shared.G q s ≠ 0 := by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, ofReal_one]; exact Shared.G_one
    · rw [Shared.G_eq (by exact_mod_cast e), ← exponential _ e]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast e.ne')) (exp_ne_zero _)
  have cont : ContinuousOn (fun s : ℝ => Real.log ‖Shared.G q s‖) (Set.Icc 1 2) := by
    refine ContinuousOn.log (continuous_norm.comp_continuousOn
      (Shared.G_differentiableOn.continuousOn.comp continuous_ofReal.continuousOn fun s hs => ?_))
      fun s hs => norm_ne_zero_iff.mpr (ne s hs)
    change 0 < (s : ℂ).re
    rw [ofReal_re]; linarith [hs.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨C, fun s hs => ?_⟩
  have hs1 : 1 < s := hs.1
  have real : (ell (1 : DirichletCharacter ℂ q) s).im = 0 := by
    rw [ell, Complex.im_tsum (summable _ hs1).clog_one_sub.neg]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    have r : ∃ r : ℝ, z (1 : DirichletCharacter ℂ q) s p = r := by
      by_cases u : IsUnit ((p : ℕ) : ZMod q)
      · exact ⟨(p : ℝ)^(-s), by
          rw [z, MulChar.one_apply u, one_mul, ofReal_cpow (by positivity)]; simp⟩
      · exact ⟨0, by rw [z, MulChar.map_nonunit _ u, zero_mul, ofReal_zero]⟩
    obtain ⟨r, hr⟩ := r
    have hb := small (1 : DirichletCharacter ℂ q) hs1 p
    rw [hr, norm_real, Real.norm_eq_abs] at hb
    rw [hr, neg_im, ← ofReal_one, ← ofReal_sub, log_im, arg_ofReal_of_nonneg
      (by linarith [le_abs_self r]), neg_zero]
  have e : ell (1 : DirichletCharacter ℂ q) s =
      ((ell (1 : DirichletCharacter ℂ q) s).re : ℂ) := Complex.ext rfl real
  have pos : 0 < s - 1 := by linarith
  have n : ‖Shared.G q s‖ = (s-1) * Real.exp (ell (1 : DirichletCharacter ℂ q) s).re := by
    rw [Shared.G_eq (by exact_mod_cast hs1), ← exponential _ hs1, norm_mul, norm_exp,
      ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg pos.le]
  have main : (ell (1 : DirichletCharacter ℂ q) s).re - Real.log (1 / (s-1)) =
      Real.log ‖Shared.G q s‖ := by
    rw [n, Real.log_mul pos.ne' (Real.exp_ne_zero _), Real.log_exp, one_div, Real.log_inv]
    ring
  rw [e, ← ofReal_sub, main, norm_real]
  exact hC s (Set.Ioc_subset_Icc_self hs)

/-- nt.analytic.dirichlet.proof, step 2, and the statement nt.analytic.dirichlet. The sum of
p^(-s) over the primes in a possible residue converges for s > 1. It is the logarithm of 1/(s-1) divided by the
number of residues, up to an error bounded for 1 < s ≤ 2. So these primes are infinitely many. -/
theorem dirichlet (q : ℕ) [NeZero q] (a : ℤ) (ha : IsCoprime a q) :
    (∀ s : ℝ, 1 < s →
      Summable (fun p : Nat.Primes => if (p : ℤ) ≡ a [ZMOD q] then (p : ℝ)^(-s) else 0)) ∧
    (∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      |(∑' p : Nat.Primes, if (p : ℤ) ≡ a [ZMOD q] then (p : ℝ)^(-s) else 0) -
        1 / (q.totient : ℝ) * Real.log (1 / (s-1))| ≤ C) ∧
    {p : ℕ | p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]}.Infinite := by
  classical
  have conv (s : ℝ) (h1 : 1 < s) :
      Summable (fun p : Nat.Primes => if (p : ℤ) ≡ a [ZMOD q] then (p : ℝ)^(-s) else 0) := by
    refine (Nat.Primes.summable_rpow.mpr (neg_lt_neg h1)).of_nonneg_of_le
      (fun p => ?_) (fun p => ?_)
    · split <;> positivity
    · split
      · exact le_rfl
      · positivity
  have asym : ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      |(∑' p : Nat.Primes, if (p : ℤ) ≡ a [ZMOD q] then (p : ℝ)^(-s) else 0) -
        1 / (q.totient : ℝ) * Real.log (1 / (s-1))| ≤ C := by
    have u : IsUnit (a : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime a q).mpr ha.symm
    have each (ψ : DirichletCharacter ℂ q) : ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
        ‖P ψ s - if ψ = 1 then (Real.log (1 / (s-1)) : ℂ) else 0‖ ≤ 1 + C := by
      by_cases h : ψ = 1
      · subst h
        obtain ⟨C, hC⟩ := principalBound q
        refine ⟨C, fun s hs => ?_⟩
        rw [ite_eq_left rfl]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (ell 1 s) _).trans (add_le_add ?_ (hC s hs))
        rw [norm_sub_rev]
        exact errorBound _ hs.1
      · obtain ⟨C, hC⟩ := nonprincipalBound ψ h
        refine ⟨C, fun s hs => ?_⟩
        rw [ite_eq_right h]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (ell ψ s) _).trans (add_le_add ?_ ?_)
        · rw [norm_sub_rev]
          exact errorBound _ hs.1
        · rw [sub_zero]; exact hC s hs
    choose C hC using each
    refine ⟨∑ ψ, (1 + C ψ), fun s h1 h2 => ?_⟩
    have cast : (((∑' p : Nat.Primes, if (p : ℤ) ≡ a [ZMOD q] then (p : ℝ)^(-s) else 0) : ℝ) : ℂ) =
        ∑' p : Nat.Primes, if (a : ZMod q) = (p : ZMod q) then (p : ℂ)^(-(s : ℂ)) else 0 := by
      rw [ofReal_tsum]
      refine tsum_congr fun p => ?_
      have : (a : ZMod q) = (p : ZMod q) ↔ (p : ℤ) ≡ a [ZMOD q] := by
        rw [← Int.cast_natCast (R := ZMod q), ZMod.intCast_eq_intCast_iff]
        exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩
      simp only [this]
      split
      · rw [ofReal_cpow (by positivity)]; simp
      · simp
    have one : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
      apply MulChar.one_apply
      exact IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ u)
    have t1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    rw [← Real.norm_eq_abs, ← norm_real, ofReal_sub, cast, filterPrimes u h1]
    have split : ((1 / (q.totient : ℝ) * Real.log (1 / (s-1)) : ℝ) : ℂ) =
        (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
          ψ (a : ZMod q)⁻¹ * if ψ = 1 then (Real.log (1 / (s-1)) : ℂ) else 0 := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one, one_mul]
      push_cast
      ring
    rw [split, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ t1)).trans ?_
    refine norm_sum_le_of_le _ fun ψ _ => ?_
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (hC ψ s ⟨h1, h2⟩)
  refine ⟨conv, asym, fun fin => ?_⟩
  obtain ⟨C, hC⟩ := asym
  have fin' : {p : Nat.Primes | (p : ℤ) ≡ a [ZMOD q]}.Finite :=
    Set.Finite.of_finite_image (f := fun p : Nat.Primes => (p : ℕ))
      (fin.subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.prop, hp⟩)) Subtype.val_injective.injOn
  have bound (s : ℝ) (hs : 1 < s) :
      (∑' p : Nat.Primes, if (p : ℤ) ≡ a [ZMOD q] then (p : ℝ)^(-s) else 0) ≤
        fin'.toFinset.card := by
    rw [tsum_eq_sum (s := fin'.toFinset) fun p hp => ite_eq_right (by simpa using hp)]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp)
    split
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.prop.one_le) (by linarith)
    · exact zero_le_one
  have t0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num) le_rfl)
  set B : ℝ := q.totient * (C + fin'.toFinset.card + 1) with hB
  have B0 : 0 ≤ B := by positivity
  have h1 : 1 < 1 + Real.exp (-B) := by linarith [Real.exp_pos (-B)]
  have h := (abs_le.mp (hC (1 + Real.exp (-B)) h1
    (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr B0)]))).1
  rw [add_sub_cancel_left, one_div (Real.exp _), ← Real.exp_neg, neg_neg, Real.log_exp, hB,
    one_div, inv_mul_cancel_left₀ t0.ne'] at h
  linarith [bound _ h1]

end
end Arche.Lessons.AnalyticPrimes.Dirichlet
