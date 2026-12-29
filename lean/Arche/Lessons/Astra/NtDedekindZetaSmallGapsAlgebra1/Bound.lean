import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.AtOne

/-! Step 6. The logarithm argument below adapts the path lifting and constant difference
in AnalyticPrimes.Dirichlet, step 1, to the class-group L-functions. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Bound

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Continuation Logarithms Complex
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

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

theorem log_bound (h₂ : finrank ℚ K = 2) (hD : discr K < 0)
    {χ : X K} (h : χ ≠ 1) : ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ‖ell χ s‖ ≤ C := by
  have hc : ContinuousOn (fun s : ℝ => H χ s) (Set.Icc 1 2) := by
    intro x hx
    have hh : 1 / 2 < (x : ℂ).re := by rw [ofReal_re]; linarith [hx.1]
    exact ((holo h₂ hD χ hh).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have eq {s : ℝ} (hs : 1 < s) : exp (ell χ s) = H χ s :=
    (exponential χ hs).trans (agrees h₂ hD h hs)
  obtain ⟨g, gc, ge⟩ := continuousLog _ hc fun s hs => by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, ofReal_one]
      exact AtOne.nonzero h₂ hD h
    · rw [← eq e]; exact exp_ne_zero _
  have disc : DiscreteTopology (Set.range fun n : ℤ => (n : ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  have const := isPreconnected_Ioc.constant_of_mapsTo (S := Set.Ioc (1 : ℝ) 2)
    (f := fun s => ((ell χ s - g s) / (2 * Real.pi * I)).re)
    (T := Set.range fun n : ℤ => (n : ℝ)) ⟨disc⟩
    (continuous_re.comp_continuousOn ((((ell_cont χ).mono Set.Ioc_subset_Ioi_self).sub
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



/- The telescoping majorant from AnalyticPrimes.Dirichlet. Each prime p has at most
two prime ideals above it and both norms are at least p. -/
private def gap (n : ℕ) : ℝ := 1 / (n+1 : ℝ) - 1 / ((n : ℝ)+1+1)

private lemma telescopes : HasSum gap 1 := by
  have pos (n : ℕ) : 0 ≤ gap n := by
    unfold gap
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg pos]
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have E (N : ℕ) : ∑ n ∈ Finset.range N, gap n = 1 - 1 / ((N : ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, gap, Nat.cast_succ]; ring
  simp_rw [E]
  simpa using t.const_sub 1

private lemma gap_bound {p : ℕ} (hp : p.Prime) :
    (p : ℝ)^(-2 : ℝ) ≤ gap (p - 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p : ℝ)-1 := by linarith
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, gap, Nat.cast_sub hp.two_le, Nat.cast_ofNat,
    show (p : ℝ)-2+1 = p-1 by ring, sub_add_cancel]
  field_simp
  linarith

theorem error_two (h₂ : finrank ℚ K = 2) (χ : X K) {s : ℝ} (hs : 1 < s) :
    ‖ell χ s - primeSeries χ s‖ ≤ 2 := by
  let g (P : Pr K) := ‖-log (1 - z χ s P) - z χ s P‖
  choose q hq _ using fun P : Pr K => Euler.existsUnique_prime P
  have hb (P : Pr K) : g P ≤ gap (q P - 2) := by
    obtain ⟨f,hf,he⟩ := Euler.norm_above (hq P).1 (hq P).2
    have H : q P ≤ Euler.N P := by rw [he]; exact Nat.le_self_pow (by omega) _
    exact (log_error χ hs P).trans ((Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (hq P).1.pos) (by exact_mod_cast H) (by norm_num)).trans
        (gap_bound (hq P).1))
  rw [ell, primeSeries, ← (sum_log χ hs).tsum_sub (sum_z χ hs)]
  have hs' : Summable g := ((sum_log χ hs).sub (sum_z χ hs)).norm
  refine (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_of_sum_le fun S => ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image q) fun P hP => Finset.mem_image_of_mem q hP]
  have h0 (n : ℕ) : 0 ≤ gap n :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  calc ∑ p ∈ S.image q, ∑ P ∈ S with q P = p, g P
      ≤ ∑ p ∈ S.image q, 2 * gap (p - 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨P₀, -, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hf, -, hc⟩ := Euler.above_card K (hq P₀).1
        rw [h₂] at hc
        have hcard : (S.filter fun P => q P = q P₀).card ≤ 2 := by
          refine le_trans ?_ hc
          rw [Set.ncard_eq_toFinset_card _ hf]
          refine Finset.card_le_card fun P hP => ?_
          rw [Set.Finite.mem_toFinset, ← (Finset.mem_filter.mp hP).2]
          exact (hq P).2
        refine (Finset.sum_le_card_nsmul _ _ (gap (q P₀ - 2)) fun P hP => ?_).trans ?_
        · rw [← (Finset.mem_filter.mp hP).2]
          exact hb P
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (h0 _)
    _ = 2 * ∑ n ∈ (S.image q).image (fun p => p-2), gap n := by
        rw [Finset.sum_image (s := S.image q), Finset.mul_sum]
        intro a ha b hb' he
        obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hb'
        have := (hq A).1.two_le
        have := (hq B).1.two_le
        dsimp at he
        omega
    _ ≤ 2 := by
        have h := telescopes.summable.sum_le_tsum ((S.image q).image fun p => p-2) (fun n _ => h0 n)
        rw [telescopes.tsum_eq] at h
        linarith

theorem bounded (h₂ : finrank ℚ K = 2) (hD : discr K < 0) {χ : X K} (h : χ ≠ 1) :
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ‖primeSeries χ s‖ ≤ C := by
  obtain ⟨B,hB⟩ := log_bound h₂ hD h
  refine ⟨B + 2, fun s hs => ?_⟩
  have h1 := error_two h₂ χ hs.1
  have h2 := hB s hs
  calc ‖primeSeries χ s‖ = ‖ell χ s - (ell χ s - primeSeries χ s)‖ := by rw [sub_sub_cancel]
       _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 h1)

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Bound
