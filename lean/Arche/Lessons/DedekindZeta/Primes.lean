import Arche.Lessons.DedekindZeta.Euler
import Arche.Lessons.DedekindZeta.ClassNumberFormula
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The sum of `N(P)⁻ˢ` over the prime ideals of a number field (`nt.dedekind-zeta.primes`), with
the density of `nt.dedekind-zeta.density`. -/

namespace Arche.Lessons.DedekindZeta.Primes

open Filter Topology Module NumberField Ideal IsDedekindDomain Set

variable {K : Type*} [Field K] [NumberField K]

open Euler (N)

/-- The sum of `N(P)⁻ˢ` over the prime ideals in `M`. -/
noncomputable def primeSum (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' P : M, (absNorm P.1.asIdeal : ℝ) ^ (-s)

/-- `nt.dedekind-zeta.density`: the set `M` has the Dirichlet density `δ`. -/
def HasDensity (M : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ ↦ primeSum M s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 δ)

/-- `∑_{P ∈ M} N(P)⁻ˢ = δ ln(1/(s-1)) + O(1)` for `1 < s ≤ 2`. -/
def IsLogSum (M : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  ∃ C, ∀ s : ℝ, 1 < s → s ≤ 2 → |primeSum M s - δ * Real.log (1 / (s - 1))| ≤ C

theorem log_atTop : Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  simp only [one_div]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Continuous fun s : ℝ ↦ s - 1 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (mem_Ioi.1 hs)

theorem near_one : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ s ≤ 2 :=
  (eventually_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))

theorem IsLogSum.hasDensity {M : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : IsLogSum M δ) :
    HasDensity M δ := by
  obtain ⟨C, hC⟩ := h
  have hC0 : Tendsto (fun s : ℝ ↦ C / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) :=
    log_atTop.const_div_atTop C
  rw [HasDensity, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hC0
  filter_upwards [near_one, log_atTop.eventually_gt_atTop 0] with s hs hl
  rw [Real.dist_eq, div_sub' hl.ne', abs_div, abs_of_pos hl, mul_comm _ δ]
  exact div_le_div_of_nonneg_right (hC s hs.1 hs.2) hl.le

theorem HasDensity.unique {M : Set (HeightOneSpectrum (𝓞 K))} {δ δ' : ℝ} (h : HasDensity M δ)
    (h' : HasDensity M δ') : δ = δ' := tendsto_nhds_unique h h'

theorem term_nonneg (s : ℝ) (P : HeightOneSpectrum (𝓞 K)) : 0 ≤ (N P : ℝ) ^ (-s) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem N_pos (P : HeightOneSpectrum (𝓞 K)) : (0 : ℝ) < N P := by
  have := Euler.two_le_N P
  exact_mod_cast (by omega : 0 < N P)

theorem one_le_N (P : HeightOneSpectrum (𝓞 K)) : (1 : ℝ) ≤ N P := by
  have := Euler.two_le_N P
  exact_mod_cast (by omega : 1 ≤ N P)

/-- The sum over all prime ideals is a part of the series for `ζ_K`. -/
theorem summable_primes {s : ℝ} (hs : 1 < s) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦ (N P : ℝ) ^ (-s) :=
  (Euler.summable_real K hs).comp_injective (i := Euler.toIdeal) fun _ _ h ↦
    HeightOneSpectrum.ext (congrArg Subtype.val h)

theorem primeSum_add_compl (M : Set (HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    primeSum M s + primeSum Mᶜ s = ∑' P : HeightOneSpectrum (𝓞 K), (N P : ℝ) ^ (-s) :=
  (summable_primes hs).tsum_subtype_add_tsum_subtype_compl M

theorem primeSum_univ (s : ℝ) : primeSum (univ : Set (HeightOneSpectrum (𝓞 K))) s =
    ∑' P : HeightOneSpectrum (𝓞 K), (N P : ℝ) ^ (-s) :=
  tsum_univ fun P : HeightOneSpectrum (𝓞 K) ↦ (N P : ℝ) ^ (-s)

/-- The sum over a finite set stays bounded. -/
theorem primeSum_finite {M : Set (HeightOneSpectrum (𝓞 K))} (hM : M.Finite) {s : ℝ}
    (hs : 0 ≤ s) : primeSum M s ≤ M.ncard := by
  have := hM.fintype
  rw [primeSum, tsum_fintype, ← Set.fintypeCard_eq_ncard]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun P _ ↦ ?_).trans_eq (by simp)
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_N P.1) (by linarith)

theorem primeSum_nonneg (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) : 0 ≤ primeSum M s :=
  tsum_nonneg fun P ↦ term_nonneg s P.1

/-- A finite set has the density `0`. -/
theorem density_finite {M : Set (HeightOneSpectrum (𝓞 K))} (hM : M.Finite) : HasDensity M 0 :=
  IsLogSum.hasDensity ⟨M.ncard, fun s hs _ ↦ by
    rw [zero_mul, sub_zero, abs_of_nonneg (primeSum_nonneg M s)]
    exact primeSum_finite hM (by linarith)⟩

/-! ### Step 1 -/

/-- At most `n` prime ideals belong to each prime number. So a sum over prime ideals with terms at
most `p⁻²` is at most `n ∑ p⁻²`. -/
theorem sum_le {g : HeightOneSpectrum (𝓞 K) → ℝ} (h0 : ∀ P, 0 ≤ g P)
    (hg : ∀ P, ∀ p : ℕ, p.Prime → P ∈ Euler.above K p → g P ≤ (p : ℝ) ^ (-2 : ℝ)) :
    Summable g ∧ ∑' P, g P ≤ finrank ℚ K * ∑' p : ℕ, (p : ℝ) ^ (-2 : ℝ) := by
  classical
  choose q hq _ using fun P : HeightOneSpectrum (𝓞 K) ↦ Euler.existsUnique_prime P
  have hs : Summable fun p : ℕ ↦ (p : ℝ) ^ (-2 : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
  have hp0 (p : ℕ) : 0 ≤ (p : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have key (S : Finset (HeightOneSpectrum (𝓞 K))) :
      ∑ P ∈ S, g P ≤ finrank ℚ K * ∑' p : ℕ, (p : ℝ) ^ (-2 : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := S.image q) fun P hP ↦
      Finset.mem_image_of_mem q hP]
    calc ∑ p ∈ S.image q, ∑ P ∈ S with q P = p, g P
        ≤ ∑ p ∈ S.image q, finrank ℚ K * (p : ℝ) ^ (-2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨P₀, -, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨h1, -, h2⟩ := Euler.above_card K (hq P₀).1
          have hcard : (S.filter fun P ↦ q P = q P₀).card ≤ finrank ℚ K := by
            refine le_trans ?_ h2
            rw [Set.ncard_eq_toFinset_card _ h1]
            refine Finset.card_le_card fun P hP ↦ ?_
            rw [Set.Finite.mem_toFinset, ← (Finset.mem_filter.1 hP).2]
            exact (hq P).2
          refine (Finset.sum_le_card_nsmul _ _ ((q P₀ : ℝ) ^ (-2 : ℝ)) fun P hP ↦ ?_).trans ?_
          · rw [← (Finset.mem_filter.1 hP).2]
            exact hg P _ (hq P).1 (hq P).2
          · rw [nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hp0 _)
      _ = finrank ℚ K * ∑ p ∈ S.image q, (p : ℝ) ^ (-2 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun p _ ↦ hp0 p) (Nat.cast_nonneg _)
  exact ⟨summable_of_sum_le h0 key, (summable_of_sum_le h0 key).tsum_le_of_sum_le key⟩

variable (K) in
/-- The bound `n ∑ p⁻²`. -/
noncomputable def B : ℝ := finrank ℚ K * ∑' p : ℕ, (p : ℝ) ^ (-2 : ℝ)

/-- `∑_P N(P)⁻² ≤ n ∑ p⁻²`. -/
theorem sum_squares : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ (N P : ℝ) ^ (-2 : ℝ)) ∧
    ∑' P : HeightOneSpectrum (𝓞 K), (N P : ℝ) ^ (-2 : ℝ) ≤ B K := by
  refine sum_le (term_nonneg 2) fun P p hp hP ↦ ?_
  obtain ⟨f, hf, e⟩ := Euler.norm_above hp hP
  have h1 : p ≤ N P := by rw [e]; exact Nat.le_self_pow (by omega) p
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos) (by exact_mod_cast h1)
    (by norm_num)

/-- The prime ideals whose norm is a prime number. -/
def primeNorm (K : Type*) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {P | (absNorm P.asIdeal).Prime}

/-- The sum of `N(P)⁻ˢ` over the `P` whose norm is not a prime number has the same bound for
`s ≥ 1`. -/
theorem sum_not_prime {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun P : ((primeNorm K)ᶜ : Set _) ↦ (absNorm P.1.asIdeal : ℝ) ^ (-s)) ∧
    primeSum (primeNorm K)ᶜ s ≤ B K := by
  have h := sum_le (K := K) (g := (primeNorm K)ᶜ.indicator fun P ↦ (N P : ℝ) ^ (-s))
    (fun P ↦ indicator_nonneg (fun P _ ↦ term_nonneg s P) P) fun P p hp hP ↦ by
      by_cases hm : P ∈ (primeNorm K)ᶜ
      · rw [indicator_of_mem hm]
        obtain ⟨f, hf, e⟩ := Euler.norm_above hp hP
        have hf2 : 2 ≤ f := by
          by_contra h
          have : f = 1 := by omega
          subst this
          exact hm (show (N P).Prime by rw [e, pow_one]; exact hp)
        have h1 : p ^ 2 ≤ N P := by rw [e]; exact Nat.pow_le_pow_right hp.pos hf2
        have h2 : ((p : ℝ) ^ (2 : ℝ)) ≤ N P := by
          rw [Real.rpow_ofNat]; exact_mod_cast h1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
        calc (N P : ℝ) ^ (-s) ≤ (N P : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_N P) (by linarith)
          _ ≤ ((p : ℝ) ^ (2 : ℝ)) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
          _ = (p : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_mul hp0.le]; norm_num
      · rw [indicator_of_notMem hm]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨summable_subtype_iff_indicator.2 h.1, ?_⟩
  have e : primeSum (primeNorm K)ᶜ s =
      ∑' P, (primeNorm K)ᶜ.indicator (fun P ↦ (N P : ℝ) ^ (-s)) P :=
    tsum_subtype (primeNorm K)ᶜ fun P ↦ (N P : ℝ) ^ (-s)
  rw [e]; exact h.2

/-! ### Step 2. The logarithm of the product -/

/-- `∑_{k ≥ 2} xᵏ/k ≤ ½ x²/(1-x) ≤ x²` for `0 ≤ x ≤ ½`. -/
theorem log_series {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; linarith)
  have h2 : HasSum (fun k : ℕ ↦ x ^ (k + 1 + 1) / ((k + 1 : ℕ) + 1 : ℝ))
      (-Real.log (1 - x) - x) := by
    have := (hasSum_nat_add_iff' 1).2 h
    simpa using this
  have hg : HasSum (fun k : ℕ ↦ x ^ 2 / 2 * x ^ k) (x ^ 2 / 2 * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 (by linarith)).mul_left _
  refine ⟨h2.nonneg fun k ↦ by positivity, ?_⟩
  refine (hasSum_le (fun k ↦ ?_) h2 hg).trans ?_
  · rw [show x ^ (k + 1 + 1) = x ^ 2 * x ^ k by ring, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · have : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [sq_nonneg x]

variable (K) in
/-- `ζ_K(s)` for real `s`. -/
noncomputable def Z (s : ℝ) : ℝ := (dedekindZeta K s).re

theorem Z_eq {s : ℝ} (hs : 1 < s) : dedekindZeta K s = Z K s := by
  rw [Z, Euler.zeta_real K hs, Complex.ofReal_re]

theorem Z_pos {s : ℝ} (hs : 1 < s) : 0 < Z K s := by
  rw [Z, Euler.zeta_real K hs, Complex.ofReal_re]
  refine (Euler.summable_real K hs).tsum_pos (Euler.realTerm_nonneg _) 1 ?_
  rw [map_one]; exact one_pos

theorem factor_pos {s : ℝ} (hs : 1 < s) (P : HeightOneSpectrum (𝓞 K)) :
    0 < 1 - (N P : ℝ) ^ (-s) :=
  sub_pos.2 (Euler.rpow_lt (Euler.two_le_N P) (by linarith))

/-- `ln ζ_K(s) = ∑_P -ln(1 - N(P)⁻ˢ)`. -/
theorem log_zeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦ -Real.log (1 - (N P : ℝ) ^ (-s)))
      (Real.log (Z K s)) := by
  have h : HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ ‖(1 - (N P : ℂ) ^ (-(s : ℂ)))⁻¹‖)
      ‖dedekindZeta K s‖ := by
    have h0 : Tendsto _ _ _ := Euler.hasProd K (s := s) (by simpa using hs)
    exact h0.norm.congr fun S ↦ norm_prod _ _
  have e (P : HeightOneSpectrum (𝓞 K)) :
      ‖(1 - (N P : ℂ) ^ (-(s : ℂ)))⁻¹‖ = (1 - (N P : ℝ) ^ (-s))⁻¹ := by
    have h1 : (N P : ℂ) ^ (-(s : ℂ)) = (((N P : ℝ) ^ (-s) : ℝ) : ℂ) :=
      Euler.term_ofReal s (Euler.toIdeal P)
    rw [h1, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (factor_pos hs P).le]
  simp only [e] at h
  rw [Z_eq hs, Complex.norm_real, Real.norm_of_nonneg (Z_pos hs).le] at h
  have hl := (Real.continuousAt_log (Z_pos (K := K) hs).ne').tendsto.comp h
  refine hl.congr fun S ↦ ?_
  simp only [Function.comp_apply]
  rw [Real.log_prod fun P _ ↦ (inv_pos.2 (factor_pos hs P)).ne']
  exact Finset.sum_congr rfl fun P _ ↦ Real.log_inv _

/-- `ln ζ_K(s) - ∑_P N(P)⁻ˢ` lies between `0` and `n ∑ p⁻²`. -/
theorem log_zeta_sub {s : ℝ} (hs : 1 < s) :
    0 ≤ Real.log (Z K s) - ∑' P : HeightOneSpectrum (𝓞 K), (N P : ℝ) ^ (-s) ∧
      Real.log (Z K s) - ∑' P : HeightOneSpectrum (𝓞 K), (N P : ℝ) ^ (-s) ≤ B K := by
  have h := (log_zeta (K := K) hs).sub (summable_primes hs).hasSum
  have hb (P : HeightOneSpectrum (𝓞 K)) := log_series (term_nonneg s P) (by
    calc (N P : ℝ) ^ (-s) ≤ (N P : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_N P) (by linarith)
      _ = (N P : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ two_pos (by exact_mod_cast Euler.two_le_N P))
  refine ⟨h.nonneg fun P ↦ (hb P).1, ?_⟩
  refine (hasSum_le (fun P ↦ (hb P).2.trans ?_) h sum_squares.1.hasSum).trans sum_squares.2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (N_pos P).le]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_N P) (by push_cast; linarith)

/-- `(s-1)ζ_K(s)` is continuous and positive for `1 < s ≤ 2` with a positive limit at `1`. So its
logarithm is bounded. -/
theorem log_bounded : ∃ C, ∀ s : ℝ, 1 < s → s ≤ 2 → |Real.log ((s - 1) * Z K s)| ≤ C := by
  have hpos {s : ℝ} (hs : 1 < s) : 0 < (s - 1) * Z K s := mul_pos (by linarith) (Z_pos hs)
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log ((s - 1) * Z K s)) (Ioi 1) := by
    refine ContinuousOn.log ?_ fun s hs ↦ (hpos hs).ne'
    refine ContinuousOn.mul (continuousOn_id.sub continuousOn_const) (Complex.continuous_re.comp_continuousOn ?_)
    refine (Euler.holomorphic K).continuousOn.comp Complex.continuous_ofReal.continuousOn ?_
    intro s hs; simpa using hs
  have hlim : Tendsto (fun s : ℝ ↦ (s - 1) * Z K s) (𝓝[>] 1)
      (𝓝 (ClassNumberFormula.kappa K)) := by
    refine (ClassNumberFormula.limit K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Z, Euler.zeta_real K hs, Complex.ofReal_re]
  have hlog := (Real.continuousAt_log (ClassNumberFormula.kappa_pos K).ne').tendsto.comp hlim
  have hev := hlog.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hu : 1 < u := hu
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := u) (b := 2)).exists_bound_of_continuousOn
    (hcont.mono fun s hs ↦ lt_of_lt_of_le hu hs.1)
  refine ⟨max (|Real.log (ClassNumberFormula.kappa K)| + 1) C, fun s h1 h2 ↦ ?_⟩
  rcases lt_or_ge s u with h | h
  · exact le_max_of_le_left (le_of_lt (hsub ⟨h1, h⟩))
  · exact le_max_of_le_right (hC s ⟨h, h2⟩)

variable (K) in
/-- Part (a) in the form `ln(1/(s-1)) + O(1)`. -/
theorem all_isLogSum : IsLogSum (univ : Set (HeightOneSpectrum (𝓞 K))) 1 := by
  obtain ⟨C, hC⟩ := log_bounded (K := K)
  refine ⟨C + B K, fun s h1 h2 ↦ ?_⟩
  have e : Real.log ((s - 1) * Z K s) = Real.log (Z K s) - Real.log (1 / (s - 1)) := by
    rw [Real.log_mul (by linarith) (Z_pos h1).ne', one_div, Real.log_inv]; ring
  have h3 := hC s h1 h2
  rw [e] at h3
  obtain ⟨h4, h5⟩ := log_zeta_sub (K := K) h1
  rw [primeSum_univ, one_mul]
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

/-! ### Step 3. The prime ideals whose norm is a prime number -/

variable (K) in
theorem primeNorm_isLogSum : IsLogSum (primeNorm K) 1 := by
  obtain ⟨C, hC⟩ := all_isLogSum K
  refine ⟨C + B K, fun s h1 h2 ↦ ?_⟩
  have h3 := hC s h1 h2
  have h4 := (sum_not_prime (K := K) h1.le).2
  have h5 := primeSum_nonneg (primeNorm K)ᶜ s
  rw [primeSum_univ, ← primeSum_add_compl (primeNorm K) h1] at h3
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

variable (K) in
/-- `nt.dedekind-zeta.primes.proof`, parts (a) and (b). -/
theorem primes :
    ((∃ C, ∀ s : ℝ, 1 < s → s ≤ 2 →
        |∑' P : HeightOneSpectrum (𝓞 K), (absNorm P.asIdeal : ℝ) ^ (-s) -
          Real.log (1 / (s - 1))| ≤ C) ∧
      HasDensity (univ : Set (HeightOneSpectrum (𝓞 K))) 1) ∧
    ((∃ C, ∀ s : ℝ, 1 ≤ s →
        Summable (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ (absNorm P.asIdeal).Prime} ↦
          (absNorm P.1.asIdeal : ℝ) ^ (-s)) ∧
        ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ (absNorm P.asIdeal).Prime},
          (absNorm P.1.asIdeal : ℝ) ^ (-s) ≤ C) ∧
      HasDensity {P : HeightOneSpectrum (𝓞 K) | (absNorm P.asIdeal).Prime} 1 ∧
      {P : HeightOneSpectrum (𝓞 K) | (absNorm P.asIdeal).Prime}.Infinite) := by
  refine ⟨⟨?_, (all_isLogSum K).hasDensity⟩, ⟨B K, fun s hs ↦ sum_not_prime hs⟩,
    (primeNorm_isLogSum K).hasDensity, fun hfin ↦ ?_⟩
  · obtain ⟨C, hC⟩ := all_isLogSum K
    refine ⟨C, fun s h1 h2 ↦ ?_⟩
    have := hC s h1 h2
    rwa [primeSum_univ, one_mul] at this
  · exact one_ne_zero ((primeNorm_isLogSum K).hasDensity.unique (density_finite hfin))

end Arche.Lessons.DedekindZeta.Primes
