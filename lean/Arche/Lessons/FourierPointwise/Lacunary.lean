import Mathlib
import Arche.Lessons.FourierPointwise.Absolutely
import Arche.Lessons.FourierPointwise.RieszProducts

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.Lacunary
open Shared (wave coeff S)
open Arche.Lessons.FourierSeries
open Bessel (μ F e a)

/-- Step 1. The choice of the number `r` of classes. -/
lemma chooseR {q : ℝ} (hq : 1 < q) : ∃ r : ℕ, 1 ≤ r ∧ 3 ≤ q ^ r ∧ 1 / (q ^ r - 1) < 1 - 1 / q := by
  have hq' : 0 < 1 - 1 / q := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hq
  have t := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨r, h1, h2, h3⟩ := ((eventually_ge_atTop 1).and ((t.eventually_ge_atTop 3).and
    (t.eventually_gt_atTop (1 + 1 / (1 - 1 / q))))).exists
  refine ⟨r, h1, h2, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  have : 1 / (1 - 1 / q) < q ^ r - 1 := by linarith
  rw [div_lt_iff₀ hq'] at this
  linarith

section
variable {q : ℝ} {lam : ℕ → ℤ}

lemma growth (hq : 1 < q) (hg : ∀ k, q * lam k ≤ lam (k+1)) (i d : ℕ) :
    q ^ d * lam i ≤ lam (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hg _)

lemma next (hq : 1 < q) (h1 : ∀ k, 1 ≤ lam k) (hg : ∀ k, q * lam k ≤ lam (k+1)) {i j d : ℕ}
    (h : i + d ≤ j) : q ^ d * lam i ≤ lam j := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have hi : (1 : ℝ) ≤ lam i := by exact_mod_cast h1 i
  refine le_trans ?_ ((growth hq hg i (d + c)).trans_eq (by rw [add_assoc]))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le (by omega)) (by linarith)

lemma mono (hq : 1 < q) (h1 : ∀ k, 1 ≤ lam k) (hg : ∀ k, q * lam k ≤ lam (k+1)) :
    StrictMono lam := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hk : (1 : ℝ) ≤ lam k := by exact_mod_cast h1 k
  have : (lam k : ℝ) < lam (k+1) := by nlinarith [hg k]
  exact_mod_cast this

/-- Step 1. The Riesz product for a finite set of indices in one class modulo `r`. -/
lemma product (hq : 1 < q) (h1 : ∀ k, 1 ≤ lam k) (hg : ∀ k, q * lam k ≤ lam (k+1)) {r : ℕ}
    (h3 : 3 ≤ q ^ r) (hr : 1 / (q ^ r - 1) < 1 - 1 / q)
    (K : Finset ℕ) (hK : ∀ i ∈ K, ∀ j ∈ K, i % r = j % r) (u : ℕ → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ∃ R : ℝ → ℝ, Continuous R ∧ (∀ x, 0 ≤ R x) ∧ (∫ x in (0:ℝ)..1, R x) = 1 ∧
      (∀ k ∈ K, coeff (fun x => (R x : ℂ)) (lam k) = u k / 2) ∧
      ∀ j ∉ K, coeff (fun x => (R x : ℂ)) (lam j) = 0 := by
  let i := K.orderEmbOfFin rfl
  have gap (k l : Fin K.card) (h : (k : ℕ) + 1 = l) : q ^ r * lam (i k) ≤ lam (i l) := by
    refine next hq h1 hg ?_
    have lt : i k < i l := i.strictMono (Fin.lt_def.mpr (by omega))
    have md : i k % r = i l % r :=
      hK _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
    have dv : r ∣ i l - i k := (Nat.modEq_iff_dvd' lt.le).mp md
    have := Nat.le_of_dvd (by omega) dv
    omega
  obtain ⟨⟨pos, one⟩, b, c⟩ := RieszProducts.rieszProducts (fun k => lam (i k)) (fun k => h1 _)
    h3 gap (fun k => u (i k)) (fun k => hu _)
  refine ⟨_, ?_, pos, one, fun k hk => ?_, fun j hj => ?_⟩
  · unfold RieszProducts.R; fun_prop
  · obtain ⟨t, rfl⟩ : k ∈ Set.range i := by
      rw [Finset.range_orderEmbOfFin]; exact hk
    exact b t
  · by_contra hne
    obtain ⟨t, ht⟩ := c _ (h1 j) hne
    have hjt : j ≠ i t := fun h => hj (h ▸ Finset.orderEmbOfFin_mem _ _ _)
    have pt : (1 : ℝ) ≤ lam (i t) := by exact_mod_cast h1 (i t)
    have key : (1 - 1 / q) * lam (i t) ≤ |(lam j : ℝ) - lam (i t)| := by
      rcases hjt.lt_or_gt with h | h
      · have := next hq h1 hg (d := 1) (show j + 1 ≤ i t from h)
        rw [pow_one, mul_comm, ← le_div_iff₀ (by linarith)] at this
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        have e : (1 - 1 / q) * (lam (i t) : ℝ) = lam (i t) - lam (i t) / q := by ring
        linarith
      · have := next hq h1 hg (d := 1) (show i t + 1 ≤ j from h)
        rw [pow_one] at this
        refine le_trans ?_ (le_abs_self _)
        have : 1 - 1 / q ≤ q - 1 := by
          have : 2 ≤ q + 1 / q := by
            rw [← sub_nonneg, show q + 1 / q - 2 = (q - 1) ^ 2 / q by field_simp; ring]
            positivity
          linarith
        nlinarith
    have := key.trans ht
    rw [div_eq_mul_one_div (lam (i t) : ℝ), mul_comm (lam (i t) : ℝ)] at this
    exact absurd (le_of_mul_le_mul_right this (by linarith)) (not_le.mpr hr)

/-- For a real function the conjugate of a coefficient is an integral against the wave. -/
lemma conj_coeff (R : ℝ → ℝ) (n : ℤ) :
    conj (coeff (fun x => (R x : ℂ)) n) = ∫ x in (0:ℝ)..1, wave n x * R x := by
  rw [coeff, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  rw [← Shared.wave_fourier, ← Shared.wave_fourier, AddCircle.fourier_neg, Complex.conj_conj, mul_comm]

/-- Step 2. The inequality for polynomials with the frequencies `λ_k`. -/
lemma polynomial (hq : 1 < q) (h1 : ∀ k, 1 ≤ lam k) (hg : ∀ k, q * lam k ≤ lam (k+1)) {r : ℕ}
    (hr0 : 1 ≤ r) (h3 : 3 ≤ q ^ r) (hr : 1 / (q ^ r - 1) < 1 - 1 / q) (m : ℕ) (c : ℕ → ℂ) {A : ℝ}
    (hA : ∀ x, ‖∑ k ∈ Finset.range m, c k * wave (lam k) x‖ ≤ A) :
    ∑ k ∈ Finset.range m, ‖c k‖ ≤ 2 * r * A := by
  have cls (s : ℕ) : ∑ k ∈ (Finset.range m).filter (· % r = s), ‖c k‖ ≤ 2 * A := by
    let K := (Finset.range m).filter (· % r = s)
    let u : ℕ → ℂ := fun k => if c k = 0 then 1 else c k / ‖c k‖
    have hu (k : ℕ) : ‖u k‖ ≤ 1 := by
      by_cases h : c k = 0
      · simp [u, h]
      · have : ‖c k‖ ≠ 0 := norm_ne_zero_iff.mpr h
        simp [u, h]
    have cu (k : ℕ) : c k * conj (u k) = ‖c k‖ := by
      by_cases h : c k = 0
      · simp [h]
      · have : (‖c k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        simp only [u, h, ite_false, map_div₀, Complex.conj_ofReal]
        rw [← mul_div_assoc, Complex.mul_conj']
        field_simp
    obtain ⟨R, cont, pos, one, inK, outK⟩ := product hq h1 hg h3 hr K
      (fun i hi j hj => (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) u hu
    have eq : (∫ x in (0:ℝ)..1, (∑ k ∈ Finset.range m, c k * wave (lam k) x) * R x) =
        ((1 / 2 * ∑ k ∈ K, ‖c k‖ : ℝ) : ℂ) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [intervalIntegral.integral_finsetSum fun k _ =>
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [intervalIntegral.integral_const_mul, ← conj_coeff]
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      split_ifs with h
      · rw [inK k (Finset.mem_filter.mpr ⟨hk, h⟩), map_div₀, ← mul_div_assoc, cu]
        rw [Complex.conj_ofNat]; push_cast; ring
      · rw [outK k fun h' => h (Finset.mem_filter.mp h').2]; simp
    have bd : ‖∫ x in (0:ℝ)..1, (∑ k ∈ Finset.range m, c k * wave (lam k) x) * R x‖ ≤ A := by
      refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => A * R x) zero_le_one
        (Eventually.of_forall fun x _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos x)]
        exact mul_le_mul_of_nonneg_right (hA x) (pos x)
      · rw [intervalIntegral.integral_const_mul, one, mul_one]
    rw [eq, Complex.norm_real] at bd
    have := (le_abs_self _).trans bd
    linarith
  calc _ = ∑ s ∈ Finset.range r, ∑ k ∈ (Finset.range m).filter (· % r = s), ‖c k‖ :=
        (Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) _).symm
    _ ≤ ∑ s ∈ Finset.range r, 2 * A := Finset.sum_le_sum fun s _ => cls s
    _ = _ := by simp; ring

/-- Step 3. Averages do not increase the maximum. -/
lemma average (f : F) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) {N : ℕ} (hN : 0 < N) (x : Bessel.T) :
    ‖Fejer.sigma f N x‖ ≤ A := by
  have hW := Fejer.contW N
  have pos (t : Bessel.T) : 0 ≤ Fejer.W N t := by unfold Fejer.W; positivity
  rw [← Fejer.conv]
  refine (norm_integral_le_of_norm_le (g := fun t => Fejer.W N t * A)
    (Fejer.integ (by fun_prop)) (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [Fejer.square, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos t)]
    exact mul_le_mul_of_nonneg_left (hA _) (pos t)
  · rw [integral_mul_const, Fejer.mass hN, one_mul]

/-- Step 3. The average as a polynomial with the frequencies `λ_k`. -/
lemma averageSum (hm : StrictMono lam) (h1 : ∀ k, 1 ≤ lam k) (f : F)
    (h0 : ∀ n, (∀ k, n ≠ lam k) → a f n = 0) (N : ℕ) (x : ℝ) :
    Fejer.sigma f N (x : Bessel.T) =
      ∑ k ∈ Finset.range N, Fejer.w N (lam k) * a f (lam k) * wave (lam k) x := by
  have big (k : ℕ) : (k : ℤ) + 1 ≤ lam k := by
    induction k with
    | zero => simpa using h1 0
    | succ k ih => have := hm (Nat.lt_add_one k); push_cast; omega
  simp only [Fejer.sigma, Bessel.poly, sum_apply, smul_apply, smul_eq_mul, Absolutely.e_coe]
  rw [← Finset.sum_image (s := Finset.range N) (g := lam)
    (f := fun n => Fejer.w N n * a f n * wave n x) (fun _ _ _ _ h => hm.injective h)]
  refine Finset.sum_congr_of_eq_on_inter (fun n _ hn => ?_) (fun n _ hn => ?_) fun _ _ _ => rfl
  · by_cases h : ∀ k, n ≠ lam k
    · simp [h0 n h]
    · push Not at h
      obtain ⟨k, rfl⟩ := h
      have hk : N ≤ k := by
        by_contra hc
        exact hn (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (not_le.mp hc)))
      have : N - (lam k).natAbs = 0 := by have := big k; omega
      simp [Fejer.w, this]
  · have : N - n.natAbs = 0 := by
      simp only [Fejer.band, Finset.mem_Icc] at hn; omega
    simp [Fejer.w, this]

lemma weight (n : ℤ) : Tendsto (fun N : ℕ => ‖Fejer.w N n‖) atTop (𝓝 1) := by
  have t : Tendsto (fun N : ℕ => 1 - (n.natAbs : ℝ) / N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (n.natAbs:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop n.natAbs, eventually_gt_atTop 0] with N h h0
  have : (N : ℝ) ≠ 0 := by positivity
  simp only [Fejer.w, norm_div, Complex.norm_natCast]
  rw [Nat.cast_sub h]; field_simp

end

/-- ana.fourier-pointwise.lacunary.proof. For every `q > 1` one constant bounds the sum of the
absolute values of the coefficients by the maximum, for all sequences of frequencies that grow by
the factor `q`; the Fourier series converges absolutely and uniformly. -/
theorem lacunary {q : ℝ} (hq : 1 < q) : ∃ C : ℝ, ∀ lam : ℕ → ℤ, (∀ k, 1 ≤ lam k) →
    (∀ k, q * lam k ≤ lam (k+1)) → ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
    (∀ n, (∀ k, n ≠ lam k) → coeff f n = 0) →
      (∃ x₀, IsMaxOn (fun x => ‖f x‖) Set.univ x₀ ∧
        Summable (fun k => ‖coeff f (lam k)‖) ∧ ∑' k, ‖coeff f (lam k)‖ ≤ C * ‖f x₀‖) ∧
      Summable (fun n : ℤ => ‖coeff f n‖) ∧ TendstoUniformly (S f) f atTop := by
  obtain ⟨r, hr0, h3, hr⟩ := chooseR hq
  refine ⟨2 * r, fun lam h1 hg f hf per h0 => ?_⟩
  have hm := mono hq h1 hg
  let g : F := Absolutely.lift per hf
  have ag (n : ℤ) : a g n = coeff f n := Absolutely.coeff_lift per hf n
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.norm.continuousOn
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hA (y : Bessel.T) : ‖g y‖ ≤ ‖f x₀‖ := ht (Set.mem_univ y)
  have fin (m : ℕ) : ∑ k ∈ Finset.range m, ‖coeff f (lam k)‖ ≤ 2 * r * ‖f x₀‖ := by
    have lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range m, ‖Fejer.w N (lam k)‖ * ‖coeff f (lam k)‖)
        atTop (𝓝 (∑ k ∈ Finset.range m, 1 * ‖coeff f (lam k)‖)) :=
      tendsto_finsetSum _ fun k _ => (weight (lam k)).mul_const _
    simp only [one_mul] at lim
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with N hN hN0
    have p := polynomial hq h1 hg hr0 h3 hr N (fun k => Fejer.w N (lam k) * a g (lam k))
      (A := ‖f x₀‖) fun x => by
        rw [← averageSum hm h1 g (fun n hn => (ag n).trans (h0 n hn))]
        exact average g hA hN0 _
    refine le_trans ?_ p
    simp only [norm_mul, ag]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
      fun _ _ _ => by positivity
  have s1 : Summable (fun k => ‖coeff f (lam k)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) fin
  have s2 : Summable (fun n : ℤ => ‖coeff f n‖) := by
    refine (hm.injective.summable_iff fun n hn => ?_).mp s1
    rw [h0 n fun k h => hn ⟨k, h.symm⟩, norm_zero]
  exact ⟨⟨x₀, fun y _ => hA y, s1, Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fin⟩,
    s2, Absolutely.uniform per hf s2⟩

end Arche.Lessons.FourierPointwise.Lacunary
