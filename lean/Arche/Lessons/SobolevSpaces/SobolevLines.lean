import Arche.Lessons.SobolevSpaces.LoomisWhitney
import Arche.Lessons.SobolevSpaces.Weak
import Arche.Lessons.SobolevSpaces.Shared
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Sobolev's inequality by integration along the axes, and the remark that no other exponent is
possible.
-/

namespace Arche.Lessons.SobolevSpaces.SobolevLines
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Shared
open scoped ENNReal NNReal ContDiff Gradient

variable {m n : ℕ}

/-- The two half-lines from a point: `2|u(s)| ≤ ∫ |u'|`. -/
lemma halfLines {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (cu : HasCompactSupport u) (s : ℝ) :
    2 * ‖u s‖ₑ ≤ ∫⁻ t, ‖deriv u t‖ₑ := by
  have a : ‖u s‖ₑ ≤ ∫⁻ t in Iic s, ‖deriv u t‖ₑ := by
    rw [← cu.integral_Iic_deriv_eq hu s]
    exact eNorm_integral_le_lintegral_eNorm _
  have b : ‖u s‖ₑ ≤ ∫⁻ t in Ioi s, ‖deriv u t‖ₑ := by
    rw [← eNorm_neg, ← cu.integral_Ioi_deriv_eq hu s]
    exact eNorm_integral_le_lintegral_eNorm _
  rw [← compl_Iic] at b
  rw [two_mul, ← lintegral_add_compl _ (measurableSet_Iic (a := s))]
  exact add_le_add a b

/-- Step 1. The case `p = 1`, for a continuously differentiable function that is `0` outside of a
compact set: `‖f‖_{n/(n-1)} ≤ ½‖∇f‖₁`, with `n = m + 1`. -/
lemma one (hm : 1 ≤ m) {f : E (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) :
    eLpNorm f (ENNReal.ofReal (((m : ℝ) + 1) / m)) volume ≤ 2⁻¹ * eLpNorm (∇ f) 1 volume := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have q0 : 0 < ((m : ℝ) + 1) / m := by positivity
  have cg : Continuous (∇ f) := continuous_grad hf
  let g (i : Fin (m + 1)) (y : Fin m → ℝ) : ℝ≥0∞ := 2⁻¹ * ∫⁻ t, ‖∇ f (place i y t)‖ₑ
  have mg (i) : Measurable (g i) :=
    ((cg.comp (continuous_place i)).measurable.eNorm.lintegral_prod_right').const_mul _
  -- the `n` bounds
  have bound (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
      ‖f (WithLp.toLp 2 x)‖ₑ ≤ g i (i.removeNth x) := by
    have h := halfLines (line_smooth i hf (i.removeNth x)) (line_compact i cf (i.removeNth x)) (x i)
    have e : place i (i.removeNth x) (x i) = WithLp.toLp 2 x := place_remove i (WithLp.toLp 2 x)
    rw [e] at h
    have k : ∫⁻ t, ‖deriv (fun t => f (place i (i.removeNth x) t)) t‖ₑ ≤
        ∫⁻ t, ‖∇ f (place i (i.removeNth x) t)‖ₑ := by
      refine lintegral_mono fun t => ?_
      rw [(line_hasDerivAt i hf _ t).deriv, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (abs_partial_le f i _)
    calc _ = 2⁻¹ * (2 * ‖f (WithLp.toLp 2 x)‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      _ ≤ _ := mul_le_mul_right (h.trans k) _
  have int (i : Fin (m + 1)) : ∫⁻ y, g i y = 2⁻¹ * eLpNorm (∇ f) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm cg.aestronglyMeasurable,
      lintegral_place i cg.measurable.eNorm.aemeasurable]
    exact lintegral_const_mul _ (cg.comp (continuous_place i)).measurable.eNorm.lintegral_prod_right'
  have key : ∫⁻ x, ‖f x‖ₑ ^ (((m : ℝ) + 1) / m) ≤
      (2⁻¹ * eLpNorm (∇ f) 1 volume) ^ (((m : ℝ) + 1) / m) := by
    rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).lintegral_comp
      (hf.continuous.measurable.eNorm.pow_const _)]
    calc _ ≤ ∫⁻ x : Fin (m + 1) → ℝ, ∏ i, g i (i.removeNth x) ^ (1 / (m : ℝ)) := by
          refine lintegral_mono fun x => ?_
          calc _ = ∏ _i : Fin (m + 1), ‖f (WithLp.toLp 2 x)‖ₑ ^ (1 / (m : ℝ)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
                  ← ENNReal.rpow_mul]
                congr 1; push_cast; ring
            _ ≤ _ := by gcongr with i; exact bound i x
      _ ≤ _ := (LoomisWhitney.loomisWhitney m hm).1 g mg
      _ = _ := by
          simp only [int]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          congr 1; push_cast; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using q0) (by simp)
    hf.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal q0.le]
  calc _ ≤ _ := ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel q0.ne', ENNReal.rpow_one]

/-- The factor `s / 2` of the proof; it is `1 / 2` for `p = 1`. -/
noncomputable def factor (n : ℕ) (p : ℝ) : ℝ := p * (n - 1) / (n - p) / 2

/-- Step 2. Test functions and `1 ≤ p < n`: apply the case `p = 1` to `|f|^s`. -/
lemma test {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {f : E n → ℝ} (hf : IsTest univ f) :
    eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume ≤
      ENNReal.ofReal (factor n p) * eLpNorm (∇ f) (ENNReal.ofReal p) volume := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; norm_num at pn; linarith)
  push_cast at pn ⊢
  have m0 : (0 : ℝ) < m := by linarith
  have hm : 1 ≤ m := by exact_mod_cast m0
  have d0 : 0 < (m : ℝ) + 1 - p := by linarith
  have cf := hf.smooth.continuous
  have hf1 : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  rcases p1.eq_or_lt with rfl | p1
  · have e : factor (m + 1) 1 = 2⁻¹ := by
      unfold factor; push_cast; rw [add_sub_cancel_right]; field_simp
    have h := one hm hf1 hf.compact
    rw [e, ENNReal.ofReal_inv_of_pos two_pos]
    simpa using h
  · set s : ℝ := p * m / (m + 1 - p) with hs
    have s1 : 1 < s := by rw [hs, lt_div_iff₀ d0]; nlinarith
    set r : ℝ := (m + 1) * p / (m + 1 - p) with hr
    have r0 : 0 < r := by positivity
    have fac : factor (m + 1) p = s / 2 := by unfold factor; push_cast; rw [add_sub_cancel_right]
    let A := eLpNorm f (ENNReal.ofReal r) volume
    let B := eLpNorm (∇ f) (ENNReal.ofReal p) volume
    have At : A ≠ ⊤ := (hf.memLp volume).eLpNorm_ne_top
    -- the function `|f|^s`
    let h : E (m + 1) → ℝ := fun x => ‖f x‖ ^ s
    have ch : ContDiff ℝ 1 h := hf1.norm_rpow s1
    have kh : HasCompactSupport h := hf.compact.comp_left (g := fun t : ℝ => ‖t‖ ^ s)
      (by simp [Real.zero_rpow (by linarith : s ≠ 0)])
    have dh (x) : ‖∇ h x‖ ≤ s * (‖f x‖ ^ (s - 1) * ‖∇ f x‖) := by
      rw [norm_grad, norm_grad, ← mul_assoc]
      exact norm_fderiv_norm_rpow_le (hf1.differentiable one_ne_zero) s1
    have left : eLpNorm h (ENNReal.ofReal (((m : ℝ) + 1) / m)) volume = A ^ s := by
      rw [eLpNorm_norm_rpow f cf.aestronglyMeasurable (by linarith),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 3; rw [hs, hr]; field_simp
    -- Hölder's inequality
    have cp : Continuous fun x => ‖f x‖ ^ (s - 1) := cf.norm.rpow_const fun _ => .inr (by linarith)
    have right : eLpNorm (∇ h) 1 volume ≤ ENNReal.ofReal s * (A ^ (s - 1) * B) := by
      have conj := Real.HolderConjugate.conjExponent p1
      have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := by
        have := conj.symm.ennrealOfReal
        simpa [Real.conjExponent] using this
      have q : eLpNorm (fun x => ‖f x‖ ^ (s - 1)) (ENNReal.ofReal (p / (p - 1))) volume =
          A ^ (s - 1) := by
        rw [eLpNorm_norm_rpow f cf.aestronglyMeasurable (by linarith),
          ← ENNReal.ofReal_mul (by have := conj.symm.pos; positivity)]
        congr 3
        have : p - 1 ≠ 0 := by linarith
        rw [hs, hr]; field_simp; ring
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := s) (g := fun x => ‖f x‖ ^ (s - 1) • ∇ f x)
        (continuous_grad ch).aestronglyMeasurable (.of_forall fun x => ?_) 1).trans ?_
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact dh x
      · gcongr
        rw [← q]
        have mg : AEStronglyMeasurable (∇ f) volume := (continuous_grad hf1).aestronglyMeasurable
        exact eLpNorm_smul_le_mul_eLpNorm (f := ∇ f) (φ := fun x => ‖f x‖ ^ (s - 1))
          cp.aestronglyMeasurable mg
    have main : A ^ s ≤ ENNReal.ofReal (s / 2) * B * A ^ (s - 1) := by
      rw [← left]
      refine (one hm ch kh).trans ((mul_le_mul_right right _).trans (le_of_eq ?_))
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos]
      simp only [ENNReal.ofReal_ofNat]
      ring
    rw [fac]
    change A ≤ _
    rcases eq_or_ne A 0 with a0 | a0
    · simp [a0]
    · have t0 : A ^ (s - 1) ≠ 0 := by simp [a0, At]
      have tt : A ^ (s - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) At
      rw [← ENNReal.mul_le_mul_iff_left t0 tt]
      refine le_trans (le_of_eq ?_) main
      nth_rw 1 [← ENNReal.rpow_one A]
      rw [← ENNReal.rpow_add _ _ a0 At]
      congr 1; ring

/-- Step 3. All functions of `W^{1,p}(ℝⁿ)`: test functions that tend to `f` in `W^{1,p}` also
converge in `L^{p*}`, and the two limits agree almost everywhere. -/
theorem sobolev {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {f : E n → ℝ} {g : E n → E n}
    (h : HasGrad univ (ENNReal.ofReal p) f g) :
    MemLp f (ENNReal.ofReal (n * p / (n - p))) volume ∧
      eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume ≤
        ENNReal.ofReal (factor n p) * eLpNorm g (ENNReal.ofReal p) volume := by
  set q := ENNReal.ofReal (n * p / (n - p)) with hq
  let c := ENNReal.ofReal (factor n p)
  have ct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal p1⟩
  have q1 : 1 ≤ q := by
    rw [hq, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have : Fact (1 ≤ q) := ⟨q1⟩
  obtain ⟨φ, tφ, l⟩ := (Weak.dense (by simp) h).limit
  have l1 : Tendsto (fun j => eLpNorm (φ j - f) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    simpa using l.fst
  have l2 : Tendsto (fun j => eLpNorm (∇ (φ j) - g) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    simpa using l.snd
  have mφ (j) : MemLp (φ j) q volume := (tφ j).memLp _
  -- the sequence converges in `L^{p*}`
  have cau : CauchySeq fun j => (mφ j).toLp (φ j) := by
    have lc : Tendsto (fun j => c * eLpNorm (∇ (φ j) - g) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by simpa using ENNReal.Tendsto.const_mul l2 (.inr ct)
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (lc.eventually_lt_const (ENNReal.half_pos (pos_iff_ne_zero.mp hε)))
    refine ⟨N, fun j hj k hk => ?_⟩
    have dif {i : ℕ} : Differentiable ℝ (φ i) := (tφ i).smooth.differentiable (by simp)
    rw [Lp.edist_toLp_toLp]
    calc _ ≤ c * eLpNorm (∇ (φ j - φ k)) (ENNReal.ofReal p) volume :=
          test p1 pn (IsTest.sub (tφ j) (tφ k))
      _ = c * eLpNorm ((∇ (φ j) - g) + (g - ∇ (φ k))) (ENNReal.ofReal p) volume := by
          rw [grad_sub dif dif, sub_add_sub_cancel]
      _ ≤ c * (eLpNorm (∇ (φ j) - g) (ENNReal.ofReal p) volume +
            eLpNorm (∇ (φ k) - g) (ENNReal.ofReal p) volume) := by
          rw [eLpNorm_sub_comm (∇ (φ k))]
          gcongr
          exact eLpNorm_add_le Fact.out
      _ < ε := by
          rw [mul_add, ← ENNReal.add_halves ε]
          exact ENNReal.add_lt_add (hN j hj) (hN k hk)
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete cau
  have lF : Tendsto (fun j => eLpNorm (φ j - (F : E n → ℝ)) q volume) atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hF
    exact hF.congr fun j => eLpNorm_congr_ae ((mφ j).coeFn_toLp.sub .rfl)
  -- the limit is `f`
  have e : F =ᵐ[volume] f := by
    obtain ⟨a, ha, la⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
      (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)).ne' l1).exists_seq_tendsto_ae
    obtain ⟨b, hb, lb⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le q1).ne'
      (lF.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [la, lb] with x hx hy
    exact tendsto_nhds_unique hy (hx.comp hb.tendsto_atTop)
  have mf : MemLp f q volume := (Lp.memLp F).ae_eq e
  refine ⟨mf, ?_⟩
  have lf : Tendsto (fun j => eLpNorm (φ j - f) q volume) atTop (𝓝 0) :=
    lF.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub e)
  have lim : Tendsto (fun j => eLpNorm (φ j - f) q volume +
      c * (eLpNorm (∇ (φ j) - g) (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume))
      atTop (𝓝 (0 + c * (0 + eLpNorm g (ENNReal.ofReal p) volume))) :=
    lf.add (ENNReal.Tendsto.const_mul (l2.add tendsto_const_nhds) (.inr ct))
  simp only [zero_add] at lim
  refine ge_of_tendsto' lim fun j => ?_
  calc _ = eLpNorm ((f - φ j) + φ j) q volume := by rw [sub_add_cancel]
    _ ≤ _ := eLpNorm_add_le q1
    _ ≤ _ := by
        rw [eLpNorm_sub_comm f]
        gcongr
        refine (test p1 pn (tφ j)).trans ?_
        gcongr
        have := eLpNorm_add_le (f := ∇ (φ j) - g) (g := g) (μ := volume) (p := ENNReal.ofReal p)
          Fact.out
        rwa [sub_add_cancel] at this

/-- A test function that is not zero. -/
lemma exists_test {U : Set (E n)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ f, IsTest U f ∧ f ≠ 0 := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨φ, a, b, c, -, d⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hx)
  exact ⟨φ, ⟨c, b, a⟩, fun h => by simp [h] at d⟩

lemma norm_pos {f : E n → ℝ} (hf : Continuous f) (ne : f ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm f q volume ≠ 0 := by
  rw [Ne, eLpNorm_eq_zero_iff hq]
  exact fun h => ne ((hf.ae_eq_iff_eq volume continuous_const).mp h)

/-- No other exponent is possible: compare the inequality for `f(tx)` with all `t > 0`. -/
theorem exponent {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {q : ℝ≥0∞} (hq : q ≠ 0)
    (h : ∃ C : ℝ≥0, ∀ f : E n → ℝ, IsTest univ f →
      eLpNorm f q volume ≤ C * eLpNorm (∇ f) (ENNReal.ofReal p) volume) :
    q = ENNReal.ofReal (n * p / (n - p)) := by
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have d0 : (0 : ℝ) < n - p := by linarith
  obtain ⟨C, hC⟩ := h
  obtain ⟨f, tf, ne⟩ := exists_test (n := n) isOpen_univ univ_nonempty
  let A := eLpNorm f q volume
  let B := eLpNorm (∇ f) (ENNReal.ofReal p) volume
  have a0 : 0 < A.toReal := ENNReal.toReal_pos (norm_pos tf.smooth.continuous ne hq)
    (tf.memLp volume).eLpNorm_ne_top
  have Bt : B ≠ ⊤ := (tf.grad_memLp volume).eLpNorm_ne_top
  let e : ℝ := n / p - 1 - n / q.toReal
  -- the inequality for `f(tx)`
  have scaled (t : ℝ) (ht : 0 < t) : t ^ e * A.toReal ≤ C * B.toReal := by
    have tt : IsTest univ fun x => f (t • x) :=
      ⟨tf.smooth.comp (contDiff_const_smul t), tf.compact.comp_smul ht.ne', subset_univ _⟩
    have k := hC _ tt
    have k1 := eLpNorm_rescale tf.smooth.continuous ht 0 q
    have k2 := eLpNorm_rescale (continuous_grad (tf.smooth.of_le (by simp))) ht 0 (ENNReal.ofReal p)
    simp only [sub_zero] at k1 k2
    have g : ∇ (fun x => f (t • x)) = t • fun x => ∇ f (t • x) := by
      ext1 x
      simpa using grad_rescale (tf.smooth.differentiable (by simp)) 1 t 0 x
    rw [k1, g, eLpNorm_const_smul, k2, ENNReal.toReal_ofReal p0.le, Real.eNorm_of_nonneg ht.le] at k
    have k' := ENNReal.toReal_mono (by finiteness) k
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
      ENNReal.toReal_ofReal ht.le, ENNReal.coe_toReal] at k'
    have u1 : t ^ e = t ^ (n / p - 1) * t ^ (-(n / q.toReal)) := by
      rw [← Real.rpow_add ht]; congr 1
    have u2 : t ^ (n / p - 1) * (t * t ^ (-(n / p))) = 1 := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      ring_nf; simp
    calc _ = t ^ (n / p - 1) * (t ^ (-(n / q.toReal)) * A.toReal) := by rw [u1]; ring
      _ ≤ t ^ (n / p - 1) * (C * (t * (t ^ (-(n / p)) * B.toReal))) := by gcongr
      _ = C * B.toReal * (t ^ (n / p - 1) * (t * t ^ (-(n / p)))) := by ring
      _ = _ := by rw [u2, mul_one]
  have e0 : e = 0 := by
    by_contra e0
    obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ C * B.toReal < s * A.toReal :=
      ⟨(C * B.toReal + 1) / A.toReal, by positivity, by rw [div_mul_cancel₀ _ a0.ne']; linarith⟩
    have := scaled (s ^ e⁻¹) (by positivity)
    rw [← Real.rpow_mul s0.le, inv_mul_cancel₀ e0, Real.rpow_one] at this
    linarith
  have q0 : q.toReal ≠ 0 := by
    intro z
    have : (n : ℝ) / p - 1 = 0 := by simpa [e, z] using e0
    rw [sub_eq_zero, div_eq_one_iff_eq p0.ne'] at this
    linarith
  have qt : q ≠ ⊤ := by rintro rfl; simp at q0
  rw [← ENNReal.ofReal_toReal qt]
  congr 1
  have : (n : ℝ) / q.toReal = (n - p) / p := by
    have : (n : ℝ) / q.toReal = n / p - 1 := by linarith [show (n : ℝ) / p - 1 - n / q.toReal = 0 from e0]
    rw [this]; field_simp
  rw [div_eq_div_iff q0 p0.ne'] at this
  rw [eq_div_iff d0.ne']
  linarith

/-- ana.sobolev.sobolev.proof-by-lines. For `1 ≤ p < n` and `p* = np/(n-p)` there is a constant
that depends only on `n` and `p` with `‖f‖_{p*} ≤ C‖∇f‖_p` for all `f` in `W^{1,p}(ℝⁿ)`, and `p*`
is the only exponent for which there is such a constant. -/
theorem lines {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) :
    (∃ C : ℝ≥0, ∀ f g, HasGrad univ (ENNReal.ofReal p) f g →
      MemLp f (ENNReal.ofReal (n * p / (n - p))) volume ∧
      eLpNorm f (ENNReal.ofReal (n * p / (n - p))) (volume : Measure (E n)) ≤
        C * eLpNorm g (ENNReal.ofReal p) volume) ∧
    ∀ q : ℝ≥0∞, q ≠ 0 → (∃ C : ℝ≥0, ∀ f g, HasGrad univ (ENNReal.ofReal p) f g →
      eLpNorm f q (volume : Measure (E n)) ≤ C * eLpNorm g (ENNReal.ofReal p) volume) →
      q = ENNReal.ofReal (n * p / (n - p)) :=
  ⟨⟨(factor n p).toNNReal, fun _ _ h => sobolev p1 pn h⟩, fun _ hq ⟨C, hC⟩ =>
    exponent p1 pn hq ⟨C, fun _ tf => hC _ _ tf.hasGrad⟩⟩

end Arche.Lessons.SobolevSpaces.SobolevLines
