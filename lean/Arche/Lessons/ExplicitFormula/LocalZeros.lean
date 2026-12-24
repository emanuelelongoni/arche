import Mathlib

/-! nt.explicit.zeros.proof, Steps 1 to 3, for a holomorphic function on the disc `|z| < 7` that is
bounded by `B` on `|z| ≤ 6` and has absolute value more than `1/3` at the centre. -/

open Set Filter Complex Metric
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.ExplicitFormula.LocalZeros

/-- A holomorphic function has finitely many zeros in a compact set. -/
lemma finiteZeros {f : ℂ → ℂ} {U K : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    {x : ℂ} (hx : x ∈ U) (hfx : f x ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    {z | z ∈ K ∧ f z = 0}.Finite := by
  by_contra h
  obtain ⟨p, hp, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK (fun _ hz => hz.1)
  have fr := accPt_iff_frequently_nhdsNE.mp acc
  exact hfx (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU (hKU hp)
    (fr.mono fun z hz => hz.2) hx)

/-- Divide by finitely many zeros. -/
lemma divide {f : ℂ → ℂ} {U : Set ℂ} (o : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (fin : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤) (S : Finset ℂ) (hS : ↑S ⊆ U) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
      (∀ z ∈ U, f z = (∏ a ∈ S, (z - a) ^ analyticOrderNatAt f a) * h z) ∧ ∀ a ∈ S, h a ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h, dh, eq, nz⟩ := ih (fun z hz => hS (by simp [Finset.mem_coe.mp hz]))
    have aU : a ∈ U := hS (by simp)
    let m := analyticOrderNatAt f a
    have pa : AnalyticAt ℂ (fun z => ∏ b ∈ S, (z - b) ^ analyticOrderNatAt f b) a := by fun_prop
    have p0 : (∏ b ∈ S, (a - b) ^ analyticOrderNatAt f b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => pow_ne_zero _ (sub_ne_zero.mpr (by
        rintro rfl; exact ha hb))
    have oh : analyticOrderAt h a = m := by
      have e : f =ᶠ[𝓝 a] (fun z => ∏ b ∈ S, (z - b) ^ analyticOrderNatAt f b) * h := by
        filter_upwards [o.mem_nhds aU] with z hz using eq z hz
      have t := analyticOrderAt_congr e
      have z0 : analyticOrderAt (fun z => ∏ b ∈ S, (z - b) ^ analyticOrderNatAt f b) a = 0 :=
        analyticOrderAt_eq_zero.mpr (.inr p0)
      rw [analyticOrderAt_mul pa (dh a aU), z0, zero_add] at t
      rw [← t]; exact (Nat.cast_analyticOrderNatAt (fin a aU)).symm
    obtain ⟨g, ga, g0, he⟩ := (dh a aU).analyticOrderAt_eq_natCast.mp oh
    let k := Function.update (fun z => h z / (z - a) ^ m) a (g a)
    have ka : k =ᶠ[𝓝 a] g := by
      filter_upwards [he] with z hz
      by_cases hn : z = a
      · simp [k, hn]
      · have : z - a ≠ 0 := sub_ne_zero.mpr hn
        simp only [k, Function.update_of_ne hn, hz, smul_eq_mul]
        field_simp
    have off {z : ℂ} (hz : z ≠ a) : k =ᶠ[𝓝 z] fun z => h z / (z - a) ^ m := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using Function.update_of_ne hw _ _
    refine ⟨k, fun z hz => ?_, fun z hz => ?_, fun b hb => ?_⟩
    · by_cases hn : z = a
      · exact hn ▸ ga.congr ka.symm
      · refine AnalyticAt.congr ?_ (off hn).symm
        exact (dh z hz).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hn))
    · rw [Finset.prod_insert ha, eq z hz]
      by_cases hn : z = a
      · have := he.self_of_nhds
        rw [hn, this, ka.eq_of_nhds]; simp only [smul_eq_mul]; ring
      · have := pow_ne_zero m (sub_ne_zero.mpr hn)
        rw [show k z = h z / (z - a) ^ m from (off hn).eq_of_nhds]
        change _ = (z - a) ^ m * _ * _
        field_simp
    · rcases Finset.mem_insert.mp hb with hb | hb
      · subst hb
        rw [ka.eq_of_nhds]; exact g0
      · have hn : b ≠ a := fun e => ha (e ▸ hb)
        rw [(off hn).eq_of_nhds]
        exact div_ne_zero (nz b hb) (pow_ne_zero _ (sub_ne_zero.mpr hn))

/-- Step 3: the function `g` has a logarithm on `|z| < 4`; its real part is bounded from one side,
and the lemma of Schwarz bounds the derivative. -/
lemma logBound {g : ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L) (hg : DifferentiableOn ℂ g (ball 0 4))
    (nz : ∀ z ∈ ball (0 : ℂ) 4, g z ≠ 0) (up : ∀ z ∈ ball (0 : ℂ) 4, Real.log ‖g z‖ ≤ L)
    (g0 : 1 ≤ ‖g 0‖) {z : ℂ} (hz : ‖z‖ ≤ 7/2) : ‖deriv g z / g z‖ ≤ 120 * (1 + L) := by
  have o : IsOpen (ball (0 : ℂ) 4) := isOpen_ball
  have dl : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 4) :=
    (hg.deriv o).div hg nz
  obtain ⟨p, hp⟩ := dl.isExactOn_ball
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := by simp
  have cst : ∀ z ∈ ball (0 : ℂ) 4, g z * exp (-p z) = g 0 * exp (-p 0) := by
    have d : ∀ z ∈ ball (0 : ℂ) 4, HasDerivAt (fun z => g z * exp (-p z)) 0 z := by
      intro z hz
      have hgz := (hg.differentiableAt (o.mem_nhds hz)).hasDerivAt
      convert! hgz.mul (hp z hz).neg.cexp using 1
      have := nz z hz
      simp only [Pi.neg_apply]
      field_simp; ring
    intro z hz
    exact (convex_ball (0 : ℂ) 4).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen o hz]
        ext; simp [(d z hz).deriv]) hz m0
  -- the logarithm with the suitable constant
  let h := fun z => p z + log (g 0 * exp (-p 0))
  have c0 : g 0 * exp (-p 0) ≠ 0 := mul_ne_zero (nz 0 m0) (exp_ne_zero _)
  have gh : ∀ z ∈ ball (0 : ℂ) 4, g z = exp (h z) := by
    intro z hz
    rw [exp_add, exp_log c0, ← cst z hz, exp_neg]
    have := exp_ne_zero (p z); field_simp
  have dh : ∀ z ∈ ball (0 : ℂ) 4, HasDerivAt h (deriv g z / g z) z := fun z hz =>
    (hp z hz).add_const _
  have re : ∀ z ∈ ball (0 : ℂ) 4, (h z).re = Real.log ‖g z‖ := fun z hz => by
    rw [gh z hz, norm_exp, Real.log_exp]
  let A := 1 + L
  let F := fun z => (A : ℂ) - h z
  have F1 : ∀ z ∈ ball (0 : ℂ) 4, 1 ≤ (F z).re := fun z hz => by
    simp only [F, sub_re, ofReal_re, re z hz, A]; linarith [up z hz]
  let a := (F 0).re
  have a1 : 1 ≤ a := F1 0 m0
  have aA : a ≤ A := by
    simp only [a, F, sub_re, ofReal_re, re 0 m0]; linarith [Real.log_nonneg g0]
  have m4 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 4 * z ∈ ball (0 : ℂ) 4 := by
    simp only [mem_ball_zero_iff, norm_mul] at hz ⊢; norm_num; linarith
  have den {X : ℂ} (hX : 1 ≤ X.re) : X + conj (F 0) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  let w := fun z => (F (4 * z) - F 0) / (F (4 * z) + conj (F 0))
  have w1 : MapsTo w (ball 0 1) (ball 0 1) := by
    intro z hz
    have hX := F1 _ (m4 hz)
    have dn := norm_pos_iff.mpr (den hX)
    rw [mem_ball_zero_iff, norm_div, div_lt_one dn]
    refine lt_of_pow_lt_pow_left₀ 2 dn.le ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith [mul_pos (show 0 < (F (4 * z)).re by linarith) (show 0 < (F 0).re by linarith)]
  have w0 : w 0 = 0 := by simp [w]
  have dF : ∀ z ∈ ball (0 : ℂ) 4, HasDerivAt F (-(deriv g z / g z)) z := fun z hz =>
    (dh z hz).const_sub _
  have dw : DifferentiableOn ℂ w (ball 0 1) := by
    intro z hz
    have d : DifferentiableAt ℂ (fun z => F (4 * z)) z :=
      DifferentiableAt.comp (g := F) (f := fun z : ℂ => 4 * z) z
        (dF _ (m4 hz)).differentiableAt (by fun_prop)
    exact ((d.sub_const _).div (d.add_const _) (den (F1 _ (m4 hz)))).differentiableWithinAt
  have near : ∀ z : ℂ, ‖z‖ ≤ 15/4 → ‖F z - F 0‖ ≤ 30 * A := by
    intro z hz
    let u := z / 4
    have hu : ‖u‖ ≤ 15/16 := by simp only [u, norm_div]; norm_num; linarith
    have mu : u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have S : ‖w u‖ ≤ ‖u‖ := Complex.norm_le_norm_of_mapsTo_ball dw
      (w1.mono_right ball_subset_closedBall) w0 (by linarith)
    have e4 : 4 * u = z := by simp only [u]; ring
    have dn := den (F1 _ (m4 mu))
    have w2 : ‖w u‖ ≤ 15/16 := S.trans hu
    have wn : 1/16 ≤ ‖1 - w u‖ := by
      have := norm_sub_norm_le 1 (w u)
      rw [norm_one] at this; linarith
    have wne : 1 - w u ≠ 0 := norm_pos_iff.mp (by linarith)
    have key : F z - F 0 = 2 * a * w u / (1 - w u) := by
      have sum : F 0 + conj (F 0) = 2 * a := by rw [add_conj]; push_cast; rfl
      have eq : w u * (F z + conj (F 0)) = F z - F 0 := by
        rw [← e4]; exact div_mul_cancel₀ _ dn
      rw [eq_div_iff wne, ← sum]
      linear_combination -eq
    rw [key, norm_div, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ a)]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_iff₀ (by linarith)]
    calc 2 * a * ‖w u‖ ≤ 2 * A * (15/16) := by gcongr
      _ = 30 * A * (1/16) := by ring
      _ ≤ _ := by gcongr
  have hz4 : z ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
  have small : ∀ y ∈ closedBall z (1/4), ‖y‖ ≤ 15/4 := fun y hy => by
    have := norm_sub_norm_le y z
    rw [mem_closedBall_iff_norm] at hy
    linarith
  have C := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun z => F z - F 0) (c := z)
    (R := 1/4) (C := 30 * A) (by norm_num) (by
      refine DifferentiableOn.diffContOnCl fun y hy => ?_
      have hy' := small y (by rwa [closure_ball _ (by norm_num)] at hy)
      exact ((dF y (by rw [mem_ball_zero_iff]; linarith)).sub_const _).differentiableAt
        |>.differentiableWithinAt)
    (fun y hy => near y (small y (sphere_subset_closedBall hy)))
  rw [((dF z hz4).sub_const _).deriv, norm_neg] at C
  calc _ ≤ _ := C
    _ = _ := by simp only [A]; ring

/-- Steps 1 to 3 together: the zeros with `|a| ≤ 4` are few, and they account for the logarithmic
derivative up to `120(1 + ln 3B)` and one unit for each of them. -/
theorem localZeros {f : ℂ → ℂ} {B : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 7))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 6 → ‖f z‖ ≤ B) (f0 : 1/3 < ‖f 0‖) :
    ∃ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a‖ ≤ 4 ∧ f a = 0) ∧
      (∑ a ∈ S, (analyticOrderNatAt f a : ℝ)) * (3/10) ≤ Real.log (3 * B) ∧
      ∀ z : ℂ, ‖z‖ ≤ 3 → f z ≠ 0 →
        ‖deriv f z / f z - ∑ a ∈ S, (analyticOrderNatAt f a : ℂ) / (z - a)‖ ≤
          120 * (1 + Real.log (3 * B)) + ∑ a ∈ S, (analyticOrderNatAt f a : ℝ) := by
  have f00 : f 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have B0 : 1/3 < B := f0.trans_le (hB 0 (by simp))
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 7 := by simp
  have con : IsPreconnected (ball (0 : ℂ) 7) := (convex_ball _ _).isPreconnected
  have fin : ∀ z ∈ ball (0 : ℂ) 7, analyticOrderAt f z ≠ ⊤ := fun z hz =>
    hf.analyticOrderAt_ne_top_of_isPreconnected con m0 hz
      (by simp [(hf 0 m0).analyticOrderAt_eq_zero.mpr f00])
  have in7 {r : ℝ} (hr : r < 7) : closedBall (0 : ℂ) r ⊆ ball 0 7 := closedBall_subset_ball hr
  have F6 := finiteZeros hf con m0 f00 (isCompact_closedBall (0 : ℂ) 6) (in7 (by norm_num))
  have F4 := finiteZeros hf con m0 f00 (isCompact_closedBall (0 : ℂ) 4) (in7 (by norm_num))
  -- choose a radius without zeros
  obtain ⟨R, ⟨R1, R2⟩, hR⟩ : ∃ R ∈ Ioo (11/2 : ℝ) 6, R ∉ norm '' {z | z ∈ closedBall (0 : ℂ) 6 ∧ f z = 0} :=
    ((Ioo_infinite (by norm_num)).sdiff (F6.image norm)).nonempty
  have Rz : ∀ z : ℂ, ‖z‖ = R → f z ≠ 0 := fun z hz h0 =>
    hR ⟨z, ⟨by simpa [hz] using R2.le, h0⟩, hz⟩
  have Rp : 0 < R := by linarith
  let S := F4.toFinset
  have hS : ∀ a, a ∈ S ↔ ‖a‖ ≤ 4 ∧ f a = 0 := fun a => by simp [S]
  have SU : ↑S ⊆ ball (0 : ℂ) 7 := fun a ha => by
    have := ((hS a).mp (Finset.mem_coe.mp ha)).1
    rw [mem_ball_zero_iff]; linarith
  have S0 : ∀ a ∈ S, 0 < ‖a‖ := fun a ha => norm_pos_iff.mpr (by
    rintro rfl; exact f00 ((hS 0).mp ha).2)
  have lB : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith)
  -- Step 1: Jensen's formula
  have count : (∑ a ∈ S, (analyticOrderNatAt f a : ℝ)) * (3/10) ≤ Real.log (3 * B) := by
    have aR : |R| = R := abs_of_pos Rp
    have an : AnalyticOnNhd ℂ f (closedBall 0 |R|) := hf.mono (in7 (by rw [aR]; linarith))
    have J := AnalyticOnNhd.circleAverage_log_norm an f00
    have up : Real.circleAverage (Real.log ‖f ·‖) 0 R ≤ Real.log B := by
      refine Real.circleAverage_mono_on_of_le_circle
        ((an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) ?_
      intro x hx
      rw [aR, mem_sphere_zero_iff_norm] at hx
      exact Real.log_le_log (norm_pos_iff.mpr (Rz x hx)) (hB x (by linarith))
    have fs := (MeromorphicOn.divisor f (closedBall 0 |R|)).finiteSupport
      (isCompact_closedBall 0 |R|)
    let D := MeromorphicOn.divisor f (closedBall 0 |R|)
    have Dn : ∀ u ∈ closedBall (0 : ℂ) |R|, D u = analyticOrderNatAt f u := fun u hu => by
      have hu7 : u ∈ ball (0 : ℂ) 7 := in7 (by rw [aR]; linarith) hu
      simp only [D]
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply an hu, ← Nat.cast_analyticOrderNatAt (fin u hu7)]
      rfl
    have low : (∑ a ∈ S, (analyticOrderNatAt f a : ℝ)) * (3/10) ≤
        ∑ᶠ u, (D u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) := by
      classical
      rw [finsum_eq_sum_of_support_subset (s := fs.toFinset ∪ S) _ (by
        intro u hu
        have : D u ≠ 0 := by rintro h; simp [h] at hu
        simp only [Finset.coe_union, Finite.coe_toFinset]
        exact .inl this), Finset.sum_mul]
      refine (Finset.sum_le_sum fun a ha => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ => ?_)
      · have a4 := ((hS a).mp ha).1
        rw [Dn a (by rw [aR, mem_closedBall_zero_iff]; linarith), zero_sub, norm_neg]
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have : (11/8 : ℝ) ≤ R * ‖a‖⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (S0 a ha)]; linarith
        refine le_trans ?_ (Real.log_le_log (by norm_num) this)
        -- `ln(5.5/4) > 0.3`
        have := Real.log_le_log (Real.exp_pos (3/10)) (y := 11/8) (by
          have e := Real.exp_bound' (x := 3/10) (by norm_num) (by norm_num) (n := 4) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at e ⊢; linarith)
        rwa [Real.log_exp] at this
      · by_cases hu : u ∈ closedBall (0 : ℂ) |R|
        · rw [Dn u hu, zero_sub, norm_neg]
          push_cast
          refine mul_nonneg (Nat.cast_nonneg _) ?_
          rcases (norm_nonneg u).eq_or_lt with h | h
          · simp [← h]
          · refine Real.log_nonneg ?_
            rw [aR, mem_closedBall_zero_iff] at hu
            rw [← div_eq_mul_inv, le_div_iff₀ h]; linarith
        · have : D u = 0 := D.apply_eq_zero_of_notMem hu
          simp [this]
    have l3 : -Real.log 3 ≤ Real.log ‖f 0‖ := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by rw [← one_div]; exact f0.le)
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  refine ⟨S, hS, count, fun z hz fz => ?_⟩
  -- Step 2: divide by the zeros
  obtain ⟨h, dh, eq, nz⟩ := divide isOpen_ball hf fin S SU
  let m := analyticOrderNatAt f
  let g := fun z => h z / f 0 * ∏ a ∈ S, (((R : ℂ) ^ 2 - conj a * z) / R) ^ m a
  have R0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr Rp.ne'
  have dg : DifferentiableOn ℂ g (ball 0 7) := by
    intro z hz
    have := (dh z hz).differentiableAt
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have facNe {a z : ℂ} (ha : a ∈ S) (hz : ‖z‖ ≤ 4) : (R : ℂ) ^ 2 - conj a * z ≠ 0 := fun k => by
    have e : (R : ℂ) ^ 2 = conj a * z := sub_eq_zero.mp k
    have := congrArg norm e
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Rp.le, norm_conj] at this
    have := mul_le_mul ((hS a).mp ha).1 hz (norm_nonneg _) (by norm_num)
    nlinarith
  have hNe {z : ℂ} (hz : ‖z‖ ≤ 4) : h z ≠ 0 := by
    by_cases k : f z = 0
    · exact nz z ((hS z).mpr ⟨hz, k⟩)
    · rw [eq z (by rw [mem_ball_zero_iff]; linarith)] at k
      exact right_ne_zero_of_mul k
  have gNe : ∀ z ∈ ball (0 : ℂ) 4, g z ≠ 0 := by
    intro z hz
    have hz : ‖z‖ ≤ 4 := (mem_ball_zero_iff.mp hz).le
    exact mul_ne_zero (div_ne_zero (hNe hz) f00) (Finset.prod_ne_zero_iff.mpr fun a ha =>
      pow_ne_zero _ (div_ne_zero (facNe ha hz) R0))
  -- on the circle the factors have the absolute value one
  have circ : ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ 3 * B := by
    intro z hz
    have hz7 : z ∈ ball (0 : ℂ) 7 := by rw [mem_ball_zero_iff]; linarith
    have e : ‖∏ a ∈ S, (((R : ℂ) ^ 2 - conj a * z) / R) ^ m a‖ = ‖∏ a ∈ S, (z - a) ^ m a‖ := by
      rw [norm_prod, norm_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [norm_pow, norm_pow]
      congr 1
      have : (R : ℂ) ^ 2 - conj a * z = z * conj (z - a) := by
        rw [map_sub, mul_sub, mul_conj, normSq_eq_norm_sq, hz]; push_cast; ring
      rw [this, norm_div, norm_mul, norm_conj, hz, norm_real, Real.norm_of_nonneg Rp.le]
      field_simp
    have : ‖g z‖ = ‖f z‖ / ‖f 0‖ := by
      rw [norm_mul, e, eq z hz7, norm_mul, norm_div]; simp only [m]; ring
    rw [this, div_le_iff₀ (norm_pos_iff.mpr f00)]
    have := hB z (by linarith)
    nlinarith
  have disc : ∀ z ∈ ball (0 : ℂ) 4, ‖g z‖ ≤ 3 * B := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R) isBounded_ball
      ((dg.mono ?_).diffContOnCl) (fun y hy => circ y ?_) (subset_closure ?_)
    · rw [closure_ball _ Rp.ne']; exact in7 (by linarith)
    · rw [frontier_ball _ Rp.ne'] at hy; simpa using hy
    · exact ball_subset_ball (by linarith) hz
  have g0 : 1 ≤ ‖g 0‖ := by
    have e : ‖g 0‖ = ∏ a ∈ S, (R / ‖a‖) ^ m a := by
      have p : (∏ a ∈ S, ‖a‖ ^ m a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
        pow_ne_zero _ (S0 a ha).ne'
      have f1 : ‖f 0‖ = (∏ a ∈ S, ‖a‖ ^ m a) * ‖h 0‖ := by
        rw [eq 0 m0, norm_mul, norm_prod]; simp [m]
      have h1 : ‖h 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hNe (by simp))
      simp only [g, norm_mul, norm_div, norm_prod, mul_zero, sub_zero, norm_pow, div_pow,
        Finset.prod_div_distrib, f1, norm_real, Real.norm_of_nonneg Rp.le]
      have q : (∏ a ∈ S, R ^ m a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
        pow_ne_zero _ Rp.ne'
      have q2 : (∏ a ∈ S, (R ^ 2) ^ m a) = (∏ a ∈ S, R ^ m a) * ∏ a ∈ S, R ^ m a := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => by rw [← mul_pow, sq]
      rw [q2]; field_simp
    rw [e]
    refine Finset.one_le_prod₀ fun a ha => one_le_pow₀ ?_
    rw [one_le_div (S0 a ha)]
    linarith [((hS a).mp ha).1]
  have G := logBound lB (dg.mono (ball_subset_ball (by norm_num))) gNe (fun z hz =>
    Real.log_le_log (norm_pos_iff.mpr (gNe z hz)) (disc z hz)) g0 (z := z) (by linarith)
  -- the logarithmic derivatives of the factors
  have hz7 : z ∈ ball (0 : ℂ) 7 := by rw [mem_ball_zero_iff]; linarith
  have za : ∀ a ∈ S, z - a ≠ 0 := fun a ha k => fz (by
    rw [sub_eq_zero.mp k]; exact ((hS a).mp ha).2)
  have hz4 : h z ≠ 0 := hNe (by linarith)
  have dhz := (dh z hz7).differentiableAt
  have ldf : deriv f z / f z = ∑ a ∈ S, (m a : ℂ) / (z - a) + logDeriv h z := by
    have e : f =ᶠ[𝓝 z] fun z => (∏ a ∈ S, (z - a) ^ m a) * h z := by
      filter_upwards [isOpen_ball.mem_nhds hz7] with y hy using eq y hy
    rw [e.deriv_eq, e.eq_of_nhds, ← logDeriv_apply (fun z => (∏ a ∈ S, (z - a) ^ m a) * h z),
      logDeriv_fun_mul (f := fun z => ∏ a ∈ S, (z - a) ^ m a) (g := h) z
        (Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (za a ha)) hz4
        (by fun_prop) dhz, logDeriv_fun_prod (f := fun a z => (z - a) ^ m a)
        (fun a ha => pow_ne_zero _ (za a ha)) (fun a _ => by fun_prop)]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have d : HasDerivAt (fun z => (z - a) ^ m a) _ z := ((hasDerivAt_id z).sub_const a).pow (m a)
    rw [logDeriv_apply, d.deriv]
    have := za a ha
    rcases Nat.eq_zero_or_pos (m a) with k | k
    · simp [k]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
      simp only [hn, id, Nat.succ_sub_one, pow_succ]; field_simp
  have ldg : deriv g z / g z = logDeriv h z - ∑ a ∈ S, (m a : ℂ) * conj a / (R ^ 2 - conj a * z) := by
    have fne : ∀ a ∈ S, (((R : ℂ) ^ 2 - conj a * z) / R) ≠ 0 := fun a ha =>
      div_ne_zero (facNe ha (by linarith)) R0
    rw [← logDeriv_apply]
    simp only [g]
    rw [logDeriv_fun_mul (f := fun z => h z / f 0)
        (g := fun z => ∏ a ∈ S, (((R : ℂ) ^ 2 - conj a * z) / R) ^ m a) z
        (div_ne_zero hz4 f00) (Finset.prod_ne_zero_iff.mpr fun a ha =>
        pow_ne_zero _ (fne a ha)) (dhz.div_const _) (by fun_prop),
      logDeriv_fun_prod (f := fun a z => (((R : ℂ) ^ 2 - conj a * z) / R) ^ m a) (fun a ha => pow_ne_zero _ (fne a ha)) (fun a _ => by fun_prop),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [logDeriv_apply, logDeriv_apply, deriv_div_const]; field_simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      have d : HasDerivAt (fun z => (((R : ℂ) ^ 2 - conj a * z) / R) ^ m a) _ z :=
        (((((hasDerivAt_id z).const_mul (conj a)).const_sub ((R : ℂ) ^ 2)).div_const (R : ℂ))).pow (m a)
      rw [logDeriv_apply, d.deriv]
      have := fne a ha
      have := facNe ha (show ‖z‖ ≤ 4 by linarith)
      rcases Nat.eq_zero_or_pos (m a) with k | k
      · simp [k]
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
        simp only [hn, id, Nat.succ_sub_one, pow_succ]; field_simp
  have last : ‖∑ a ∈ S, (m a : ℂ) * conj a / (R ^ 2 - conj a * z)‖ ≤ ∑ a ∈ S, (m a : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    have a4 := ((hS a).mp ha).1
    have b : 18 ≤ ‖(R : ℂ) ^ 2 - conj a * z‖ := by
      have := norm_sub_norm_le ((R : ℂ) ^ 2) (conj a * z)
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Rp.le, norm_conj] at this
      have := mul_le_mul a4 hz (norm_nonneg _) (by norm_num)
      nlinarith
    rw [norm_div, norm_mul, norm_conj, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have fin' : deriv f z / f z - ∑ a ∈ S, (m a : ℂ) / (z - a) =
      deriv g z / g z + ∑ a ∈ S, (m a : ℂ) * conj a / (R ^ 2 - conj a * z) := by
    rw [ldf, ldg]; ring
  change ‖deriv f z / f z - ∑ a ∈ S, (m a : ℂ) / (z - a)‖ ≤ _
  rw [fin']
  exact (norm_add_le _ _).trans (add_le_add G last)

end Arche.Lessons.ExplicitFormula.LocalZeros
