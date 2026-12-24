import Mathlib
import Arche.Lessons.ExplicitFormula.Continuation
import Arche.Lessons.ExplicitFormula.LocalZeros

/-! nt.explicit.zeros.proof. Steps 1 to 3 are in LocalZeros.lean; here are the application to
`f(z) = ζ(2+iT+z)`, Step 4 and Step 5. -/

open Set Filter Complex Metric
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Zeros
open Symmetry
local notation "ζ" => riemannZeta
local notation "γ₀" => Real.eulerMascheroniConstant

/-- The zeros with `0 < Re ρ < 1`. -/
def strip : Set ℂ := {ρ | ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The order of a zero, which says how often it is counted. -/
def ord (ρ : ℂ) : ℕ := analyticOrderNatAt ζ ρ

lemma boxFinite (H : ℝ) : {ρ | ρ ∈ strip ∧ |ρ.im| ≤ H}.Finite := by
  have h1 : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  refine (LocalZeros.finiteZeros h1 isPreconnected_univ (mem_univ 1) (by simp)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm (isCompact_Icc (a := -H) (b := H)))
    (subset_univ _)).subset ?_
  rintro ρ ⟨⟨h, a, b⟩, c⟩
  refine ⟨mem_reProdIm.mpr ⟨⟨a.le, b.le⟩, abs_le.mp c⟩, ?_⟩
  have r1 : ρ ≠ 1 := by rintro rfl; simp at b
  rw [riemannZeta_eq_inv_sub_mul r1, mul_eq_zero, or_iff_right (inv_ne_zero (sub_ne_zero.mpr r1))]
    at h
  exact h

lemma nearFinite (T : ℝ) : {ρ | ρ ∈ strip ∧ |ρ.im - T| ≤ 1}.Finite :=
  (boxFinite (|T| + 1)).subset fun ρ h => ⟨h.1, by
    have := abs_sub_abs_le_abs_sub ρ.im T; linarith [h.2]⟩

/-- The zeros with `|γ| ≤ H`. -/
def box (H : ℝ) : Finset ℂ := (boxFinite H).toFinset
/-- The zeros with `|γ - T| ≤ 1`. -/
def near (T : ℝ) : Finset ℂ := (nearFinite T).toFinset

lemma memBox {H : ℝ} {ρ : ℂ} : ρ ∈ box H ↔ ρ ∈ strip ∧ |ρ.im| ≤ H := by simp [box]
lemma memNear {T : ℝ} {ρ : ℂ} : ρ ∈ near T ↔ ρ ∈ strip ∧ |ρ.im - T| ≤ 1 := by simp [near]

/-- `|ζ(2+iT)| ≥ 2 - π²/6 > 1/3`. -/
lemma centre (T : ℝ) : 1/3 < ‖ζ (2 + T * I)‖ := by
  let s : ℂ := 2 + T * I
  have sr : s.re = 2 := by simp [s]
  have e := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by rw [sr]; norm_num)
  have n (k : ℕ) : ‖1 / ((k : ℂ) + 1) ^ s‖ = 1 / ((k : ℝ) + 1) ^ 2 := by
    have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, this, norm_natCast_cpow_of_pos (by omega), sr]
    push_cast; norm_cast
  have H : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
    simpa using this
  have S : Summable fun k : ℕ => ‖1 / ((k : ℂ) + 1) ^ s‖ := by simp_rw [n]; exact H.summable
  have S1 := S.of_norm
  rw [S1.tsum_eq_zero_add] at e
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℂ, q = fun k => 1 / (((k + 1 : ℕ) : ℂ) + 1) ^ s := ⟨_, rfl⟩
  have nq (k : ℕ) : ‖q k‖ = 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by rw [hq]; exact n (k + 1)
  have Sq := (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) 1).mpr H.summable
  have t : ‖∑' k : ℕ, q k‖ ≤ π ^ 2 / 6 - 1 := by
    have hs : HasSum (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) (π ^ 2 / 6 - 1) := by
      have := (hasSum_nat_add_iff' (f := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) 1).mpr H
      simpa using this
    exact tsum_of_norm_bounded hs fun k => (nq k).le
  have one : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [one, ← hq] at e
  have tri : (1 : ℝ) - ‖∑' k : ℕ, q k‖ ≤ ‖ζ s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-∑' k : ℕ, q k)
    rwa [sub_neg_eq_add, ← e, norm_one, norm_neg] at this
  have : π ^ 2 < 9.87 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  change _ < ‖ζ s‖
  linarith

/-- Steps 1 to 4 for `|T| ≥ 8`. -/
lemma high : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 8 ≤ |T| →
    (∑ ρ ∈ near T, (ord ρ : ℝ)) ≤ C * Real.log |T| ∧
    ∀ s : ℂ, s.im = T → ζ s ≠ 0 → -1 ≤ s.re → s.re ≤ 3 →
      ‖deriv ζ s / ζ s - ∑ ρ ∈ near T, (ord ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log |T| := by
  classical
  obtain ⟨C, C0, hC⟩ := Growth.growth
  let D := C * 2 ^ 6
  have D0 : 0 < D := by positivity
  let K := |Real.log (3 * D)| + 6
  have K6 : 6 ≤ K := by simp only [K]; linarith [abs_nonneg (Real.log (3 * D))]
  refine ⟨120 * (1 + K) + 2 * (10/3 * K), by positivity, fun T hT => ?_⟩
  have T0 : 0 < |T| := by linarith
  have L1 : 1 ≤ Real.log |T| := by
    rw [Real.le_log_iff_exp_le T0]
    linarith [Real.exp_one_lt_d9]
  let c : ℂ := 2 + T * I
  have ci : c.im = T := by simp [c]
  have cr : c.re = 2 := by simp [c]
  let f := fun z => ζ (c + z)
  have high {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) : |T| - r ≤ |(c + z).im| ∧ |(c + z).im| ≤ |T| + r := by
    have a := (abs_im_le_norm z).trans hz
    rw [add_im, ci]
    have := abs_add_le T z.im
    have := abs_sub_abs_le_abs_sub T (-z.im)
    rw [abs_neg, sub_neg_eq_add] at this
    constructor <;> linarith
  have n1 {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 8) : c + z ≠ 1 := fun k => by
    have := (high hz).1
    rw [k] at this; simp at this; linarith
  have an {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 8) : AnalyticAt ℂ f z :=
    AnalyticAt.comp (g := ζ) (f := fun z => c + z) (zAnalytic (n1 hz hr)) (by fun_prop)
  obtain ⟨S, hS, count, main⟩ := LocalZeros.localZeros (f := f) (B := D * |T| ^ 6)
    (fun z hz => an (mem_ball_zero_iff.mp hz).le (by norm_num))
    (fun z hz => by
      have a := (abs_re_le_norm z).trans hz
      obtain ⟨b1, b2⟩ := high hz
      obtain ⟨a1, a2⟩ := abs_le.mp a
      refine (hC (c + z) (by rw [add_re, cr]; linarith) (by rw [add_re, cr]; linarith)
        (by linarith)).trans ?_
      calc _ ≤ C * (2 * |T|) ^ 6 := by gcongr; linarith
        _ = _ := by simp only [D]; ring)
    (by simpa [f, c] using centre T)
  have lg : Real.log (3 * (D * |T| ^ 6)) ≤ K * Real.log |T| := by
    rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := le_abs_self (Real.log (3 * D))
    have := mul_le_mul_of_nonneg_left L1 (abs_nonneg (Real.log (3 * D)))
    simp only [K]; push_cast; linarith
  have oE {a : ℂ} (ha : ‖a‖ ≤ 4) : analyticOrderNatAt f a = ord (c + a) := by
    unfold ord analyticOrderNatAt
    congr 1
    exact analyticOrderAt_comp_of_deriv_ne_zero (f := ζ) (g := fun z => c + z) (by fun_prop)
      (by simp)
  -- the zeros `ρ = 2 + iT + a`
  let S' := S.image fun a => c + a
  have inj : ∀ x ∈ S, ∀ y ∈ S, c + x = c + y → x = y := fun x _ y _ h => add_left_cancel h
  have mS' {ρ : ℂ} : ρ ∈ S' ↔ ‖ρ - c‖ ≤ 4 ∧ ζ ρ = 0 := by
    simp only [S', Finset.mem_image, hS, f]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨by simpa using h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨ρ - c, ⟨h1, by simpa using h2⟩, by ring⟩
  have sum1 : ∑ a ∈ S, (analyticOrderNatAt f a : ℝ) = ∑ ρ ∈ S', (ord ρ : ℝ) := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl fun a ha => by rw [oE ((hS a).mp ha).1]
  have sub : near T ⊆ S' := by
    intro ρ hρ
    obtain ⟨⟨h, h0, h1⟩, h2⟩ := memNear.mp hρ
    refine mS'.mpr ⟨?_, h⟩
    have : ‖ρ - c‖ ≤ |(ρ - c).re| + |(ρ - c).im| := norm_le_abs_re_add_abs_im _
    rw [sub_re, sub_im, cr, ci] at this
    have : |ρ.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  -- none of them is real, so all lie in the strip
  have inS {ρ : ℂ} (h : ρ ∈ S') : ρ ∈ strip := by
    obtain ⟨h1, h2⟩ := mS'.mp h
    have hi := (high h1).1
    rw [add_sub_cancel] at hi
    have im0 : ρ.im ≠ 0 := by rintro k; rw [k] at hi; simp at hi; linarith
    rcases zeros (by rintro rfl; simp at im0) h2 with ⟨n, hn⟩ | hn
    · exact absurd (by rw [hn]; simp) im0
    · exact ⟨h2, hn⟩
  have total : ∑ ρ ∈ S', (ord ρ : ℝ) ≤ 10/3 * K * Real.log |T| := by
    rw [sum1] at count; linarith
  have few : (∑ ρ ∈ near T, (ord ρ : ℝ)) ≤ 10/3 * K * Real.log |T| :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _).trans total
  refine ⟨few.trans ?_, fun s hs h0 r1 r2 => ?_⟩
  · gcongr; linarith
  have hz : ‖s - c‖ ≤ 3 := by
    have e : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [cr]
      · simp [ci, hs]
    rw [e, norm_real]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have M := main (s - c) hz (by simpa [f] using h0)
  have df : deriv f (s - c) = deriv ζ s := by
    simp only [f]; rw [deriv_comp_const_add]; simp
  have fs : f (s - c) = ζ s := by simp [f]
  have sum2 : ∑ a ∈ S, (analyticOrderNatAt f a : ℂ) / (s - c - a) =
      ∑ ρ ∈ S', (ord ρ : ℂ) / (s - ρ) := by
    rw [Finset.sum_image inj]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [oE ((hS a).mp ha).1, sub_sub]
  rw [df, fs, sum2, sum1] at M
  have rest : ‖∑ ρ ∈ S' \ near T, (ord ρ : ℂ) / (s - ρ)‖ ≤ ∑ ρ ∈ S', (ord ρ : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ρ hρ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _))
    obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hρ
    have far : 1 < |ρ.im - T| := not_le.mp fun k => b (memNear.mpr ⟨inS a, k⟩)
    have : 1 ≤ ‖s - ρ‖ := by
      have := abs_im_le_norm (s - ρ)
      rw [sub_im, hs, abs_sub_comm] at this
      linarith
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (Nat.cast_nonneg _) this
  have e : deriv ζ s / ζ s - ∑ ρ ∈ near T, (ord ρ : ℂ) / (s - ρ) =
      (deriv ζ s / ζ s - ∑ ρ ∈ S', (ord ρ : ℂ) / (s - ρ)) +
        ∑ ρ ∈ S' \ near T, (ord ρ : ℂ) / (s - ρ) := by
    rw [← Finset.sum_sdiff sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add M rest).trans ?_)
  nlinarith

/-- The cotangent is bounded at a distance from its poles: period, compactness and the decay of
one of the two exponentials. -/
lemma cotBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, (∀ k : ℤ, 1/4 ≤ ‖s - 2 * k‖) →
    ‖cos (π * s / 2) / sin (π * s / 2)‖ ≤ M := by
  let K : Set ℂ := (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) \ ball 0 (1/4)
  have cK : IsCompact K := (IsCompact.reProdIm isCompact_Icc isCompact_Icc).diff isOpen_ball
  have nz : ∀ s ∈ K, sin (π * s / 2) ≠ 0 := by
    rintro s ⟨h1, h2⟩ h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have e : s = 2 * k := by
      have := piC
      field_simp at hk
      linear_combination hk
    have r : s.re = 2 * k := by rw [e]; simp
    have h1 := (mem_reProdIm.mp h1).1
    rw [r] at h1
    have a : -1 < k := by
      have : (-1 : ℝ) < k := by linarith [h1.1]
      exact_mod_cast this
    have b : k < 1 := by
      have : (k : ℝ) < 1 := by linarith [h1.2]
      exact_mod_cast this
    have : k = 0 := by omega
    exact h2 (by rw [e, this]; simp)
  obtain ⟨M, hM⟩ := cK.exists_bound_of_continuousOn
    (f := fun s : ℂ => cos (π * s / 2) / sin (π * s / 2)) (fun s hs =>
      ContinuousAt.continuousWithinAt (by have := nz s hs; fun_prop (disch := assumption)))
  refine ⟨max M 3, by positivity, fun s hs => ?_⟩
  let k := round (s.re / 2)
  let w := s - 2 * k
  have per : cos (π * s / 2) / sin (π * s / 2) = cos (π * w / 2) / sin (π * w / 2) := by
    rw [show π * w / 2 = π * s / 2 - k * π by simp only [w]; ring, Complex.sin_sub, Complex.cos_sub,
      Complex.sin_int_mul_pi, mul_zero, mul_zero, sub_zero, add_zero, mul_div_mul_right _ _ ?_]
    intro h
    have := sin_sq_add_cos_sq (k * π : ℂ)
    rw [h, Complex.sin_int_mul_pi] at this
    norm_num at this
  have wr : |w.re| ≤ 1 := by
    have := abs_sub_round (s.re / 2)
    have e : w.re = 2 * (s.re / 2 - round (s.re / 2)) := by simp [w, k]; ring
    rw [e, abs_mul, abs_two]; linarith
  rw [per]
  by_cases hi : |w.im| ≤ 1
  · refine (hM w ⟨mem_reProdIm.mpr ⟨abs_le.mp wr, abs_le.mp hi⟩, ?_⟩).trans (le_max_left _ _)
    rw [mem_ball_zero_iff, not_lt]; exact hs k
  · refine le_trans ?_ (le_max_right _ _)
    have key : ∀ u : ℂ, 1 ≤ |u.im| → ‖cos u / sin u‖ ≤ 3 := by
      intro u hu
      have big : ∀ p q : ℂ, 2 * ‖q‖ ≤ ‖p‖ → ‖p + q‖ ≤ 3 * ‖p - q‖ := fun p q h => by
        have := norm_add_le p q
        have := norm_sub_norm_le p q
        linarith
      have n1 : ‖exp (u * I)‖ = Real.exp (-u.im) := by rw [norm_exp]; simp
      have n2 : ‖exp (-u * I)‖ = Real.exp u.im := by rw [norm_exp]; simp
      have ex : ∀ t : ℝ, 1 ≤ t → 2 * Real.exp (-t) ≤ Real.exp t := fun t ht => by
        have h1 := Real.add_one_le_exp t
        have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have pq : ‖exp (u * I) + exp (-u * I)‖ ≤ 3 * ‖exp (-u * I) - exp (u * I)‖ := by
        rcases le_abs.mp hu with h | h
        · rw [add_comm]
          exact big _ _ (by rw [n1, n2]; exact ex _ h)
        · rw [norm_sub_rev]
          exact big _ _ (by rw [n1, n2]; simpa using ex _ h)
      by_cases s0 : sin u = 0
      · simp [s0]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr s0), Complex.cos, Complex.sin, norm_div,
        norm_div, norm_mul, norm_I, mul_one]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; linarith
    refine key _ ?_
    have : (π * w / 2).im = π / 2 * w.im := by
      rw [show π * w / 2 = ((π / 2 : ℝ) : ℂ) * w by push_cast; ring, im_ofReal_mul]
    rw [this, abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]

/-- `∑ |w/(n(n+w))| ≤ 3 + ln|w|` for `Re w ≥ 2`. -/
lemma gammaBound {w : ℂ} (hw : 2 ≤ w.re) :
    ‖deriv Complex.Gamma w / Complex.Gamma w‖ ≤ γ₀ + 4 + Real.log ‖w‖ := by
  have ww : 2 ≤ ‖w‖ := hw.trans (re_le_norm w)
  have np : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
    rw [h] at hw; simp at hw; linarith [n.cast_nonneg (α := ℝ)]
  have H := (GammaProduct.logSeries np).tendsto_sum_nat
  let t := fun i : ℕ => w / (((i : ℂ) + 1) * ((i : ℂ) + 1 + w))
  let N := ⌊‖w‖⌋₊
  have N1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have Nw : (N : ℝ) ≤ ‖w‖ := Nat.floor_le (norm_nonneg _)
  have wN : ‖w‖ < N + 1 := Nat.lt_floor_add_one _
  have i1 (i : ℕ) : ‖(i : ℂ) + 1‖ = i + 1 := by exact_mod_cast Complex.norm_natCast (i + 1)
  have t1 (i : ℕ) : ‖t i‖ ≤ 1 / ((i : ℝ) + 1) := by
    have a : ‖w‖ ≤ ‖(i : ℂ) + 1 + w‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp
      nlinarith [i.cast_nonneg (α := ℝ)]
    simp only [t]
    have b : 0 < ‖(i : ℂ) + 1 + w‖ := by linarith
    rw [norm_div, norm_mul, i1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < i + 1 := by positivity
    nlinarith
  have t2 (i : ℕ) : ‖t i‖ ≤ ‖w‖ / ((i : ℝ) + 1) ^ 2 := by
    have a : (i : ℝ) + 1 ≤ ‖(i : ℂ) + 1 + w‖ := by
      have := re_le_norm ((i : ℂ) + 1 + w)
      simp at this; linarith
    simp only [t]
    rw [norm_div, norm_mul, i1, sq]
    gcongr
  have head : ∑ i ∈ Finset.range N, ‖t i‖ ≤ 1 + Real.log ‖w‖ := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    have e : ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) = ((∑ i ∈ Finset.Icc 1 N, (i : ℚ)⁻¹ : ℚ) : ℝ) := by
      rw [← harmonic_eq_sum_Icc, harmonic]; push_cast; simp
    refine (Finset.sum_le_sum fun i _ => t1 i).trans ?_
    rw [e]
    exact h.trans (by gcongr)
  have tail (M : ℕ) (hM : N ≤ M) : ∑ i ∈ Finset.range M, ‖t i‖ ≤
      1 + Real.log ‖w‖ + ‖w‖ * (1 / N - 1 / M) := by
    induction M, hM using Nat.le_induction with
    | base => simpa using head
    | succ M hM ih =>
      have M0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have s : ‖w‖ / ((M : ℝ) + 1) ^ 2 ≤ ‖w‖ * (1 / M - 1 / (M + 1)) := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [div_sub_div _ _ M0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [Finset.sum_range_succ]
      push_cast
      linarith [t2 M]
  have part (M : ℕ) (hM : N ≤ M) : ‖∑ i ∈ Finset.range M, t i‖ ≤ 3 + Real.log ‖w‖ := by
    refine (norm_sum_le _ _).trans ((tail M hM).trans ?_)
    have a : ‖w‖ * (1 / N - 1 / M) ≤ 2 := by
      have : 0 ≤ ‖w‖ * (1 / (M : ℝ)) := by positivity
      have : ‖w‖ * (1 / N) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
      linarith [mul_sub ‖w‖ (1 / (N : ℝ)) (1 / M)]
    linarith
  have lim := le_of_tendsto H.norm (eventually_atTop.mpr ⟨N, part⟩)
  have e : deriv Complex.Gamma w / Complex.Gamma w =
      (deriv Complex.Gamma w / Complex.Gamma w + γ₀ + 1 / w) - γ₀ - 1 / w := by ring
  rw [e]
  have g : ‖(γ₀ : ℂ)‖ = γ₀ := by
    rw [norm_real, Real.norm_of_nonneg]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have w' : ‖1 / w‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (by linarith)]; linarith
  have := norm_sub_le (deriv Complex.Gamma w / Complex.Gamma w + γ₀ + 1 / w - γ₀) (1 / w)
  have := norm_sub_le (deriv Complex.Gamma w / Complex.Gamma w + γ₀ + 1 / w) (γ₀ : ℂ)
  rw [g] at this
  linarith

/-- For `Re w ≥ 2` the logarithmic derivative is at most `∑ Λ(n)/n²`. -/
lemma rightBound {w : ℂ} (hw : 2 ≤ w.re) :
    ‖deriv ζ w / ζ w‖ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
  have C := (AnalyticPrimes.Zeta.certificate (s := w) (by linarith)).2.2.2.2.2
  have C2 := (AnalyticPrimes.Zeta.certificate (s := 2) (by norm_num)).2.2.2.2.2
  have S : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
    refine (C2.1.norm).congr fun n => ?_
    rw [norm_div, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    congr 1
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, norm_pow, Complex.norm_natCast]
  have b (n : ℕ) : ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ w‖ ≤
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [norm_natCast_cpow_of_pos hn]
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by push_cast; exact hw)
  rw [← norm_neg, ← neg_div, C.2]
  exact tsum_of_norm_bounded S.hasSum b

/-- Step 5: part (c). -/
lemma leftBound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ -1 →
    (∀ n : ℕ, 1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖) →
    ‖deriv ζ s / ζ s‖ ≤ C * Real.log (2 * ‖s‖) := by
  obtain ⟨M, M0, hM⟩ := cotBound
  let K := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  have K0 : 0 ≤ K := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  let B := |Real.log (2 * π)| + π / 2 * M + γ₀ + 4 + K
  have g0 : 0 < γ₀ := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have B0 : 0 ≤ B := by simp only [B]; positivity
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨B / Real.log 2 + 1, by positivity, fun s hs hd => ?_⟩
  have s1 : 1 ≤ ‖s‖ := by
    have := (abs_le.mp (abs_re_le_norm s)).1; linarith
  have dist (k : ℤ) : 1/4 ≤ ‖s - 2 * k‖ := by
    rcases lt_or_ge k 0 with h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
      have : k = -((n : ℤ) + 1) := by omega
      have e : (2 * k : ℂ) = -(2 * ((n : ℂ) + 1)) := by rw [this]; push_cast; ring
      rw [e]; exact hd n
    · have r := (abs_le.mp (abs_re_le_norm (s - 2 * k))).1
      have : (s - 2 * k).re = s.re - 2 * k := by simp
      rw [this] at r
      have : (0 : ℝ) ≤ k := by exact_mod_cast h
      linarith
  have h0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have sn : sin (π * s / 2) ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have e : s - 2 * k = 0 := by
      have := piC
      field_simp at hk
      linear_combination hk
    have := dist k
    rw [e] at this; norm_num at this
  have wr : 2 ≤ (1 - s).re := by rw [sub_re, one_re]; linarith
  have w1 : 1 - s ≠ 1 := by simpa using h0
  rw [Continuation.logDerivative h0 (left (by linarith)) sn (right (by linarith) w1)]
  have wn : Real.log ‖1 - s‖ ≤ Real.log (2 * ‖s‖) := by
    refine Real.log_le_log ?_ ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
    linarith [re_le_norm (1 - s)]
  have ls : Real.log 2 ≤ Real.log (2 * ‖s‖) := Real.log_le_log two_pos (by linarith)
  have cM : ‖(π / 2 : ℂ) * (cos (π * s / 2) / sin (π * s / 2))‖ ≤ π / 2 * M := by
    rw [norm_mul]
    have : ‖(π / 2 : ℂ)‖ = π / 2 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]; gcongr; exact hM s dist
  have tot : ‖(Real.log (2 * π) : ℂ) + π / 2 * (cos (π * s / 2) / sin (π * s / 2)) -
      deriv Complex.Gamma (1 - s) / Complex.Gamma (1 - s) - deriv ζ (1 - s) / ζ (1 - s)‖ ≤
      B + Real.log (2 * ‖s‖) := by
    refine (norm_sub_le _ _).trans ?_
    have a1 := norm_sub_le ((Real.log (2 * π) : ℂ) + π / 2 * (cos (π * s / 2) / sin (π * s / 2)))
      (deriv Complex.Gamma (1 - s) / Complex.Gamma (1 - s))
    have a2 := norm_add_le (Real.log (2 * π) : ℂ) (π / 2 * (cos (π * s / 2) / sin (π * s / 2)))
    rw [norm_real, Real.norm_eq_abs] at a2
    have a3 := gammaBound wr
    have a4 := rightBound wr
    simp only [B, K]
    linarith
  refine tot.trans ?_
  have : B ≤ B / Real.log 2 * Real.log (2 * ‖s‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    gcongr
  linarith

/-- nt.explicit.zeros.proof. The zeros are listed as different points `ρ`, each with the weight
`ord ρ`, its order. -/
theorem zerosControl : ∃ C : ℝ, 0 < C ∧
    (∀ T : ℝ, (∑ ρ ∈ near T, (ord ρ : ℝ)) ≤ C * Real.log (|T| + 2)) ∧
    (∀ s : ℂ, ζ s ≠ 0 → -1 ≤ s.re → s.re ≤ 3 → 8 ≤ |s.im| →
      ‖deriv ζ s / ζ s - ∑ ρ ∈ near s.im, (ord ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log |s.im|) ∧
    ∀ s : ℂ, s.re ≤ -1 → (∀ n : ℕ, 1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖) →
      ‖deriv ζ s / ζ s‖ ≤ C * Real.log (2 * ‖s‖) := by
  obtain ⟨A, A0, hA⟩ := high
  obtain ⟨B, B0, hB⟩ := leftBound
  let K := ∑ ρ ∈ box 9, (ord ρ : ℝ)
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨A + B + K / Real.log 2, by positivity, fun T => ?_, fun s h0 r1 r2 hi => ?_,
    fun s hs hd => ?_⟩
  · have pos : Real.log 2 ≤ Real.log (|T| + 2) :=
      Real.log_le_log two_pos (by linarith [abs_nonneg T])
    by_cases h : 8 ≤ |T|
    · refine ((hA T h).1).trans ?_
      have : Real.log |T| ≤ Real.log (|T| + 2) := Real.log_le_log (by linarith) (by linarith)
      calc _ ≤ A * Real.log (|T| + 2) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [show 0 ≤ K / Real.log 2 by positivity]) (by linarith)
    · have sub : near T ⊆ box 9 := fun ρ hρ => by
        obtain ⟨a, b⟩ := memNear.mp hρ
        have := abs_sub_abs_le_abs_sub ρ.im T
        exact memBox.mpr ⟨a, by linarith⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _).trans ?_
      calc K = K / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ K / Real.log 2 * Real.log (|T| + 2) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · refine ((hA s.im hi).2 s rfl h0 r1 r2).trans ?_
    have : 0 ≤ Real.log |s.im| := Real.log_nonneg (by linarith)
    gcongr; linarith [show 0 ≤ K / Real.log 2 by positivity]
  · refine (hB s hs hd).trans ?_
    have s1 : 1 ≤ ‖s‖ := by have := (abs_le.mp (abs_re_le_norm s)).1; linarith
    have : 0 ≤ Real.log (2 * ‖s‖) := Real.log_nonneg (by linarith)
    gcongr; linarith [show 0 ≤ K / Real.log 2 by positivity]

end Arche.Lessons.ExplicitFormula.Zeros
