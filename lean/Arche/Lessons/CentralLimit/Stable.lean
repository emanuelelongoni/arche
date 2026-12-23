import Mathlib
import Arche.Lessons.LimitTheorems.Levy
import Arche.Lessons.CentralLimit.PowerTail
import Arche.Lessons.CentralLimit.StableLaws

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.Stable

open Arche.Lessons.LimitTheorems
open Arche.Lessons.CentralLimit.PowerTail
open scoped Real NNReal

/-- The mean of `cos (tX)`. -/
def φ (ρ : Measure ℝ) (t : ℝ) := ∫ x, Real.cos (t*x) ∂ρ

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

lemma cosInt (t : ℝ) : Integrable (fun x => Real.cos (t*x)) ρ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => Real.abs_cos_le_one _)

/-- The characteristic function of a symmetric law is real. -/
lemma real (sym : ρ.map (fun x => -x) = ρ) (t : ℝ) : charFun ρ t = (φ ρ t : ℂ) := by
  have is : Integrable (fun x => Real.sin (t*x)) ρ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => Real.abs_sin_le_one _)
  have zero : (∫ x, Real.sin (t*x) ∂ρ) = 0 := by
    have h : (∫ x, Real.sin (t*x) ∂ρ) = ∫ x, Real.sin (t * -x) ∂ρ := by
      conv_lhs => rw [← sym]
      rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  have e (x : ℝ) : Complex.exp (t*x*Complex.I) =
      ((Real.cos (t*x) : ℝ) : ℂ) + ((Real.sin (t*x) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I]; push_cast; rfl
  have ic' : Integrable (fun x => ((Real.cos (t*x) : ℝ) : ℂ)) ρ := (cosInt t).ofReal
  have is' : Integrable (fun x => ((Real.sin (t*x) : ℝ) : ℂ) * Complex.I) ρ :=
    Integrable.mul_const (f := fun x => ((Real.sin (t*x) : ℝ) : ℂ)) is.ofReal _
  rw [charFun_apply_real]
  simp_rw [e]
  rw [integral_add ic' is', integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    zero, Complex.ofReal_zero, zero_mul, add_zero, φ]

lemma phiCont (sym : ρ.map (fun x => -x) = ρ) : Continuous (φ ρ) := by
  have h := Complex.continuous_re.comp (Levy.basic ρ).1
  convert h using 1
  funext t
  simp [real sym]

lemma phiZero : φ ρ 0 = 1 := by simp [φ]
omit [IsProbabilityMeasure ρ] in
lemma phiEven (t : ℝ) : φ ρ (-t) = φ ρ t := by simp [φ]
lemma phiBound (sym : ρ.map (fun x => -x) = ρ) (t : ℝ) : |φ ρ t| ≤ 1 := by
  have h := (Levy.basic ρ).2.2 t
  rwa [real sym, Complex.norm_real] at h

lemma sameLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : charFun ρ = charFun μ) : ρ = μ := Measure.eq_of_cdf _ _ (Levy.uniqueness h)

/-- A characteristic function that is constantly `1` belongs to the variable `0`. -/
lemma trivialLaw (sym : ρ.map (fun x => -x) = ρ) (h : ∀ t, φ ρ t = 1) : ∀ᵐ x ∂ρ, x = 0 := by
  have e : ρ = Measure.dirac 0 := sameLaw (by
    funext t
    rw [real sym, h, charFun_apply_real]
    simp)
  rw [e]
  simp

/-- If the characteristic function is `1` along numbers `u n ≠ 0` that tend to `0`, the variable
is `0`. -/
lemma lattice {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (ne : ∀ n, u n ≠ 0)
    (h : ∀ n, φ ρ (u n) = 1) : ∀ᵐ x ∂ρ, x = 0 := by
  have each (n : ℕ) : ∀ᵐ x ∂ρ, Real.cos (u n * x) = 1 := by
    have i := (integrable_const (1:ℝ)).sub (cosInt (ρ := ρ) (u n))
    have z : (∫ x, (1 - Real.cos (u n * x)) ∂ρ) = 0 := by
      rw [integral_sub (integrable_const _) (cosInt _)]
      change _ - φ ρ (u n) = 0
      rw [h]; simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => (cosBounds _).1) i).mp z] with x hx
    have hx' : 1 - Real.cos (u n * x) = 0 := hx
    linarith
  filter_upwards [ae_all_iff.mpr each] with x hx
  have l := hu.mul_const x
  rw [zero_mul] at l
  obtain ⟨n, h1, h2⟩ := ((l.eventually (lt_mem_nhds (show -(2*π) < 0 by linarith [Real.pi_pos]))).and
    (l.eventually (gt_mem_nhds (show 0 < 2*π by linarith [Real.pi_pos])))).exists
  exact (mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp (hx n))).resolve_left (ne n)

/-- What the first step says about `ψ = -ln φ`. -/
structure Log (ψ : ℝ → ℝ) : Prop where
  cont : Continuous ψ
  zero : ψ 0 = 0
  even : ∀ t, ψ (-t) = ψ t
  pos : ∀ t, t ≠ 0 → 0 < ψ t
  rule : ∀ a b, 0 < a → 0 < b → ∃ c, 0 < c ∧ ∀ t, ψ (a*t) + ψ (b*t) = ψ (c*t)

lemma scaleZero {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => c^n * t) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const t

/-- Step 1. -/
lemma logarithm (sym : ρ.map (fun x => -x) = ρ) (nz : ¬ ∀ᵐ x ∂ρ, x = 0)
    (rule : ∀ a b, 0 < a → 0 < b → ∃ c, 0 < c ∧ ∀ t, φ ρ (a*t) * φ ρ (b*t) = φ ρ (c*t)) :
    (∀ t, 0 < φ ρ t) ∧ Log (fun t => -Real.log (φ ρ t)) := by
  have cont := phiCont sym
  obtain ⟨c, c0, hc⟩ := rule 1 1 one_pos one_pos
  simp only [one_mul] at hc
  have iter (n : ℕ) (t : ℝ) : φ ρ t^(2^n) = φ ρ (c^n*t) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, sq, hc, pow_succ']; ring_nf
  have big : 1 < c := by
    by_contra no
    have values (t : ℝ) : φ ρ t ∈ ({-1, 0, 1} : Set ℝ) := by
      rcases (not_lt.mp no).lt_or_eq with h | rfl
      · have l : Tendsto (fun n : ℕ => |φ ρ t|^(2^n)) atTop (𝓝 1) := by
          simp_rw [← abs_pow, iter]
          have := (cont.tendsto 0).comp (scaleZero c0.le h t)
          rw [phiZero] at this
          simpa using this.abs
        have g : 1 ≤ |φ ρ t| := le_of_tendsto l (Eventually.of_forall fun n =>
          pow_le_of_le_one (abs_nonneg _) (phiBound sym t) (by positivity))
        rcases eq_or_eq_neg_of_abs_eq (le_antisymm (phiBound sym t) g) with e | e <;> simp [e]
      · have h := hc t
        rw [one_mul] at h
        have : φ ρ t * (φ ρ t - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with e | e
        · simp [e]
        · simp [sub_eq_zero.mp e]
    obtain ⟨y, _, hy⟩ := isPreconnected_univ.eqOn_const_of_mapsTo
      (Set.toFinite ({-1, 0, 1} : Set ℝ)).isDiscrete cont.continuousOn (fun t _ => values t)
      (by simp)
    apply nz
    apply trivialLaw sym
    intro t
    rw [← phiZero (ρ := ρ), hy (mem_univ t), hy (mem_univ 0)]
    rfl
  have inv0 : 0 ≤ c⁻¹ := by positivity
  have inv1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ big
  have back (n : ℕ) (t : ℝ) : φ ρ t = φ ρ (c⁻¹^n*t)^(2^n) := by
    rw [iter, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ c0.ne', one_pow, one_mul]
  have pos (t : ℝ) : 0 < φ ρ t := by
    have l := (cont.tendsto 0).comp (scaleZero inv0 inv1 t)
    rw [phiZero] at l
    obtain ⟨n, hn⟩ := (l.eventually (lt_mem_nhds zero_lt_one)).exists
    rw [back n t]
    exact pow_pos hn _
  have le (t : ℝ) : φ ρ t ≤ 1 := (le_abs_self _).trans (phiBound sym t)
  refine ⟨pos, (cont.log fun t => (pos t).ne').neg, by simp [phiZero], fun t => by
    simp only [phiEven], fun t ht => ?_, fun a b ha hb => ?_⟩
  · refine neg_pos.mpr (Real.log_neg (pos t) ((le t).lt_of_ne fun one => nz ?_))
    refine lattice (scaleZero inv0 inv1 t) (fun n => by positivity) fun n => ?_
    have h := back n t
    rw [one] at h
    exact (pow_eq_one_iff_of_nonneg (pos _).le (by positivity)).mp h.symm
  · obtain ⟨d, d0, hd⟩ := rule a b ha hb
    refine ⟨d, d0, fun t => ?_⟩
    rw [← hd, Real.log_mul (pos _).ne' (pos _).ne']
    ring

/-- `d` is the dilation that belongs to the multiple `q`. -/
def Dil (ψ : ℝ → ℝ) (q d : ℝ) := 0 < d ∧ ∀ t, q * ψ t = ψ (d*t)

variable {ψ : ℝ → ℝ}

lemma whole (L : Log ψ) (n : ℕ) (hn : 1 ≤ n) : ∃ c, Dil ψ n c := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, one_pos, fun t => by simp⟩
  | succ n hn ih =>
    obtain ⟨d, d0, hd⟩ := ih
    obtain ⟨c, c0, hc⟩ := L.rule d 1 d0 one_pos
    refine ⟨c, c0, fun t => ?_⟩
    rw [← hc, ← hd]; push_cast; ring_nf

lemma dilMul {q r d e : ℝ} (h : Dil ψ q d) (h' : Dil ψ r e) : Dil ψ (q*r) (d*e) :=
  ⟨mul_pos h.1 h'.1, fun t => by rw [mul_assoc, h'.2, h.2]; ring_nf⟩

lemma dilInv {q d : ℝ} (hq : q ≠ 0) (h : Dil ψ q d) : Dil ψ q⁻¹ d⁻¹ := ⟨inv_pos.mpr h.1, fun t => by
  have e := h.2 (d⁻¹*t)
  rw [← mul_assoc, mul_inv_cancel₀ h.1.ne', one_mul] at e
  rw [← e, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]⟩

lemma dilOne : Dil ψ 1 1 := ⟨one_pos, fun t => by simp⟩

lemma dilPow {q d : ℝ} (h : Dil ψ q d) (n : ℕ) : Dil ψ (q^n) (d^n) := by
  induction n with
  | zero => simpa using dilOne
  | succ n ih => rw [pow_succ, pow_succ]; exact dilMul ih h

lemma dilZpow {q d : ℝ} (hq : q ≠ 0) (h : Dil ψ q d) (j : ℤ) : Dil ψ (q^j) (d^j) := by
  cases j with
  | ofNat n => simpa using dilPow h n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc]; exact dilInv (pow_ne_zero _ hq) (dilPow h _)

/-- Step 2, existence for rational multiples. -/
lemma dilRat (L : Log ψ) (q : ℚ) (hq : 0 < q) : ∃ d, Dil ψ q d := by
  obtain ⟨a, ha⟩ := whole L q.num.toNat (by have := Rat.num_pos.mpr hq; omega)
  obtain ⟨b, hb⟩ := whole L q.den q.den_pos
  have n0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  refine ⟨a*b⁻¹, ?_⟩
  convert dilMul ha (dilInv n0 hb) using 1
  have e : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le
  rw [e, ← div_eq_mul_inv]
  exact_mod_cast (Rat.num_div_den q).symm

/-- Step 2, uniqueness. -/
lemma dilUnique (L : Log ψ) {q d e : ℝ} (h : Dil ψ q d) (h' : Dil ψ q e) : d = e := by
  have key {d e : ℝ} (h : Dil ψ q d) (h' : Dil ψ q e) : ¬ d < e := by
    intro lt
    have r1 : d/e < 1 := (div_lt_one h'.1).mpr lt
    have r0 : 0 ≤ d/e := (div_pos h.1 h'.1).le
    have step (t : ℝ) : ψ (d/e*t) = ψ t := by
      have a := h.2 (e⁻¹*t)
      have b := h'.2 (e⁻¹*t)
      rw [← mul_assoc, mul_inv_cancel₀ h'.1.ne', one_mul] at b
      rw [← b, a, div_eq_mul_inv, mul_assoc]
    have all (n : ℕ) : ψ ((d/e)^n*1) = ψ 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, step, ih]
    have l := (L.cont.tendsto 0).comp (scaleZero r0 r1 1)
    simp only [Function.comp_def, all, L.zero] at l
    exact (L.pos 1 one_ne_zero).ne' (tendsto_nhds_unique tendsto_const_nhds l)
  exact le_antisymm (not_lt.mp (key h' h)) (not_lt.mp (key h h'))

/-- Step 2, multiples below `1` contract. -/
lemma dilSmall (L : Log ψ) {q d : ℝ} (q0 : 0 < q) (q1 : q < 1) (h : Dil ψ q d) : d < 1 := by
  by_contra no
  have d1 := not_lt.mp no
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    L.cont.continuousOn
  have le (n : ℕ) : ψ 1 ≤ q^n * B := by
    have e := (dilPow h n).2 ((d^n)⁻¹)
    rw [mul_inv_cancel₀ (pow_pos h.1 n).ne'] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB _
      ⟨by have := h.1; positivity, inv_le_one_of_one_le₀ (one_le_pow₀ d1)⟩)) (by positivity)
  exact not_lt.mpr (ge_of_tendsto' (scaleZero q0.le q1 B) le) (L.pos 1 one_ne_zero)

lemma dilMono (L : Log ψ) {q r d e : ℝ} (q0 : 0 < q) (h : Dil ψ q d) (h' : Dil ψ r e)
    (le : q ≤ r) : d ≤ e := by
  rcases le.eq_or_lt with rfl | lt
  · exact (dilUnique L h h').le
  have r0 := q0.trans lt
  have s := dilSmall L (by positivity) (show q*r⁻¹ < 1 by
    rw [← div_eq_mul_inv]; exact (div_lt_one r0).mpr lt) (dilMul h (dilInv r0.ne' h'))
  rw [← div_eq_mul_inv, div_lt_one h'.1] at s
  exact s.le

/-- Step 3. -/
lemma power (L : Log ψ) : ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ t, ψ t = γ * |t|^α := by
  obtain ⟨D, hD⟩ := dilRat L 2 (by norm_num)
  have hD2 : Dil ψ 2 D := by simpa using hD
  have D1 : 1 < D := by
    have h := dilSmall L (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1) (dilInv two_ne_zero hD2)
    exact (inv_lt_one₀ hD2.1).mp h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lD : 0 < Real.log D := Real.log_pos D1
  let α := Real.log 2 / Real.log D
  have hα : 0 < α := div_pos l2 lD
  have root (q : ℚ) (hq : 0 < q) : ψ ((q:ℝ)^(1/α)) = q * ψ 1 := by
    have q0 : (0:ℝ) < q := by exact_mod_cast hq
    obtain ⟨d, hd⟩ := dilRat L q hq
    have near (n : ℕ) (hn : 1 ≤ n) :
        |Real.log q / Real.log 2 - Real.log d / Real.log D| ≤ 1/n := by
      have np : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨j, j1, j2⟩ := exists_mem_Ico_zpow (pow_pos q0 n) one_lt_two
      have a := Real.log_le_log (by positivity) j1
      have b := Real.log_le_log (by positivity) j2.le
      have a' := Real.log_le_log (zpow_pos hD2.1 j)
        (dilMono L (by positivity) (dilZpow two_ne_zero hD2 j) (dilPow hd n) j1)
      have b' := Real.log_le_log (pow_pos hd.1 n)
        (dilMono L (by positivity) (dilPow hd n) (dilZpow two_ne_zero hD2 (j+1)) j2.le)
      rw [Real.log_zpow, Real.log_pow] at a b a' b'
      push_cast at b b'
      have u1 : (j:ℝ)/n ≤ Real.log q / Real.log 2 := by
        rw [div_le_div_iff₀ np l2]; linarith
      have u2 : Real.log q / Real.log 2 ≤ (j+1)/n := by
        rw [div_le_div_iff₀ l2 np]; linarith
      have v1 : (j:ℝ)/n ≤ Real.log d / Real.log D := by
        rw [div_le_div_iff₀ np lD]; linarith
      have v2 : Real.log d / Real.log D ≤ (j+1)/n := by
        rw [div_le_div_iff₀ lD np]; linarith
      rw [add_div] at u2 v2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have eq : Real.log q / Real.log 2 = Real.log d / Real.log D := by
      refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
      refine ge_of_tendsto tendsto_one_div_atTop_nhds_zero_nat ?_
      filter_upwards [eventually_ge_atTop 1] with n hn using near n hn
    have e : (q:ℝ)^(1/α) = d := by
      rw [Real.rpow_def_of_pos q0]
      rw [show Real.log q * (1/α) = Real.log d by
        unfold α
        rw [one_div_div, ← mul_div_assoc, mul_div_right_comm, eq]
        field_simp]
      exact Real.exp_log hd.1
    rw [e, hd.2 1, mul_one]
  have all : (fun x : ℝ => ψ (|x|^(1/α))) = fun x => |x| * ψ 1 := by
    refine Rat.denseRange_cast.equalizer
      (L.cont.comp (continuous_abs.rpow_const fun _ => Or.inr (by positivity))) (by fun_prop) ?_
    funext q
    simp only [Function.comp_apply]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Real.zero_rpow (inv_ne_zero hα.ne'), L.zero]
    · have h := root |q| (abs_pos.mpr hq)
      push_cast at h
      exact h
  refine ⟨α, ψ 1, hα, L.pos 1 one_ne_zero, fun t => ?_⟩
  have h := congrFun all (|t|^α)
  rw [abs_of_nonneg (by positivity : 0 ≤ |t|^α), ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hα.ne', Real.rpow_one] at h
  rw [mul_comm, ← h]
  rcases abs_choice t with e | e <;> rw [e]
  exact (L.even t).symm

/-- Step 4: the exponent is at most two. -/
lemma atMostTwo (nz : ¬ ∀ᵐ x ∂ρ, x = 0) {α γ : ℝ}
    (h : ∀ t, φ ρ t = Real.exp (-γ * |t|^α)) : α ≤ 2 := by
  by_contra no
  have big := not_le.mp no
  let u (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have u0 (n) : 0 < u n := by unfold u; positivity
  have lu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (x : ℝ) := 2 * (1 - Real.cos (u n * x)) / u n^2
  have f0 (n x) : 0 ≤ f n x := by
    have := (cosBounds (u n * x)).1
    have := u0 n
    unfold f; positivity
  have fi (n) : Integrable (f n) ρ :=
    (((integrable_const (1:ℝ)).sub (cosInt (u n))).const_mul 2).div_const _
  have mean (n) : (∫ x, f n x ∂ρ) = 2 * (1 - φ ρ (u n)) / u n^2 := by
    unfold f
    rw [integral_div, integral_const_mul, integral_sub (integrable_const _) (cosInt _)]
    simp [φ]
  have vanish : Tendsto (fun n => ∫ x, f n x ∂ρ) atTop (𝓝 0) := by
    have l : Tendsto (fun n => 2*γ * u n^(α-2)) atTop (𝓝 0) := by
      have := (lu.rpow_const (p := α-2) (Or.inr (by linarith))).const_mul (2*γ)
      rwa [Real.zero_rpow (by linarith), mul_zero] at this
    refine squeeze_zero (fun n => integral_nonneg (f0 n)) (fun n => ?_) l
    rw [mean, h, abs_of_pos (u0 n), div_le_iff₀ (pow_pos (u0 n) 2)]
    have e : u n^(α-2) * u n^2 = u n^α := by
      rw [← Real.rpow_two, ← Real.rpow_add (u0 n)]; ring_nf
    rw [mul_assoc, e]
    linarith [Real.add_one_le_exp (-γ * u n^α)]
  have point (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 (x^2)) := by
    have l : Tendsto (fun n => u n^2 * x^4/12) atTop (𝓝 0) := by
      simpa using ((lu.pow 2).mul_const (x^4)).div_const 12
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) l)
    have q := cosQuartic (u n * x)
    have p := pow_pos (u0 n) 2
    rw [Real.norm_eq_abs, show f n x - x^2 =
      2 * (1 - Real.cos (u n * x) - (u n * x)^2/2) / u n^2 by unfold f; have := (u0 n).ne'; field_simp,
      abs_div, abs_mul, abs_of_pos p, div_le_iff₀ p, abs_two]
    nlinarith
  have zero : (∫ x, min (x^2) 1 ∂ρ) = 0 := by
    have l : Tendsto (fun n => ∫ x, min (f n x) 1 ∂ρ) atTop (𝓝 (∫ x, min (x^2) 1 ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => ((fi n).aestronglyMeasurable.inf aestronglyMeasurable_const))
        (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => (point x).min tendsto_const_nhds)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (f0 n x) zero_le_one)]
      exact min_le_right _ _
    refine tendsto_nhds_unique l (squeeze_zero (fun n => integral_nonneg fun x =>
      le_min (f0 n x) zero_le_one) (fun n => ?_) vanish)
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => le_min (f0 n x) zero_le_one)
      (fi n) (Eventually.of_forall fun x => min_le_left _ _)
  apply nz
  have i : Integrable (fun x : ℝ => min (x^2) 1) ρ := Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg x) zero_le_one)]
      exact min_le_right _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x => le_min (sq_nonneg x) zero_le_one) i).mp zero] with x hx
  have hx' : min (x^2) 1 = 0 := hx
  rcases min_choice (x^2) 1 with e | e
  · exact pow_eq_zero_iff two_ne_zero |>.mp (e.symm.trans hx')
  · exact absurd (e.symm.trans hx') one_ne_zero

/-- `X` is stable; `X'` is the independent copy. -/
def IsStable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X X' : Ω → ℝ) :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ c, 0 < c ∧
    P.map (fun ω => a * X ω + b * X' ω) = P.map (fun ω => c * X ω)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma mapProb {X : Ω → ℝ} (m : Measurable X) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply m MeasurableSet.univ]; simp⟩

omit [IsProbabilityMeasure P] in
lemma scaleChar {X : Ω → ℝ} (m : Measurable X) (a t : ℝ) :
    charFun (P.map (fun ω => a * X ω)) t = charFun (P.map X) (a*t) := by
  rw [show (fun ω => a * X ω) = (fun x => a*x) ∘ X from rfl,
    ← Measure.map_map (by fun_prop) m, charFun_map_mul]

lemma pairChar {X X' : Ω → ℝ} (m : Measurable X) (m' : Measurable X') (ind : IndepFun X X' P)
    (a b t : ℝ) : charFun (P.map (fun ω => a * X ω + b * X' ω)) t =
      charFun (P.map X) (a*t) * charFun (P.map X') (b*t) := by
  have i := ind.comp (show Measurable (fun x : ℝ => a*x) by fun_prop)
    (show Measurable (fun x : ℝ => b*x) by fun_prop)
  have h := congrFun (Levy.product (P := P) (X := fun ω => a * X ω) (Y := fun ω => b * X' ω)
    (by fun_prop) (by fun_prop) i) t
  rw [Pi.mul_apply, scaleChar m, scaleChar m'] at h
  exact h

/-- Part (a). -/
lemma partA {X X' : Ω → ℝ} (m : Measurable X) (m' : Measurable X') (ind : IndepFun X X' P)
    (copy : P.map X' = P.map X) (nz : ¬ ∀ᵐ ω ∂P, X ω = 0)
    (sym : P.map (fun ω => -X ω) = P.map X) (st : IsStable P X X') :
    ∃ α γ : ℝ, 0 < α ∧ α ≤ 2 ∧ 0 < γ ∧
      (∀ t : ℝ, charFun (P.map X) t = (Real.exp (-γ * |t|^α) : ℝ)) ∧
      ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
        P.map (fun ω => a * X ω + b * X' ω) = P.map (fun ω => c * X ω) → c^α = a^α + b^α := by
  have pr := mapProb (P := P) m
  have sym' : (P.map X).map (fun x => -x) = P.map X := by
    rw [Measure.map_map (by fun_prop) m]; exact sym
  have nz' : ¬ ∀ᵐ x ∂P.map X, x = 0 := fun h => nz (ae_of_ae_map m.aemeasurable h)
  have eq {a b c : ℝ} (h : P.map (fun ω => a * X ω + b * X' ω) = P.map (fun ω => c * X ω))
      (t : ℝ) : φ (P.map X) (a*t) * φ (P.map X) (b*t) = φ (P.map X) (c*t) := by
    have e := congrArg (fun μ => charFun μ t) h
    rw [pairChar m m' ind, scaleChar m, copy, real sym', real sym', real sym'] at e
    exact_mod_cast e
  obtain ⟨pos, L⟩ := logarithm sym' nz' fun a b ha hb => by
    obtain ⟨c, c0, h⟩ := st a b ha hb
    exact ⟨c, c0, eq h⟩
  obtain ⟨α, γ, hα, hγ, h⟩ := power L
  have value (t : ℝ) : φ (P.map X) t = Real.exp (-γ * |t|^α) := by
    rw [neg_mul, ← h, neg_neg, Real.exp_log (pos t)]
  refine ⟨α, γ, hα, atMostTwo nz' value, hγ, fun t => by rw [real sym', value],
    fun a b c ha hb hc hc' => ?_⟩
  have e := eq hc' 1
  rw [value, value, value, ← Real.exp_add, Real.exp_eq_exp, mul_one, mul_one, mul_one,
    abs_of_pos ha, abs_of_pos hb, abs_of_pos hc] at e
  refine mul_left_cancel₀ hγ.ne' ?_
  linarith

/-- Part (b), the properties of a variable with the characteristic function in question. -/
lemma partB {α γ : ℝ} (h0 : 0 < α) (hγ : 0 < γ) {X X' : Ω → ℝ} (m : Measurable X)
    (m' : Measurable X') (ind : IndepFun X X' P)
    (h : ∀ t : ℝ, charFun (P.map X) t = (Real.exp (-γ * |t|^α) : ℝ))
    (h' : ∀ t : ℝ, charFun (P.map X') t = (Real.exp (-γ * |t|^α) : ℝ)) :
    P.map (fun ω => -X ω) = P.map X ∧ (¬ ∀ᵐ ω ∂P, X ω = 0) ∧ IsStable P X X' := by
  have pr := mapProb (P := P) m
  refine ⟨?_, fun z => ?_, fun a b ha hb => ?_⟩
  · have := mapProb (P := P) m.neg
    refine sameLaw (ρ := P.map (-X)) (funext fun t => ?_)
    have e := scaleChar (P := P) m (-1) t
    simp only [neg_one_mul] at e
    change charFun (P.map (fun ω => -X ω)) t = _
    rw [e, h, h, abs_neg]
  · have e := h 1
    rw [charFun_apply_real, integral_map m.aemeasurable (by fun_prop),
      integral_congr_ae (g := fun _ => (1:ℂ)) (z.mono fun ω hω => by simp [hω])] at e
    simp only [integral_const, probReal_univ, one_smul, abs_one, Real.one_rpow, mul_one] at e
    have e' : Real.exp (-γ) = 1 := by exact_mod_cast e.symm
    linarith [Real.exp_eq_one_iff _ |>.mp e']
  · let c := (a^α + b^α)^(1/α)
    have c0 : 0 < c := by unfold c; positivity
    have cp : c^α = a^α + b^α := by
      unfold c
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h0.ne', Real.rpow_one]
    refine ⟨c, c0, ?_⟩
    have := mapProb (P := P) (X := fun ω => a * X ω + b * X' ω) (by fun_prop)
    have := mapProb (P := P) (X := fun ω => c * X ω) (by fun_prop)
    refine sameLaw (funext fun t => ?_)
    rw [pairChar m m' ind, scaleChar m, h, h', h, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_pos c0,
      Real.mul_rpow ha.le (abs_nonneg _), Real.mul_rpow hb.le (abs_nonneg _),
      Real.mul_rpow c0.le (abs_nonneg _), cp]
    ring

/-- Part (c). -/
lemma partC {α γ : ℝ} (h0 : 0 < α) {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i))
    (ind : iIndepFun X P)
    (h : ∀ i, ∀ t : ℝ, charFun (P.map (X i)) t = (Real.exp (-γ * |t|^α) : ℝ)) {n : ℕ}
    (hn : 1 ≤ n) :
    P.map (fun ω => (n:ℝ)^(-(1/α)) * ∑ i ∈ Finset.range n, X i ω) = P.map (X 0) := by
  have := mapProb (P := P) (m 0)
  have := mapProb (P := P) (X := fun ω => (n:ℝ)^(-(1/α)) * ∑ i ∈ Finset.range n, X i ω)
    (by fun_prop)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine sameLaw (funext fun t => ?_)
  rw [scaleChar (X := fun ω => ∑ i ∈ Finset.range n, X i ω) (by fun_prop),
    StableLaws.sumChar m ind (f := fun t => (Real.exp (-γ * |t|^α) : ℝ)) (fun i => funext (h i)),
    h, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
  congr 2
  rw [abs_mul, abs_of_pos (by positivity), Real.mul_rpow (by positivity) (abs_nonneg _),
    ← Real.rpow_mul n0.le, show -(1/α)*α = -1 by field_simp, Real.rpow_neg_one]
  field_simp

/-- prob.central-limit.stable.proof. The characteristic functions of the symmetric stable laws,
their existence, and the sums of independent copies. -/
theorem stable :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → ℝ},
      Measurable X → Measurable X' → IndepFun X X' P → P.map X' = P.map X →
      (¬ ∀ᵐ ω ∂P, X ω = 0) → P.map (fun ω => -X ω) = P.map X → IsStable P X X' →
      ∃ α γ : ℝ, 0 < α ∧ α ≤ 2 ∧ 0 < γ ∧
        (∀ t : ℝ, charFun (P.map X) t = (Real.exp (-γ * |t|^α) : ℝ)) ∧
        ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
          P.map (fun ω => a * X ω + b * X' ω) = P.map (fun ω => c * X ω) →
            c^α = a^α + b^α) ∧
    (∀ α γ : ℝ, 0 < α → α ≤ 2 → 0 < γ →
      (∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
        ∀ t : ℝ, charFun ρ t = (Real.exp (-γ * |t|^α) : ℝ)) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X X' : Ω → ℝ}, Measurable X → Measurable X' → IndepFun X X' P →
        (∀ t : ℝ, charFun (P.map X) t = (Real.exp (-γ * |t|^α) : ℝ)) →
        (∀ t : ℝ, charFun (P.map X') t = (Real.exp (-γ * |t|^α) : ℝ)) →
        P.map (fun ω => -X ω) = P.map X ∧ (¬ ∀ᵐ ω ∂P, X ω = 0) ∧ IsStable P X X') ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, ∀ t : ℝ, charFun (P.map (X i)) t = (Real.exp (-γ * |t|^α) : ℝ)) →
        ∀ n : ℕ, 1 ≤ n →
          P.map (fun ω => (n:ℝ)^(-(1/α)) * ∑ i ∈ Finset.range n, X i ω) = P.map (X 0)) :=
  ⟨fun m m' ind copy nz sym st => partA m m' ind copy nz sym st,
    fun _ _ h0 h2 hγ => ⟨StableLaws.existence h0 h2 hγ,
      fun m m' ind h h' => partB h0 hγ m m' ind h h',
      fun m ind h _ hn => partC h0 m ind h hn⟩⟩

end Arche.Lessons.CentralLimit.Stable
