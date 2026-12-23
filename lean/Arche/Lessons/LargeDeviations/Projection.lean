import Arche.Lessons.LargeDeviations.Types

namespace Arche.Lessons.LargeDeviations.Projection
open Finset Real Filter Topology
open LargeDeviations.Types
noncomputable section
set_option linter.deprecated false
variable {S : Type*} [Fintype S]

/-- `ps` is a point of `Γ` with the least relative entropy to `q`. -/
def IsNearest (Γ : Set (stdSimplex ℝ S)) (q : S → ℝ) (ps : stdSimplex ℝ S) : Prop :=
  ps ∈ Γ ∧ D ps.1 q = ⨅ p ∈ Γ, D p.1 q

theorem isNearest_iff {Γ : Set (stdSimplex ℝ S)} {q : S → ℝ} (hq : ∀ a, 0 < q a)
    {ps : stdSimplex ℝ S} :
    IsNearest Γ q ps ↔ ps ∈ Γ ∧ ∀ p ∈ Γ, kl ps.1 q ≤ kl p.1 q := by
  refine and_congr_right fun h => ⟨fun e p hp => ?_, fun e => le_antisymm ?_ (iInf₂_le ps h)⟩
  · have := e.trans_le (iInf₂_le p hp)
    rwa [D_eq_of_pos hq, D_eq_of_pos hq, EReal.coe_le_coe_iff] at this
  · refine le_iInf₂ fun p hp => ?_
    rw [D_eq_of_pos hq, D_eq_of_pos hq, EReal.coe_le_coe_iff]
    exact e p hp

/-- Step 1, strict convexity at the midpoint, from that of `φ x = x ln x`. -/
theorem kl_midpoint {q : S → ℝ} (hq : ∀ a, 0 < q a) {p r : S → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hr : ∀ a, 0 ≤ r a) (ne : p ≠ r) :
    kl ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • r) q < 1 / 2 * kl p q + 1 / 2 * kl r q := by
  have c := strictConvexOn_mul_log
  have key : ∑ a, ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • r) a *
      log (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • r) a) <
      ∑ a, (1 / 2 * (p a * log (p a)) + 1 / 2 * (r a * log (r a))) := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp ne
    refine sum_lt_sum (fun a _ => ?_) ⟨b, mem_univ b, ?_⟩
    · exact c.convexOn.2 (hp a) (hr a) (by norm_num) (by norm_num) (by norm_num)
    · exact c.2 (hp b) (hr b) hb (by norm_num) (by norm_num) (by norm_num)
  have lin : ∑ a, ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • r) a * log (q a) =
      1 / 2 * ∑ a, p a * log (q a) + 1 / 2 * ∑ a, r a * log (q a) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at key
  rw [kl_eq hq, kl_eq hq, kl_eq hq, lin]
  linarith

/-- Two nearest points of a convex set agree. -/
theorem nearest_unique {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (conv : Convex ℝ (Subtype.val '' Γ)) {p r : stdSimplex ℝ S} (hp : IsNearest Γ q p)
    (hr : IsNearest Γ q r) : p = r := by
  rw [isNearest_iff hq] at hp hr
  by_contra ne
  obtain ⟨m, hm, e⟩ := conv ⟨p, hp.1, rfl⟩ ⟨r, hr.1, rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h := kl_midpoint hq p.2.1 r.2.1 fun h => ne (Subtype.ext h)
  rw [← e] at h
  linarith [hp.2 m hm, hr.2 m hm]

/-- Step 1: part (a). -/
theorem existsUnique_nearest {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (ne : Γ.Nonempty) (closed : IsClosed Γ) (conv : Convex ℝ (Subtype.val '' Γ)) :
    ∃! ps, IsNearest Γ q ps := by
  obtain ⟨ps, h, hmin⟩ := closed.isCompact.exists_isMinOn ne
    ((continuous_kl hq).comp continuous_subtypeVal).continuousOn
  have hps : IsNearest Γ q ps := (isNearest_iff hq).mpr ⟨h, fun p hp => hmin hp⟩
  exact ⟨ps, hps, fun r hr => nearest_unique hq conv hr hps⟩

/-- The contribution of one point to the difference quotient at the minimum. -/
def quot (p s q l : ℝ) : ℝ :=
  1 / l * (((1 - l) * s + l * p) * log (((1 - l) * s + l * p) / q) - s * log (s / q))

/-- Step 2, a point of `A`: the contribution tends to the derivative. -/
theorem quot_tendsto {p s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (quot p s q) (𝓝[>] 0) (𝓝 ((p - s) * (log (s / q) + 1))) := by
  have d0 : HasDerivAt (fun l : ℝ => (1 - l) * s + l * p) (p - s) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const s).add
      ((hasDerivAt_id (0 : ℝ)).mul_const p)
    exact this.congr_deriv (by ring)
  have v : (1 - (0 : ℝ)) * s + 0 * p = s := by ring
  have d1 : HasDerivAt (fun l : ℝ => ((1 - l) * s + l * p) * log (((1 - l) * s + l * p) / q))
      ((p - s) * (log (s / q) + 1)) 0 := by
    have h := d0.mul ((d0.div_const q).log (by rw [v]; positivity))
    refine h.congr_deriv ?_
    simp only [v]
    field_simp
  have t := d1.tendsto_slope_zero_right
  refine t.congr fun l => ?_
  simp only [quot, zero_add, v, smul_eq_mul, one_div]

/-- Step 2, a point outside `A` with `p a > 0`: the contribution tends to `-∞`. -/
theorem quot_atBot {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (quot p 0 q) (𝓝[>] 0) atBot := by
  have h : Tendsto (fun l : ℝ => p * (log l + log (p / q))) (𝓝[>] 0) atBot :=
    (tendsto_atBot_add_const_right _ _ tendsto_log_nhdsGT_zero).const_mul_atBot hp
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl : 0 < l := hl
  rw [quot, ← log_mul hl.ne' (by positivity)]
  simp only [mul_zero, zero_add, zero_mul, sub_zero]
  rw [mul_div_assoc]
  field_simp

/-- Step 2. The points outside `A` carry no mass of `p`, and the derivative is not negative. -/
theorem at_minimum {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (conv : Convex ℝ (Subtype.val '' Γ)) {ps : stdSimplex ℝ S} (hs : IsNearest Γ q ps)
    {p : stdSimplex ℝ S} (hp : p ∈ Γ) :
    (∀ a, ps.1 a = 0 → p.1 a = 0) ∧ kl ps.1 q ≤ ∑ a, p.1 a * log (ps.1 a / q a) := by
  rw [isNearest_iff hq] at hs
  -- the difference quotients are not negative
  have nonneg : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 ≤ ∑ a, quot (p.1 a) (ps.1 a) (q a) l := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with l hl
    obtain ⟨m, hm, e⟩ := conv ⟨ps, hs.1, rfl⟩ ⟨p, hp, rfl⟩ (sub_nonneg.mpr hl.2) hl.1.le (by ring)
    have h := hs.2 m hm
    rw [e] at h
    simp only [quot]
    rw [← mul_sum, sum_sub_distrib]
    exact mul_nonneg (one_div_nonneg.mpr hl.1.le) (sub_nonneg.mpr h)
  have zero : ∀ a, ps.1 a = 0 → p.1 a = 0 := by
    classical
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb, hpb⟩ := hcon
    have bdd (a : S) : ∃ K, ∀ᶠ l : ℝ in 𝓝[>] 0, quot (p.1 a) (ps.1 a) (q a) l ≤ K := by
      rcases (ps.2.1 a).eq_or_lt with h | h
      · rcases (p.2.1 a).eq_or_lt with h' | h'
        · exact ⟨0, Eventually.of_forall fun l => by simp [quot, ← h, ← h']⟩
        · rw [← h]
          exact ⟨0, (quot_atBot h' (hq a)).eventually_le_atBot 0⟩
      · exact ⟨_, (quot_tendsto h (hq a)).eventually (ge_mem_nhds (lt_add_one _))⟩
    choose K hK using bdd
    have lim := quot_atBot ((p.2.1 b).lt_of_ne' hpb) (hq b)
    have h1 := lim.eventually_lt_atBot (-∑ a ∈ univ.erase b, K a)
    obtain ⟨l, h2, h3, h4⟩ := (nonneg.and (h1.and (eventually_all.mpr hK))).exists
    rw [← add_sum_erase univ _ (mem_univ b), hb] at h2
    have := sum_le_sum fun a (_ : a ∈ univ.erase b) => h4 a
    linarith
  refine ⟨zero, ?_⟩
  have lim : Tendsto (fun l => ∑ a, quot (p.1 a) (ps.1 a) (q a) l) (𝓝[>] 0)
      (𝓝 (∑ a, (p.1 a - ps.1 a) * (log (ps.1 a / q a) + 1))) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    rcases (ps.2.1 a).eq_or_lt with h | h
    · have e : quot (p.1 a) (ps.1 a) (q a) = fun _ => 0 := by
        funext l; simp [quot, ← h, zero a h.symm]
      rw [e, ← h, zero a h.symm]
      simp
    · exact quot_tendsto h (hq a)
  have h := ge_of_tendsto lim nonneg
  have e : ∑ a, (p.1 a - ps.1 a) * (log (ps.1 a / q a) + 1) =
      ∑ a, p.1 a * log (ps.1 a / q a) - kl ps.1 q + (∑ a, p.1 a - ∑ a, ps.1 a) := by
    rw [kl, CodesAndInformation.Divergence.D, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e, p.2.2, ps.2.2] at h
  linarith

/-- Step 3, with finite values. -/
theorem kl_sub {q : S → ℝ} (hq : ∀ a, 0 < q a) {p r : S → ℝ} (h : ∀ a, r a = 0 → p a = 0) :
    kl p q - kl p r = ∑ a, p a * log (r a / q a) := by
  rw [kl, kl, CodesAndInformation.Divergence.D, CodesAndInformation.Divergence.D,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hp : p a = 0
  · simp [hp]
  have hr : r a ≠ 0 := fun e => hp (h a e)
  rw [log_div hp (hq a).ne', log_div hp hr, log_div hr (hq a).ne']
  ring

theorem kl_nonneg {p r : S → ℝ} (hp : p ∈ stdSimplex ℝ S) (hr : r ∈ stdSimplex ℝ S)
    (h : ∀ a, 0 < p a → 0 < r a) : 0 ≤ kl p r :=
  (CodesAndInformation.Divergence.divergence univ p r (fun a _ => hp.1 a) (fun a _ => hr.1 a)
    (fun a _ => h a) hp.2 hr.2.le).1

/-- Step 3: part (b). -/
theorem pythagoras {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (conv : Convex ℝ (Subtype.val '' Γ)) {ps : stdSimplex ℝ S} (hs : IsNearest Γ q ps)
    {p : stdSimplex ℝ S} (hp : p ∈ Γ) :
    (∀ a, ps.1 a = 0 → p.1 a = 0) ∧ D p.1 ps.1 + D ps.1 q ≤ D p.1 q := by
  obtain ⟨h1, h2⟩ := at_minimum hq conv hs hp
  refine ⟨h1, ?_⟩
  rw [D_eq fun a ha h => ha.ne' (h1 a h), D_eq_of_pos hq, D_eq_of_pos hq, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith [kl_sub hq h1]

/-! ### Step 4: the distributions with exponential weights -/

def Z (q u : S → ℝ) (t : ℝ) : ℝ := ∑ b, q b * exp (t * u b)
/-- `r_t(a) = q(a) exp(t u(a)) / Z(t)`. -/
def tilt (q u : S → ℝ) (t : ℝ) (a : S) : ℝ := q a * exp (t * u a) / Z q u t
def mean (q u : S → ℝ) (t : ℝ) : ℝ := ∑ a, tilt q u t a * u a

section tilting
variable [Nonempty S] {q : S → ℝ} (hq : ∀ a, 0 < q a) (u : S → ℝ)
include hq

theorem Z_pos (t : ℝ) : 0 < Z q u t :=
  sum_pos (fun a _ => mul_pos (hq a) (exp_pos _)) univ_nonempty

theorem tilt_pos (t : ℝ) (a : S) : 0 < tilt q u t a :=
  div_pos (mul_pos (hq a) (exp_pos _)) (Z_pos hq u t)

theorem tilt_sum (t : ℝ) : ∑ a, tilt q u t a = 1 := by
  simp only [tilt]
  rw [← sum_div]
  exact div_self (Z_pos hq u t).ne'

/-- The derivative of the mean is the variance. -/
theorem mean_deriv (t : ℝ) :
    HasDerivAt (mean q u) (∑ a, tilt q u t a * (u a - mean q u t) ^ 2) t := by
  have hZ := (Z_pos hq u t).ne'
  have e1 (a : S) : HasDerivAt (fun t => q a * exp (t * u a)) (q a * exp (t * u a) * u a) t := by
    have := (((hasDerivAt_id t).mul_const (u a)).exp).const_mul (q a)
    exact this.congr_deriv (by simp only [id]; ring)
  have dZ : HasDerivAt (Z q u) (∑ a, q a * exp (t * u a) * u a) t :=
    HasDerivAt.fun_sum fun a _ => e1 a
  have m1 : ∑ a, q a * exp (t * u a) * u a = mean q u t * Z q u t := by
    rw [mean, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [tilt]; field_simp
  have d (a : S) : HasDerivAt (fun t => tilt q u t a * u a)
      (tilt q u t a * (u a - mean q u t) * u a) t := by
    refine (((e1 a).div dZ hZ).mul_const (u a)).congr_deriv ?_
    rw [m1]
    simp only [tilt]; field_simp
  have dm : HasDerivAt (mean q u) (∑ a, tilt q u t a * (u a - mean q u t) * u a) t :=
    HasDerivAt.fun_sum fun a _ => d a
  refine dm.congr_deriv ?_
  have z : ∑ a, tilt q u t a * (u a - mean q u t) = 0 := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, tilt_sum hq u t, one_mul]
    exact sub_self _
  have : ∑ a, tilt q u t a * (u a - mean q u t) ^ 2 =
      ∑ a, tilt q u t a * (u a - mean q u t) * u a -
        (∑ a, tilt q u t a * (u a - mean q u t)) * mean q u t := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this, z, zero_mul, sub_zero]

/-- The mean tends to the largest value of `u`. -/
theorem mean_tendsto (c : S) (hc : ∀ a, u a ≤ u c) : Tendsto (mean q u) atTop (𝓝 (u c)) := by
  have e (t : ℝ) : mean q u t = u c - ∑ a, tilt q u t a * (u c - u a) := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, tilt_sum hq u t, mean]; ring
  have z : Tendsto (fun t => ∑ a, tilt q u t a * (u c - u a)) atTop (𝓝 (∑ _a : S, 0)) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    rcases (hc a).eq_or_lt with h | h
    · simp [h]
    have g : Tendsto (fun t : ℝ => q a / q c * exp (-((u c - u a) * t)) * (u c - u a)) atTop
        (𝓝 0) := by
      have := ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr h))).const_mul (q a / q c)).mul_const (u c - u a)
      simpa using this
    refine squeeze_zero (fun t => mul_nonneg (tilt_pos hq u t a).le (sub_nonneg.mpr h.le))
      (fun t => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h.le)) g
    have h1 : q c * exp (t * u c) ≤ Z q u t :=
      single_le_sum (f := fun a => q a * exp (t * u a))
        (fun a _ => (mul_pos (hq a) (exp_pos _)).le) (mem_univ c)
    calc tilt q u t a ≤ q a * exp (t * u a) / (q c * exp (t * u c)) :=
          div_le_div_of_nonneg_left (mul_pos (hq a) (exp_pos _)).le
            (mul_pos (hq c) (exp_pos _)) h1
      _ = q a / q c * exp (-((u c - u a) * t)) := by
          rw [mul_div_mul_comm, ← exp_sub]; congr 2; ring
  have := z.const_sub (u c)
  simp only [sum_const_zero, sub_zero] at this
  exact this.congr fun t => (e t).symm

end tilting

/-- The set of the distributions with a mean of at least `U`. -/
def half (u : S → ℝ) (U : ℝ) : Set (stdSimplex ℝ S) := {p | U ≤ ∑ a, p.1 a * u a}

/-- Step 4: part (c). -/
theorem exponential {q : S → ℝ} (hq : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1) (u : S → ℝ) (U : ℝ)
    (low : ∑ a, q a * u a < U) (high : ∃ a, U < u a) :
    (∃! t, 0 < t ∧ ∑ a, tilt q u t a * u a = U) ∧
    ∀ t, 0 < t → ∑ a, tilt q u t a * u a = U →
      ∀ ps, IsNearest (half u U) q ps ↔ ps.1 = tilt q u t := by
  obtain ⟨b, hb⟩ := high
  have : Nonempty S := ⟨b⟩
  obtain ⟨c, hc⟩ := Finite.exists_max u
  have mono : StrictMono (mean q u) := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(mean_deriv hq u t).deriv]
    -- `u` is not constant
    obtain ⟨a, ha⟩ : ∃ a, u a ≠ mean q u t := by
      by_contra h
      push Not at h
      have : ∑ a, q a * u a = u b := by
        rw [h b, sum_congr rfl fun a _ => by rw [h a], ← sum_mul, hq1, one_mul]
      linarith
    exact sum_pos' (fun a _ => mul_nonneg (tilt_pos hq u t a).le (sq_nonneg _))
      ⟨a, mem_univ a, mul_pos (tilt_pos hq u t a) (by have := sub_ne_zero.mpr ha; positivity)⟩
  have m0 : mean q u 0 < U := by
    have : mean q u 0 = ∑ a, q a * u a := by simp [mean, tilt, Z, hq1]
    rwa [this]
  obtain ⟨t₁, ht₁⟩ := ((mean_tendsto hq u c hc).eventually
    (lt_mem_nhds (hb.trans_le (hc b)))).exists
  have cont : Continuous (mean q u) :=
    continuous_iff_continuousAt.mpr fun t => (mean_deriv hq u t).continuousAt
  have pos {t : ℝ} (h : mean q u t = U) : 0 < t := mono.lt_iff_lt.mp (m0.trans_eq h.symm)
  obtain ⟨t₀, -, h₀⟩ := intermediate_value_Icc (mono.lt_iff_lt.mp (m0.trans ht₁)).le
    cont.continuousOn ⟨m0.le, ht₁.le⟩
  refine ⟨⟨t₀, ⟨pos h₀, h₀⟩, fun t ht => mono.injective (ht.2.trans h₀.symm)⟩, ?_⟩
  intro t ht hU
  let r : stdSimplex ℝ S := ⟨tilt q u t, fun a => (tilt_pos hq u t a).le, tilt_sum hq u t⟩
  have hr : ∀ a, r.1 a ≠ 0 := fun a => (tilt_pos hq u t a).ne'
  have line (p : stdSimplex ℝ S) :
      kl p.1 q - kl p.1 r.1 = t * ∑ a, p.1 a * u a - log (Z q u t) := by
    rw [kl_sub hq fun a h => absurd h (hr a), mul_sum]
    have : log (Z q u t) = ∑ a, p.1 a * log (Z q u t) := by rw [← sum_mul, p.2.2, one_mul]
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    have : r.1 a / q a = exp (t * u a) / Z q u t := by
      have := (hq a).ne'
      simp only [r, tilt]; field_simp
    rw [this, log_div (exp_pos _).ne' (Z_pos hq u t).ne', log_exp]; ring
  have rr : kl r.1 r.1 = 0 := by
    refine sum_eq_zero fun a _ => ?_
    rw [div_self (hr a), log_one, mul_zero]
  have hrU : ∑ a, r.1 a * u a = U := hU
  have near : IsNearest (half u U) q r := by
    refine (isNearest_iff hq).mpr ⟨hrU.ge, fun p hp => ?_⟩
    have h1 := line p
    have h2 := line r
    rw [rr, hrU] at h2
    have h3 := mul_le_mul_of_nonneg_left (show U ≤ ∑ a, p.1 a * u a from hp) ht.le
    have h4 := kl_nonneg p.2 r.2 fun a _ => tilt_pos hq u t a
    linarith
  have conv : Convex ℝ (Subtype.val '' half u U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
    refine ⟨⟨_, convex_stdSimplex ℝ S x.2 y.2 hα hβ hαβ⟩, ?_, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (show U ≤ ∑ a, x.1 a * u a from hx) hα
    have h2 := mul_le_mul_of_nonneg_left (show U ≤ ∑ a, y.1 a * u a from hy) hβ
    have e : ∑ a, (α • x.1 + β • y.1) a * u a =
        α * ∑ a, x.1 a * u a + β * ∑ a, y.1 a * u a := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    change U ≤ ∑ a, (α • x.1 + β • y.1) a * u a
    rw [e]
    calc U = α * U + β * U := by rw [← add_mul, hαβ, one_mul]
      _ ≤ _ := add_le_add h1 h2
  exact fun ps => ⟨fun h => congrArg Subtype.val (nearest_unique hq conv h near),
    fun h => (Subtype.ext h : ps = r) ▸ near⟩

/-- prob.deviations.projection.proof. Parts (a), (b) and (c). -/
theorem projection (q : S → ℝ) (hq : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1) :
    (∀ Γ : Set (stdSimplex ℝ S), Γ.Nonempty → IsClosed Γ → Convex ℝ (Subtype.val '' Γ) →
      (∃! ps, IsNearest Γ q ps) ∧
      ∀ ps, IsNearest Γ q ps → ∀ p ∈ Γ,
        (∀ a, ps.1 a = 0 → p.1 a = 0) ∧ D p.1 ps.1 + D ps.1 q ≤ D p.1 q) ∧
    ∀ (u : S → ℝ) (U : ℝ), ∑ a, q a * u a < U → (∃ a, U < u a) →
      (∃! t, 0 < t ∧ ∑ a, tilt q u t a * u a = U) ∧
      ∀ t, 0 < t → ∑ a, tilt q u t a * u a = U →
        ∀ ps, IsNearest {p : stdSimplex ℝ S | U ≤ ∑ a, p.1 a * u a} q ps ↔ ps.1 = tilt q u t :=
  ⟨fun _ ne closed conv => ⟨existsUnique_nearest hq ne closed conv,
    fun _ hs _ hp => pythagoras hq conv hs hp⟩, exponential hq hq1⟩

end
end Arche.Lessons.LargeDeviations.Projection
