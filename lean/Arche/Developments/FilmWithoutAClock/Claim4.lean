import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FilmWithoutAClock.Claim4

/-!
Certificate for the claim `m4` of `dev.phys.observers.scale-free.film-without-a-clock`, stated in the
problem "A film that is lawful at half speed". Functions of the time are functions on `ℝ` of which
only the values at `t > 0` are used.
-/

/-- `s(t) = t² (1 + (1/5) sin(2π log₂ t))`. -/
noncomputable def s (t : ℝ) : ℝ := t ^ 2 * (1 + 1 / 5 * Real.sin (2 * Real.pi * Real.logb 2 t))

/-! ### Two and three are enough -/

/-- `log 2` and `log 3` have no common measure, since no power of `2` is a power of `3`. -/
lemma irrational_ratio : Irrational (Real.log 2 / Real.log 3) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨q, hq⟩
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := hq ▸ div_pos h2 h3
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq0).le
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have e : (q.den : ℝ) * Real.log 2 = m * Real.log 3 := by
    have h1 : (q : ℝ) = (m : ℝ) / q.den := by
      rw [Rat.cast_def, hm]; simp
    rw [h1] at hq
    field_simp at hq
    linarith
  rw [← Real.log_pow, ← Real.log_pow] at e
  have e' := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) e
  have e'' : 2 ^ q.den = 3 ^ m := by exact_mod_cast e'
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  rw [← e''] at hodd
  exact (Nat.not_odd_iff_even.2 ((even_two).pow_of_ne_zero q.den_nz)) hodd

/-- A function that never falls and grows by fixed amounts `A` and `B` when `log 2` and `log 3` are
added to the argument is `φ(0) + p x`. -/
lemma affine_of_two_steps {φ : ℝ → ℝ} (hm : Monotone φ) {A B : ℝ}
    (hA : ∀ x, φ (x + Real.log 2) = φ x + A) (hB : ∀ x, φ (x + Real.log 3) = φ x + B) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x, φ x = φ 0 + p * x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ A := by
    have := hm (show (0 : ℝ) ≤ 0 + Real.log 2 by linarith)
    rw [hA] at this
    linarith
  have nstep {c C : ℝ} (h : ∀ x, φ (x + c) = φ x + C) (n : ℤ) (x : ℝ) :
      φ (x + n * c) = φ x + n * C := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at *
      rw [show x + (n + 1) * c = x + n * c + c by ring, h, ih]; ring
    | pred n ih =>
      push_cast at *
      have := h (x + (-n - 1) * c)
      rw [show x + (-n - 1) * c + c = x + -n * c by ring, ih] at this
      linarith
  obtain ⟨p, hp⟩ : ∃ p, p = A / Real.log 2 := ⟨_, rfl⟩
  have hpA : A = p * Real.log 2 := by rw [hp]; field_simp
  have hp0 : 0 ≤ p := hp ▸ div_nonneg hA0 h2.le
  -- `φ x - p x` stays between two bounds
  have bound (x : ℝ) : φ 0 - A ≤ φ x - p * x ∧ φ x - p * x ≤ φ 0 + A := by
    have k1 := Int.floor_le (x / Real.log 2)
    have k2 := Int.lt_floor_add_one (x / Real.log 2)
    generalize ⌊x / Real.log 2⌋ = k at k1 k2
    rw [le_div_iff₀ h2] at k1
    rw [div_lt_iff₀ h2] at k2
    have m1 := hm (show 0 + (k : ℝ) * Real.log 2 ≤ x by linarith)
    have m2 := hm (show x ≤ 0 + ((k + 1 : ℤ) : ℝ) * Real.log 2 by push_cast; linarith)
    rw [nstep hA] at m1 m2
    push_cast at m2
    have p1 := mul_le_mul_of_nonneg_left k1 hp0
    have p2 := mul_le_mul_of_nonneg_left k2.le hp0
    have p3 : p * ((k : ℝ) * Real.log 2) = k * A := by rw [hpA]; ring
    have p4 : p * (((k : ℝ) + 1) * Real.log 2) = k * A + A := by rw [hpA]; ring
    constructor <;> linarith
  -- hence the step for `log 3` belongs to the same `p`
  have hpB : B = p * Real.log 3 := by
    by_contra hne
    have hd : 0 < |B - p * Real.log 3| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (A / |B - p * Real.log 3|)
    rw [div_lt_iff₀ hd] at hn
    have h := nstep hB n 0
    have b := bound (0 + ((n : ℤ) : ℝ) * Real.log 3)
    rw [h] at b
    push_cast at b
    have : |(n : ℝ) * (B - p * Real.log 3)| ≤ A := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, Nat.abs_cast] at this
    linarith
  -- the steps lie densely
  have hdense : Dense (AddSubgroup.closure {Real.log 2, Real.log 3} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 irrational_ratio
  have onG (g : ℝ) (hg : g ∈ AddSubgroup.closure {Real.log 2, Real.log 3}) :
      φ g = φ 0 + p * g := by
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hg
    have e1 := nstep hB n (m * Real.log 2)
    have e2 := nstep hA m 0
    rw [zero_add] at e2
    rw [zsmul_eq_mul, zsmul_eq_mul, e1, e2, hpA, hpB]
    ring
  refine ⟨p, hp0, fun x => le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, hg, hx1, hx2⟩ := hdense.exists_between
      (show x < x + ε / (p + 1) by have : 0 < ε / (p + 1) := by positivity
                                   linarith)
    have h1 := hm hx1.le
    rw [onG g hg] at h1
    have h3 : p * g ≤ p * (x + ε / (p + 1)) := mul_le_mul_of_nonneg_left hx2.le hp0
    have h4 : p * (ε / (p + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, hg, hx1, hx2⟩ := hdense.exists_between
      (show x - ε / (p + 1) < x by have : 0 < ε / (p + 1) := by positivity
                                   linarith)
    have h1 := hm hx2.le
    rw [onG g hg] at h1
    have h3 : p * (x - ε / (p + 1)) ≤ p * g := mul_le_mul_of_nonneg_left hx1.le hp0
    have h4 : p * (ε / (p + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- The same for a positive function of the time, read off with logarithms. -/
lemma power_of_two_three {f : ℝ → ℝ} (hpos : ∀ t, 0 < t → 0 < f t)
    (hmono : ∀ t t', 0 < t → t ≤ t' → f t ≤ f t')
    (h2 : ∀ t t', 0 < t → 0 < t' → f (2 * t) / f t = f (2 * t') / f t')
    (h3 : ∀ t t', 0 < t → 0 < t' → f (3 * t) / f t = f (3 * t') / f t') :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ t, 0 < t → f t = f 1 * t ^ p := by
  have step (n : ℝ) (hn : 0 < n)
      (h : ∀ t t', 0 < t → 0 < t' → f (n * t) / f t = f (n * t') / f t') (x : ℝ) :
      Real.log (f (Real.exp (x + Real.log n))) =
        Real.log (f (Real.exp x)) + Real.log (f (n * 1) / f 1) := by
    have hx := Real.exp_pos x
    rw [← h _ 1 hx one_pos, Real.exp_add, Real.exp_log hn, mul_comm (Real.exp x),
      Real.log_div (hpos _ (by positivity)).ne' (hpos _ hx).ne']
    ring
  obtain ⟨p, hp, h⟩ := affine_of_two_steps (φ := fun x => Real.log (f (Real.exp x)))
    (fun x y hxy => Real.log_le_log (hpos _ (Real.exp_pos x))
      (hmono _ _ (Real.exp_pos x) (Real.exp_le_exp.2 hxy)))
    (step 2 two_pos h2) (step 3 three_pos h3)
  refine ⟨p, hp, fun t ht => ?_⟩
  have := h (Real.log t)
  simp only [Real.exp_log ht, Real.exp_zero] at this
  rw [← Real.exp_log (hpos t ht), this, Real.exp_add, Real.exp_log (hpos 1 one_pos),
    Real.rpow_def_of_pos ht, mul_comm p]

/-! ### The film -/

lemma s_double {t : ℝ} (ht : 0 < t) : s (2 * t) = 4 * s t := by
  rw [s, s, Real.logb_mul (by norm_num) ht.ne', Real.logb_self_eq_one (by norm_num),
    show 2 * Real.pi * (1 + Real.logb 2 t) = 2 * Real.pi * Real.logb 2 t + 2 * Real.pi by ring,
    Real.sin_add_two_pi]
  ring

lemma s_pos {t : ℝ} (ht : 0 < t) : 0 < s t := by
  have := Real.neg_one_le_sin (2 * Real.pi * Real.logb 2 t)
  exact mul_pos (by positivity) (by linarith)

lemma hasDerivAt_s {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (t * (2 + 1 / 5 * (2 * Real.sin (2 * Real.pi * Real.logb 2 t) +
      2 * Real.pi / Real.log 2 * Real.cos (2 * Real.pi * Real.logb 2 t)))) t := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : HasDerivAt (fun t => 2 * Real.pi * Real.logb 2 t)
      (2 * Real.pi * (t⁻¹ / Real.log 2)) t :=
    ((Real.hasDerivAt_log ht.ne').div_const _).const_mul _
  have h := (hasDerivAt_pow 2 t).mul ((h1.sin.const_mul (1 / 5)).const_add 1)
  have e : t * (2 + 1 / 5 * (2 * Real.sin (2 * Real.pi * Real.logb 2 t) +
      2 * Real.pi / Real.log 2 * Real.cos (2 * Real.pi * Real.logb 2 t))) =
      ((2 : ℕ) : ℝ) * t ^ (2 - 1) * (1 + 1 / 5 * Real.sin (2 * Real.pi * Real.logb 2 t)) +
      t ^ 2 * (1 / 5 * (Real.cos (2 * Real.pi * Real.logb 2 t) *
        (2 * Real.pi * (t⁻¹ / Real.log 2)))) := by
    generalize Real.logb 2 t = y
    push_cast
    field_simp
    ring
  rw [e]
  exact h

lemma s_strictMono : StrictMonoOn s (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_s ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_s ht).deriv]
  refine mul_pos ht ?_
  have hlog := Real.log_two_gt_d9
  have hpi := Real.pi_lt_d2
  have hK0 : 0 < 2 * Real.pi / Real.log 2 := by
    have := Real.pi_pos
    have : 0 < Real.log 2 := by linarith
    positivity
  have hK : 2 * Real.pi / Real.log 2 < 9.5 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  generalize 2 * Real.pi / Real.log 2 = K at *
  generalize 2 * Real.pi * Real.logb 2 t = θ
  have h1 := Real.sin_sq_add_cos_sq θ
  have h3 : (2 * Real.sin θ + K * Real.cos θ) ^ 2 < 10 ^ 2 := by
    have e : (2 * Real.sin θ + K * Real.cos θ) ^ 2 + (K * Real.sin θ - 2 * Real.cos θ) ^ 2 =
        4 + K ^ 2 := by linear_combination (4 + K ^ 2) * h1
    nlinarith [sq_nonneg (K * Real.sin θ - 2 * Real.cos θ)]
  have h4 := (abs_lt_of_sq_lt_sq' h3 (by norm_num)).1
  linarith

lemma s_not_power : ¬∃ a p : ℝ, ∀ t, 0 < t → s t = a * t ^ p := by
  rintro ⟨a, p, h⟩
  have e1 : s 1 = 1 := by simp [s]
  have h1 := h 1 one_pos
  rw [Real.one_rpow, mul_one, e1] at h1
  have h2 := h (2 * 1) (by norm_num)
  rw [s_double one_pos, e1, ← h1, mul_one, mul_one, one_mul] at h2
  have hr : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h3 := h _ hr
  have e3 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ p = ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), ← h2,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e3, ← h1, one_mul, s, Real.logb_rpow (by norm_num) (by norm_num),
    show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h3
  have : 0 < ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by positivity
  linarith

/-- Claim `m4`. For the film `s`: `s(2t) = 4 s(t)` for all `t > 0`; `s` grows strictly; it is no
constant times a power; and the ratio `s(3t)/s(t)` is not the same for all `t`. Every positive function
of the time that never falls and for which the ratios `f(2t)/f(t)` and `f(3t)/f(t)` do not depend on
`t` is `f(1) t^p` for some `p ≥ 0`. -/
theorem certificate :
    (∀ t, 0 < t → s (2 * t) = 4 * s t) ∧ StrictMonoOn s (Set.Ioi 0) ∧
    (¬∃ a p : ℝ, ∀ t, 0 < t → s t = a * t ^ p) ∧
    (¬∀ t t', 0 < t → 0 < t' → s (3 * t) / s t = s (3 * t') / s t') ∧
    ∀ f : ℝ → ℝ, (∀ t, 0 < t → 0 < f t) → (∀ t t', 0 < t → t ≤ t' → f t ≤ f t') →
      (∀ t t', 0 < t → 0 < t' → f (2 * t) / f t = f (2 * t') / f t') →
      (∀ t t', 0 < t → 0 < t' → f (3 * t) / f t = f (3 * t') / f t') →
      ∃ p : ℝ, 0 ≤ p ∧ ∀ t, 0 < t → f t = f 1 * t ^ p := by
  refine ⟨fun t => s_double, s_strictMono, s_not_power, fun h3 => ?_,
    fun f => power_of_two_three⟩
  have r (t : ℝ) (ht : 0 < t) : s (2 * t) / s t = 4 := by
    rw [s_double ht, mul_div_cancel_right₀ _ (s_pos ht).ne']
  obtain ⟨p, -, h⟩ := power_of_two_three (f := s) (fun t => s_pos)
    (fun t t' ht htt => s_strictMono.monotoneOn ht (Set.mem_Ioi.2 (ht.trans_le htt)) htt)
    (fun t t' ht ht' => (r t ht).trans (r t' ht').symm) h3
  exact s_not_power ⟨s 1, p, h⟩

end Arche.Developments.FilmWithoutAClock.Claim4
