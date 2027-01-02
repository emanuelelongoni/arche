import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `ana.waves.sign-changes.proof`.

Points `x₁ < ⋯ < x_m < x₁ + 1` are the values `x 0, …, x (m-1)` of a sequence. As in the text, a
sum of slow waves that changes its sign with `f` is built. The points `a_j` are found by counting:
`Chain f p m t` says that `m` changes of sign, starting at `p`, are seen up to `t`, and `a_j` is the
first place after which `j` changes have been seen.
-/

namespace Arche.Lessons.Next.CxWaves.SignChanges

open MeasureTheory Set Filter Topology

/-- The Fourier coefficient `∫₀¹ f(x) e^{-2πinx} dx`. -/
noncomputable def fhat (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (f x : ℂ) * Complex.exp (-(2 * Real.pi * n * x * Complex.I))

/-- `x 0 < ⋯ < x (m-1) < x 0 + 1` are `m` points at which `f` is not `0` and has alternating
signs. -/
def Alternates (f : ℝ → ℝ) (m : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < m, f (x i) ≠ 0) ∧ (∀ i, i + 1 < m → x i < x (i + 1) ∧ f (x i) * f (x (i + 1)) < 0) ∧
    x (m - 1) < x 0 + 1

/-! ### Step 4: sums of slow waves -/

/-- The wave `e_n(x) = e^{2πinx}`. -/
noncomputable def e (n : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * n * x * Complex.I)

/-- The sums of waves `e_n` with `|n| ≤ k`. -/
noncomputable def Slow (k : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {g | ∃ n : ℤ, |n| ≤ k ∧ g = e n}

/-- Waves multiply by adding frequencies. -/
theorem e_mul (m n : ℤ) (x : ℝ) : e m x * e n x = e (m + n) x := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiplication by a sum of `e_{-1}`, `e_0`, `e_1` raises the largest frequency by one. -/
theorem slow_mul {k : ℕ} {g : ℝ → ℂ} (hg : g ∈ Slow k) (α β γ : ℂ) :
    (fun x => g x * (α * e (-1) x + β * e 0 x + γ * e 1 x)) ∈ Slow (k + 1) := by
  have gen (n : ℤ) (hn : |n| ≤ (k + 1 : ℕ)) : e n ∈ Slow (k + 1) :=
    Submodule.subset_span ⟨n, hn, rfl⟩
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨n, hn, rfl⟩ := h
    rw [abs_le] at hn
    have h : (fun x => e n x * (α * e (-1) x + β * e 0 x + γ * e 1 x)) =
        α • e (n + -1) + β • e (n + 0) + γ • e (n + 1) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← e_mul]
      ring
    rw [h]
    refine add_mem (add_mem ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (gen _ (by rw [abs_le]; push_cast; omega))
  | zero =>
    convert (Slow (k + 1)).zero_mem using 1
    funext x
    simp
  | add g h _ _ ihg ihh =>
    convert add_mem ihg ihh using 1
    funext x
    simp only [Pi.add_apply]
    ring
  | smul c g _ ih =>
    convert Submodule.smul_mem _ c ih using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The product of two sines contains only the frequencies `-1`, `0`, `1`. -/
theorem two_sines (a b x : ℝ) :
    ((Real.sin (Real.pi * (x - a)) * Real.sin (Real.pi * (x - b)) : ℝ) : ℂ) =
      (-(1 / 4) * Complex.exp (Real.pi * (a + b) * Complex.I)) * e (-1) x +
        (Real.cos (Real.pi * (a - b)) / 2 : ℝ) * e 0 x +
        (-(1 / 4) * Complex.exp (-(Real.pi * (a + b)) * Complex.I)) * e 1 x := by
  have h : Real.sin (Real.pi * (x - a)) * Real.sin (Real.pi * (x - b)) =
      1 / 2 * (Real.cos (Real.pi * (a - b)) - Real.cos (2 * Real.pi * x - Real.pi * (a + b))) := by
    have h₁ : Real.pi * (a - b) = Real.pi * (x - b) - Real.pi * (x - a) := by ring
    have h₂ : 2 * Real.pi * x - Real.pi * (a + b) = Real.pi * (x - b) + Real.pi * (x - a) := by
      ring
    rw [h₁, h₂, Real.cos_sub, Real.cos_add]
    ring
  have h₀ : e 0 x = 1 := by simp [e]
  have h₁ : Complex.exp (Real.pi * (a + b) * Complex.I) * e (-1) x =
      Complex.exp (-(2 * Real.pi * x - Real.pi * (a + b)) * Complex.I) := by
    rw [e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h₂ : Complex.exp (-(Real.pi * (a + b)) * Complex.I) * e 1 x =
      Complex.exp ((2 * Real.pi * x - Real.pi * (a + b)) * Complex.I) := by
    rw [e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, h₀]
  push_cast
  have hcos : Complex.cos (2 * Real.pi * x - Real.pi * (a + b)) =
      (Complex.exp ((2 * Real.pi * x - Real.pi * (a + b)) * Complex.I) +
        Complex.exp (-(2 * Real.pi * x - Real.pi * (a + b)) * Complex.I)) / 2 := rfl
  rw [hcos]
  linear_combination (1 / 4) * h₁ + (1 / 4) * h₂

/-- Step 4: a product of `2k` sines is a sum of waves `e_n` with `|n| ≤ k`. -/
theorem slow_prod (a : ℕ → ℝ) (k : ℕ) :
    (fun x => ((∏ j ∈ Finset.range (2 * k), Real.sin (Real.pi * (x - a j)) : ℝ) : ℂ)) ∈
      Slow k := by
  induction k with
  | zero =>
    refine Submodule.subset_span ⟨0, by simp, ?_⟩
    funext x
    simp [e]
  | succ k ih =>
    convert slow_mul ih _ _ _ using 1
    funext x
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      mul_assoc, Complex.ofReal_mul, two_sines (a (2 * k)) (a (2 * k + 1)) x]

/-- A function without slow waves is perpendicular to every sum of slow waves. -/
theorem slow_perp {f : ℝ → ℝ} (hf : Continuous f) {N k : ℕ} (hk : k ≤ N)
    (h : ∀ n : ℤ, |n| ≤ N → fhat f n = 0) {g : ℝ → ℂ} (hg : g ∈ Slow k) :
    Continuous g ∧ ∫ x in (0 : ℝ)..1, (f x : ℂ) * g x = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, hn, rfl⟩ := hg
    refine ⟨by unfold e; fun_prop, ?_⟩
    have := h (-n) (by rw [abs_neg]; exact hn.trans (by exact_mod_cast hk))
    rw [← this, fhat]
    congr 1
    funext x
    rw [e]
    congr 2
    push_cast
    ring
  | zero => exact ⟨continuous_const, by simp⟩
  | add g g' _ _ ih ih' =>
    refine ⟨ih.1.add ih'.1, ?_⟩
    have c : Continuous fun x => (f x : ℂ) := Complex.continuous_ofReal.comp hf
    have i₁ : IntervalIntegrable (fun x => (f x : ℂ) * g x) volume 0 1 :=
      (c.mul ih.1).intervalIntegrable _ _
    have i₂ : IntervalIntegrable (fun x => (f x : ℂ) * g' x) volume 0 1 :=
      (c.mul ih'.1).intervalIntegrable _ _
    simp only [Pi.add_apply, mul_add]
    rw [intervalIntegral.integral_add i₁ i₂, ih.2, ih'.2, add_zero]
  | smul c g _ ih =>
    refine ⟨ih.1.const_smul c, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    rw [intervalIntegral.integral_const_mul, ih.2, mul_zero]

/-! ### Steps 2 and 3: counting the changes of sign -/

/-- From `p` on, `m` changes of sign are seen up to `t`, beginning with a positive value. -/
def Chain (f : ℝ → ℝ) (p : ℝ) (m : ℕ) (t : ℝ) : Prop :=
  ∃ y : ℕ → ℝ, y 0 = p ∧ (∀ i < m, y i < y (i + 1)) ∧ y m ≤ t ∧ ∀ i ≤ m, 0 < (-1) ^ i * f (y i)

/-- Later one sees at least as many changes. -/
theorem Chain.mono {f : ℝ → ℝ} {p : ℝ} {m : ℕ} {s t : ℝ} (h : Chain f p m s) (hst : s ≤ t) :
    Chain f p m t := by
  obtain ⟨y, h₀, h₁, h₂, h₃⟩ := h
  exact ⟨y, h₀, h₁, h₂.trans hst, h₃⟩

/-- If `m` changes are seen, so are fewer. -/
theorem Chain.anti {f : ℝ → ℝ} {p : ℝ} {m k : ℕ} {t : ℝ} (h : Chain f p m t) (hk : k ≤ m) :
    Chain f p k t := by
  induction hk with
  | refl => exact h
  | step _ ih =>
    obtain ⟨y, h₀, h₁, h₂, h₃⟩ := h
    exact ih ⟨y, h₀, fun i hi => h₁ i (by omega), ((h₁ _ (by omega)).le).trans h₂,
      fun i hi => h₃ i (by omega)⟩

/-- A chain begins at `p`. -/
theorem Chain.start_le {f : ℝ → ℝ} {p : ℝ} {m : ℕ} {t : ℝ} (h : Chain f p m t) : p ≤ t := by
  obtain ⟨y, h₀, -, h₂, -⟩ := h.anti (Nat.zero_le m)
  rwa [h₀] at h₂

/-- If the value at `t` has the other sign, one more change is seen. -/
theorem Chain.extend {f : ℝ → ℝ} {p : ℝ} {m : ℕ} {t : ℝ} (h : Chain f p m t)
    (ht : (-1) ^ m * f t < 0) : Chain f p (m + 1) t := by
  obtain ⟨y, h₀, h₁, h₂, h₃⟩ := h
  have hne : y m ≠ t := by
    rintro rfl
    exact lt_asymm ht (h₃ m le_rfl)
  refine ⟨fun i => if i ≤ m then y i else t, by simp [h₀], fun i hi => ?_, by simp,
    fun i hi => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [hi.le, Nat.succ_le_iff.2 hi, ite_true]
      exact h₁ i hi
    · simpa using lt_of_le_of_ne h₂ hne
  · rcases Nat.le_succ_iff.1 hi with hi | rfl
    · simp only [hi, ite_true]
      exact h₃ i hi
    · simp only [Nat.succ_eq_add_one, Nat.not_succ_le_self, ite_false, pow_succ]
      linarith

/-- The sign of a product of which the first `c` factors are positive and the others negative. -/
theorem sign_prod (s : ℕ → ℝ) {c K : ℕ} (hc : c ≤ K) (h₁ : ∀ j < c, 0 < s j)
    (h₂ : ∀ j, c ≤ j → j < K → s j < 0) : 0 < (-1) ^ (K - c) * ∏ j ∈ Finset.range K, s j := by
  induction K, hc using Nat.le_induction with
  | base =>
    simpa using Finset.prod_pos fun j hj => h₁ j (Finset.mem_range.1 hj)
  | succ K hK ih =>
    have := ih fun j hj hj' => h₂ j hj (by omega)
    rw [Finset.prod_range_succ, Nat.sub_add_comm hK, pow_succ]
    nlinarith [mul_pos this (neg_pos.2 (h₂ K hK (by omega)))]

/-- Steps 2 to 5: if `f(p) > 0`, then `2N + 2` changes of sign are seen from `p` to `p + 1`. -/
theorem many_changes {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) {N : ℕ}
    (h : ∀ n : ℤ, |n| ≤ N → fhat f n = 0) {p : ℝ} (hfp : 0 < f p) :
    Chain f p (2 * N + 2) (p + 1) := by
  classical
  by_contra hno
  have h0 (t : ℝ) (ht : p ≤ t) : Chain f p 0 t :=
    ⟨fun _ => p, rfl, by simp, ht, fun i hi => by simpa [Nat.le_zero.1 hi] using hfp⟩
  -- the number of changes seen up to `t`
  let c : ℝ → ℕ := fun t => Nat.findGreatest (fun m => Chain f p m t) (2 * N + 1)
  have c_spec (t : ℝ) (ht : p ≤ t) : Chain f p (c t) t :=
    Nat.findGreatest_spec (P := fun m => Chain f p m t) (Nat.zero_le _) (h0 t ht)
  have c_max (t : ℝ) (ht : t ≤ p + 1) (m : ℕ) (hm : Chain f p m t) : m ≤ c t := by
    refine Nat.le_findGreatest ?_ hm
    by_contra hlt
    exact hno ((hm.mono ht).anti (by omega))
  have c_iff (t : ℝ) (h₁ : p ≤ t) (h₂ : t ≤ p + 1) (m : ℕ) : Chain f p m t ↔ m ≤ c t :=
    ⟨c_max t h₂ m, fun hm => (c_spec t h₁).anti hm⟩
  -- up to `t` the function has the sign of the number of changes
  have c_sign (t : ℝ) (h₁ : p ≤ t) (h₂ : t ≤ p + 1) : 0 ≤ (-1) ^ c t * f t := by
    by_contra hlt
    have := c_max t h₂ _ ((c_spec t h₁).extend (not_le.1 hlt))
    omega
  -- the whole number of changes is even
  obtain ⟨k, hk⟩ : ∃ k, c (p + 1) = 2 * k := by
    rcases Nat.even_or_odd (c (p + 1)) with he | ho
    · obtain ⟨k, hk⟩ := he
      exact ⟨k, by omega⟩
    · have := c_sign (p + 1) (by linarith) le_rfl
      rw [ho.neg_one_pow, hp p] at this
      linarith
  have hkN : k ≤ N := by
    have : c (p + 1) ≤ 2 * N + 1 := Nat.findGreatest_le _
    omega
  -- the places where the sign changes
  let a : ℕ → ℝ := fun j => sInf {t | Chain f p (j + 1) t}
  have bdd (j : ℕ) : BddBelow {t | Chain f p (j + 1) t} := ⟨p, fun t ht => ht.start_le⟩
  have a_after (j : ℕ) (hj : j < 2 * k) (t : ℝ) (ht : a j < t) : Chain f p (j + 1) t := by
    have hne : {t | Chain f p (j + 1) t}.Nonempty :=
      ⟨p + 1, (c_iff _ (by linarith) le_rfl _).2 (by omega)⟩
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
    exact Chain.mono hs hst.le
  have a_before (j : ℕ) (t : ℝ) (ht : t < a j) : ¬ Chain f p (j + 1) t :=
    fun hc => not_le.2 ht (csInf_le (bdd j) hc)
  have a_mem (j : ℕ) (hj : j < 2 * k) : p ≤ a j ∧ a j ≤ p + 1 := by
    have hc : Chain f p (j + 1) (p + 1) := (c_iff _ (by linarith) le_rfl _).2 (by omega)
    exact ⟨le_csInf ⟨_, hc⟩ fun t ht => Chain.start_le ht, csInf_le (bdd j) hc⟩
  -- the detector
  let q : ℝ → ℝ := fun x => ∏ j ∈ Finset.range (2 * k), Real.sin (Real.pi * (x - a j))
  have hq : Continuous q := by
    refine continuous_finsetProd _ fun j _ => ?_
    fun_prop
  have hpi := Real.pi_pos
  have q_sign (t : ℝ) (h₁ : p < t) (h₂ : t < p + 1) (ha : ∀ j < 2 * k, t ≠ a j) :
      0 < (-1) ^ c t * q t := by
    have hct : c t ≤ 2 * k := by
      rw [← hk]
      exact c_max _ le_rfl _ ((c_spec t h₁.le).mono h₂.le)
    have key := sign_prod (fun j => Real.sin (Real.pi * (t - a j))) hct (fun j hj => ?_)
      (fun j hj hj' => ?_)
    · have e₁ : (-1 : ℝ) ^ (2 * k - c t) = (-1) ^ c t := by
        have : (-1 : ℝ) ^ (2 * k - c t) * (-1) ^ c t = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hct, pow_mul]
          simp
        rcases neg_one_pow_eq_or ℝ (c t) with e | e <;> rw [e] at this ⊢ <;> linarith
      rwa [e₁] at key
    · have hm := a_mem j (by omega)
      have hlt : a j < t := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (ha j (by omega)).symm
        exact a_before j t hlt ((c_iff t h₁.le h₂.le _).2 (by omega))
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (by linarith)) (by nlinarith)
    · have hm := a_mem j hj'
      have hlt : t < a j := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (ha j hj')
        have := (c_iff t h₁.le h₂.le _).1 (a_after j hj' t hlt)
        omega
      exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hpi (by linarith))
        (by nlinarith)
  -- Step 5: the product has one sign
  have fq_nonneg (t : ℝ) (h₁ : p < t) (h₂ : t < p + 1) : 0 ≤ f t * q t := by
    by_cases ha : ∀ j < 2 * k, t ≠ a j
    · have := mul_nonneg (c_sign t h₁.le h₂.le) (q_sign t h₁ h₂ ha).le
      have e₁ : (-1 : ℝ) ^ c t * (-1) ^ c t = 1 := by
        rw [← mul_pow]
        simp
      calc (0 : ℝ) ≤ _ := this
        _ = (-1 : ℝ) ^ c t * (-1) ^ c t * (f t * q t) := by ring
        _ = f t * q t := by rw [e₁, one_mul]
    · push Not at ha
      obtain ⟨j, hj, rfl⟩ := ha
      have : q (a j) = 0 := Finset.prod_eq_zero (Finset.mem_range.2 hj) (by simp)
      rw [this, mul_zero]
  -- its integral is `0`
  have hper : ∫ x in p..p + 1, f x * q x = 0 := by
    have hz := (slow_perp hf hkN h (slow_prod a k)).2
    have hz' : ∫ x in (0 : ℝ)..1, f x * q x = 0 := by
      have : ((∫ x in (0 : ℝ)..1, f x * q x : ℝ) : ℂ) = 0 := by
        rw [← intervalIntegral.integral_ofReal, ← hz]
        congr 1
        funext x
        simp only [q, Complex.ofReal_mul]
      exact_mod_cast this
    have hqp : Function.Periodic (fun x => f x * q x) 1 := by
      intro x
      have e₁ : q (x + 1) = q x := by
        have (j : ℕ) : Real.sin (Real.pi * (x + 1 - a j)) = -1 * Real.sin (Real.pi * (x - a j)) := by
          rw [show Real.pi * (x + 1 - a j) = Real.pi * (x - a j) + Real.pi by ring,
            Real.sin_add_pi, neg_one_mul]
        simp only [q, this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pow_mul]
        simp
      simp only [hp x, e₁]
    have := hqp.intervalIntegral_add_eq p 0
    rw [zero_add] at this
    rw [this, hz']
  -- but near `p` there is a point where the product is positive
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ : ∃ t, p < t ∧ t < p + 1 ∧ 0 < f t ∧ ∀ j < 2 * k, t ≠ a j := by
    have ev : ∀ᶠ t in 𝓝[>] p, 0 < f t :=
      (hf.tendsto p).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hfp)
    have ev₂ : ∀ᶠ t in 𝓝[>] p, t < p + 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
    have ev₃ : ∀ᶠ t in 𝓝[>] p, ∀ j ∈ Finset.range (2 * k), t ≠ a j := by
      rw [Filter.eventually_all_finset]
      intro j _
      rcases eq_or_ne (a j) p with e₁ | e₁
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [e₁]
        exact ne_of_gt ht
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e₁.symm)
    have ev₀ : ∀ᶠ t in 𝓝[>] p, p < t := self_mem_nhdsWithin
    obtain ⟨t, h₁, h₂, h₃, h₄⟩ := (ev₀.and (ev₂.and (ev.and ev₃))).exists
    exact ⟨t, h₁, h₂, h₃, fun j hj => h₄ j (Finset.mem_range.2 hj)⟩
  have hqt : q t ≠ 0 := fun h0 => by
    have := q_sign t h₁ h₂ h₄
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hcont : Continuous fun x => f x * q x := hf.mul hq
  have closed (x : ℝ) (hx : x ∈ Icc p (p + 1)) : 0 ≤ f x * q x := by
    have hcl : Icc p (p + 1) ⊆ {x | 0 ≤ f x * q x} := by
      rw [← closure_Ioo (by linarith : p ≠ p + 1)]
      exact closure_minimal (fun x hx => fq_nonneg x hx.1 hx.2)
        (isClosed_le continuous_const hcont)
    exact hcl hx
  have : 0 < ∫ x in p..p + 1, f x * q x :=
    intervalIntegral.integral_pos (by linarith) hcont.continuousOn
      (fun x hx => closed x (Ioc_subset_Icc_self hx))
      ⟨t, ⟨h₁.le, h₂.le⟩, lt_of_le_of_ne (fq_nonneg t h₁ h₂) (mul_ne_zero h₃.ne' hqt).symm⟩
  exact this.ne' hper

/-- Step 1: `f` takes a positive value. -/
theorem exists_pos_value {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (hne : ∃ x, f x ≠ 0) (h : fhat f 0 = 0) : ∃ p, 0 < f p := by
  by_contra! hle
  obtain ⟨x, hx⟩ := hne
  have hi : ∫ y in (0 : ℝ)..1, f y = 0 := by
    have : ((∫ y in (0 : ℝ)..1, f y : ℝ) : ℂ) = 0 := by
      rw [← intervalIntegral.integral_ofReal, ← h, fhat]
      simp
    exact_mod_cast this
  obtain ⟨y, hy, e₁⟩ := hp.exists_mem_Ico₀ one_pos x
  have := intervalIntegral.integral_pos (f := fun y => -f y) one_pos hf.neg.continuousOn
    (fun y _ => neg_nonneg.2 (hle y))
    ⟨y, Ico_subset_Icc_self hy, neg_pos.2 (lt_of_le_of_ne (hle y) (e₁ ▸ hx))⟩
  rw [intervalIntegral.integral_neg, hi, neg_zero] at this
  exact lt_irrefl _ this

/-- There are even `2N + 3` points: a last one can be put just before `x₁ + 1`. -/
theorem points {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) (hne : ∃ x, f x ≠ 0)
    {N : ℕ} (h : ∀ n : ℤ, |n| ≤ N → fhat f n = 0) : ∃ x, Alternates f (2 * N + 3) x := by
  obtain ⟨p, hfp⟩ := exists_pos_value hf hp hne (h 0 (by simp))
  obtain ⟨y, h₀, h₁, h₂, h₃⟩ := many_changes hf hp h hfp
  have hlast : y (2 * N + 1) < p + 1 := (h₁ (2 * N + 1) (by omega)).trans_le h₂
  obtain ⟨r, hr₁, hr₂, hr₃⟩ : ∃ r, y (2 * N + 1) < r ∧ r < p + 1 ∧ 0 < f r := by
    have hfp' : 0 < f (p + 1) := by rwa [hp p]
    have ev : ∀ᶠ t in 𝓝[<] (p + 1), 0 < f t :=
      (hf.tendsto _).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hfp')
    have ev₂ : ∀ᶠ t in 𝓝[<] (p + 1), y (2 * N + 1) < t :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlast)
    have ev₀ : ∀ᶠ t in 𝓝[<] (p + 1), t < p + 1 := self_mem_nhdsWithin
    obtain ⟨r, hr₂, hr₁, hr₃⟩ := (ev₀.and (ev₂.and ev)).exists
    exact ⟨r, hr₁, hr₂, hr₃⟩
  let x : ℕ → ℝ := fun i => if i ≤ 2 * N + 1 then y i else r
  have hs (i : ℕ) (hi : i < 2 * N + 3) : 0 < (-1) ^ i * f (x i) := by
    rcases Nat.lt_or_ge (2 * N + 1) i with hlt | hge
    · obtain rfl : i = 2 * (N + 1) := by omega
      simp only [x, not_le.2 hlt, ite_false, pow_mul]
      simpa using hr₃
    · simp only [x, hge, ite_true]
      exact h₃ i (by omega)
  refine ⟨x, fun i hi h0 => ?_, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · have := hs i hi
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · rcases Nat.lt_or_ge (2 * N + 1) (i + 1) with hlt | hge
    · obtain rfl : i = 2 * N + 1 := by omega
      simpa [x] using hr₁
    · simp only [x, hge, (Nat.le_succ i).trans hge, ite_true]
      exact h₁ i (by omega)
  · have := mul_pos (hs i (by omega)) (hs (i + 1) hi)
    have e₁ : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by
      rw [← mul_pow]
      simp
    have e₂ : (-1 : ℝ) ^ i * f (x i) * ((-1) ^ (i + 1) * f (x (i + 1))) =
        -(((-1 : ℝ) ^ i * (-1) ^ i) * (f (x i) * f (x (i + 1)))) := by ring
    rw [e₂, e₁, one_mul] at this
    linarith
  · simpa [x, h₀] using hr₂

/-- Leaving out the last point. -/
theorem Alternates.fewer {f : ℝ → ℝ} {m : ℕ} {x : ℕ → ℝ} (h : Alternates f (m + 2) x) :
    Alternates f (m + 1) x := by
  refine ⟨fun i hi => h.1 i (by omega), fun i hi => h.2.1 i (by omega), ?_⟩
  exact ((h.2.1 m (by omega)).1).trans h.2.2

/-! ### The function `cos(2π(N+1)x)` -/

/-- The integral of a wave over a period. -/
theorem integral_e {n : ℤ} (hn : n ≠ 0) : ∫ x in (0 : ℝ)..1, e n x = 0 := by
  have hc : (2 * Real.pi * n * Complex.I : ℂ) ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have := Real.pi_ne_zero
    simp [*]
  have h (x : ℝ) : e n x = Complex.exp ((2 * Real.pi * n * Complex.I : ℂ) * x) := by
    rw [e]
    congr 1
    ring
  simp only [h]
  rw [integral_exp_mul_complex hc, show (2 * Real.pi * n * Complex.I : ℂ) * ((1 : ℝ) : ℂ) =
    n * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- The slow coefficients of `cos(2π(N+1)x)` are `0`. -/
theorem cos_coeff (N : ℕ) (n : ℤ) (hn : |n| ≤ N) :
    fhat (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) n = 0 := by
  rw [abs_le] at hn
  have h (x : ℝ) : ((Real.cos (2 * Real.pi * (N + 1) * x) : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * n * x * Complex.I)) =
      1 / 2 * e (N + 1 - n) x + 1 / 2 * e (-(N + 1) - n) x := by
    rw [Complex.ofReal_cos, Complex.cos, e, e, div_mul_eq_mul_div, add_mul, ← Complex.exp_add,
      ← Complex.exp_add, add_div]
    congr 1
    · rw [div_eq_inv_mul, one_div]
      congr 2
      push_cast
      ring
    · rw [div_eq_inv_mul, one_div]
      congr 2
      push_cast
      ring
  have c (n : ℤ) : Continuous fun x => 1 / 2 * e n x := by unfold e; fun_prop
  rw [fhat]
  simp only [h]
  rw [intervalIntegral.integral_add ((c _).intervalIntegrable _ _) ((c _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_e (by omega), integral_e (by omega)]
  simp

/-- On the arc with the number `⌊u + 1/2⌋` the cosine of `πu` has the sign of that number. -/
theorem cos_arc (u : ℝ) : ∃ s : ℝ, 0 ≤ s ∧ Real.cos (Real.pi * u) = (-1) ^ ⌊u + 1 / 2⌋ * s := by
  have h₁ := Int.floor_le (u + 1 / 2)
  have h₂ := Int.lt_floor_add_one (u + 1 / 2)
  have hpi := Real.pi_pos
  refine ⟨Real.cos (Real.pi * u - ⌊u + 1 / 2⌋ * Real.pi), Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [Real.cos_sub_int_mul_pi, ← mul_assoc, ← mul_zpow]
  simp

/-- For `cos(2π(N+1)x)` there are no `2N + 4` points. -/
theorem cos_few (N : ℕ) :
    ¬ ∃ x, Alternates (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) (2 * N + 4) x := by
  rintro ⟨x, -, h₁, h₂⟩
  let u : ℕ → ℝ := fun i => 2 * (N + 1) * x i
  have hN : (0 : ℝ) < 2 * (N + 1) := by positivity
  have hcos (i : ℕ) : Real.cos (2 * Real.pi * (N + 1) * x i) = Real.cos (Real.pi * u i) := by
    congr 1
    simp only [u]
    ring
  -- each point lies on a later arc than the one before
  have step (i : ℕ) (hi : i + 1 < 2 * N + 4) : ⌊u i + 1 / 2⌋ + 1 ≤ ⌊u (i + 1) + 1 / 2⌋ := by
    obtain ⟨hlt, hneg⟩ := h₁ i hi
    have hle : ⌊u i + 1 / 2⌋ ≤ ⌊u (i + 1) + 1 / 2⌋ :=
      Int.floor_le_floor (by have := mul_lt_mul_of_pos_left hlt hN; simp only [u]; linarith)
    refine Int.add_one_le_iff.2 (lt_of_le_of_ne hle fun heq => ?_)
    obtain ⟨s, hs, e₁⟩ := cos_arc (u i)
    obtain ⟨s', hs', e₂⟩ := cos_arc (u (i + 1))
    simp only [hcos] at hneg
    rw [e₁, e₂, ← heq] at hneg
    have e₃ : (-1 : ℝ) ^ ⌊u i + 1 / 2⌋ * (-1) ^ ⌊u i + 1 / 2⌋ = 1 := by
      rw [← mul_zpow]
      simp
    have e₄ : (-1 : ℝ) ^ ⌊u i + 1 / 2⌋ * s * ((-1) ^ ⌊u i + 1 / 2⌋ * s') = s * s' := by
      linear_combination s * s' * e₃
    rw [e₄] at hneg
    exact absurd hneg (not_lt.2 (mul_nonneg hs hs'))
  have total (i : ℕ) (hi : i < 2 * N + 4) : ⌊u 0 + 1 / 2⌋ + i ≤ ⌊u i + 1 / 2⌋ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := step i hi
      push_cast
      omega
  have last := total (2 * N + 3) (by omega)
  have hle : ⌊u (2 * N + 3) + 1 / 2⌋ ≤ ⌊u 0 + 1 / 2⌋ + (2 * N + 2 : ℤ) := by
    have e₁ : u 0 + 1 / 2 + ((2 * N + 2 : ℤ) : ℝ) = 2 * (N + 1) * (x 0 + 1) + 1 / 2 := by
      simp only [u]
      push_cast
      ring
    rw [← Int.floor_add_intCast, e₁]
    refine Int.floor_le_floor ?_
    have : x (2 * N + 3) < x 0 + 1 := h₂
    have := mul_lt_mul_of_pos_left this hN
    simp only [u]
    linarith
  push_cast at last
  omega

/-- `ana.waves.sign-changes`. A continuous function with period `1`, not `0`, without waves of
frequency `|n| ≤ N` has `2N + 2` points `x₁ < ⋯ < x_{2N+2} < x₁ + 1` with alternating signs. It even
has `2N + 3` such points. The function `cos(2π(N+1)x)` satisfies the assumptions and has no `2N + 4`
such points, so `2N + 2` is the largest possible even number, but not the largest number. -/
theorem sign_changes (N : ℕ) :
    (∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 → (∃ x, f x ≠ 0) →
      (∀ n : ℤ, |n| ≤ N → fhat f n = 0) →
      (∃ x, Alternates f (2 * N + 2) x) ∧ ∃ x, Alternates f (2 * N + 3) x) ∧
    (Continuous (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) ∧
      Function.Periodic (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) 1 ∧
      (∃ x, Real.cos (2 * Real.pi * (N + 1) * x) ≠ 0) ∧
      (∀ n : ℤ, |n| ≤ N → fhat (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) n = 0) ∧
      (∃ x, Alternates (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) (2 * N + 3) x) ∧
      ¬ ∃ x, Alternates (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) (2 * N + 4) x) := by
  have hc : Continuous (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) := by fun_prop
  have hp : Function.Periodic (fun x => Real.cos (2 * Real.pi * (N + 1) * x)) 1 := by
    intro x
    have h : 2 * Real.pi * (N + 1) * (x + 1) =
        2 * Real.pi * (N + 1) * x + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [h, Real.cos_add_nat_mul_two_pi]
  have h0 : ∃ x, Real.cos (2 * Real.pi * (N + 1) * x) ≠ 0 := ⟨0, by simp⟩
  refine ⟨fun f hf hfp hne h => ?_, hc, hp, h0, cos_coeff N, points hc hp h0 (cos_coeff N),
    cos_few N⟩
  obtain ⟨x, hx⟩ := points hf hfp hne h
  exact ⟨⟨x, hx.fewer⟩, x, hx⟩

end Arche.Lessons.Next.CxWaves.SignChanges
