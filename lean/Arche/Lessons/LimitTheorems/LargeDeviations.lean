import Mathlib

open Real Filter Finset
open scoped Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.LargeDeviations

def mass (p : ℝ) (n k : ℕ) := p^k * (1-p)^(n-k) * n.choose k
def tail (p a : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1) with a*n ≤ (k : ℕ), mass p n k
def D (p a : ℝ) := a * log (a/p) + (1-a) * log ((1-a)/(1-p))

variable {p a : ℝ}

lemma total (p : ℝ) (n : ℕ) : ∑ k ∈ range (n+1), mass p n k = 1 := by
  unfold mass
  rw [← add_pow]
  simp

lemma nn (hp : 0 < p) (hp' : p < 1) (n k : ℕ) : 0 ≤ mass p n k := by
  unfold mass
  have := sub_pos.mpr hp'
  positivity

lemma rate (hp : 0 < p) (ha : p < a) (ha' : a < 1) : 0 < D p a := by
  have h := hp.trans ha
  have b := sub_pos.mpr ha'
  have c := sub_pos.mpr (ha.trans ha')
  have l := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hp h)
    ((div_lt_one h).mpr ha).ne) h
  have r := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos c b)
    ((one_lt_div b).mpr (by linarith)).ne') b
  rw [log_div hp.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at l
  rw [log_div c.ne' b.ne', mul_sub, mul_sub, mul_div_cancel₀ _ b.ne'] at r
  rw [D, log_div h.ne' hp.ne', log_div b.ne' c.ne']
  linarith

lemma tilt (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1)
    {k n : ℕ} (hk : k ≤ n) :
    mass p n k = exp (-(n:ℝ)*D p a + (k-a*n) *
      (log (p/a) - log ((1-p)/(1-a)))) * mass a n k := by
  have b := sub_pos.mpr ha'
  have c := sub_pos.mpr hp'
  have he : -(n:ℝ)*D p a + (k-a*n) * (log (p/a) - log ((1-p)/(1-a))) =
      k * log (p/a) + (↑(n-k) : ℝ) * log ((1-p)/(1-a)) := by
    rw [D, Nat.cast_sub hk, log_div hp.ne' ha.ne', log_div c.ne' b.ne',
      log_div ha.ne' hp.ne', log_div b.ne' c.ne']
    ring
  rw [he, exp_add, exp_natCast_mul, exp_natCast_mul, exp_log (div_pos hp ha),
    exp_log (div_pos c b), div_pow, div_pow]
  unfold mass
  field_simp

lemma upper (hp : 0 < p) (ha : p < a) (ha' : a < 1) (n : ℕ) :
    tail p a n ≤ exp (-(n:ℝ)*D p a) := by
  have h := hp.trans ha
  have b := sub_pos.mpr ha'
  unfold tail
  calc
    _ ≤ ∑ k ∈ range (n+1) with a*n ≤ (k : ℕ), exp (-(n:ℝ)*D p a) * mass a n k := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk, hka⟩ := mem_filter.mp hk
      rw [tilt hp (ha.trans ha') h ha' (Nat.le_of_lt_succ (mem_range.mp hk))]
      apply mul_le_mul_of_nonneg_right _ (nn h ha' n k)
      apply exp_le_exp.mpr
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hka)
        (sub_nonpos.mpr ((log_neg (div_pos hp h) ((div_lt_one h).mpr ha)).le.trans
          (log_pos ((one_lt_div b).mpr (by linarith))).le)))
    _ ≤ ∑ k ∈ range (n+1), exp (-(n:ℝ)*D p a) * mass a n k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
        mul_nonneg (exp_pos _).le (nn h ha' n k)
    _ = _ := by rw [← mul_sum, total, mul_one]

lemma adjacent (p : ℝ) {j n : ℕ} (hj : j < n) :
    mass p n (j+1) * ((j+1:ℝ)*(1-p)) = mass p n j * ((n-j:ℝ)*p) := by
  have hc : (n.choose (j+1) : ℝ) * (j+1) = n.choose j * ((n-j:ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  rw [Nat.cast_sub hj.le] at hc
  unfold mass
  rw [pow_succ, show n-j = n-(j+1)+1 by omega, pow_succ]
  linear_combination p^(j+1) * (1-p)^(n-(j+1)+1) * hc

lemma mode {n k : ℕ} (hn : k < n) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) (eq : b*n = k) :
    1 ≤ ((n:ℝ)+1) * mass b n k := by
  have step (j : ℕ) (hj : j < n) :
      (j < k → mass b n j ≤ mass b n (j+1)) ∧
      (k ≤ j → mass b n (j+1) ≤ mass b n j) := by
    have pos : 0 < ((j:ℝ)+1)*(1-b) := mul_pos (by positivity) (by linarith)
    constructor
    · intro h
      apply le_of_mul_le_mul_right _ pos
      rw [adjacent b hj]
      apply mul_le_mul_of_nonneg_left _ (nn hb hb' _ _)
      have : (j:ℝ)+1 ≤ k := by exact_mod_cast h
      nlinarith
    · intro h
      apply le_of_mul_le_mul_right _ pos
      rw [adjacent b hj]
      apply mul_le_mul_of_nonneg_left _ (nn hb hb' _ _)
      have : (k:ℝ) ≤ j := by exact_mod_cast h
      nlinarith
  have most (j : ℕ) (hj : j ≤ n) : mass b n j ≤ mass b n k := by
    rcases le_total j k with h | h
    · clear hj
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih => exact ((step j (by omega)).1 hj).trans ih
    · induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ((step j (by omega)).2 (by omega)).trans (by apply ih; omega)
  have hs := sum_le_sum (s := range (n+1)) fun j hj =>
    most j (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa [total] using hs



lemma lower (hp : 0 < p) (hp' : p < 1) {n k : ℕ} (hn : k < n)
    (hak : a*n ≤ k) {b : ℝ} (hb : 0 < b) (hb' : b < 1) (eq : b*n = k) :
    exp (-(n:ℝ)*D p b) / (n+1) ≤ tail p a n := by
  have h := mode hn hb hb' eq
  calc
    _ ≤ mass p n k := by
      rw [tilt hp hp' hb hb' hn.le, eq, sub_self, zero_mul, add_zero]
      apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      nlinarith [mul_le_mul_of_nonneg_left h (exp_pos (-(n:ℝ)*D p b)).le]
    _ ≤ _ := single_le_sum (f := mass p n) (fun j _ => nn hp hp' _ _)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hak⟩)

/-- prob.limits.large-deviations.proof. The success count is represented by its binomial law. -/
theorem deviations (hp : 0 < p) (ha : p < a) (ha' : a < 1) :
    0 < D p a ∧ (∀ n : ℕ, 1 ≤ n → tail p a n ≤ exp (-(n:ℝ)*D p a)) ∧
    Tendsto (fun n : ℕ => log (tail p a n) / n) atTop (𝓝 (-D p a)) := by
  refine ⟨rate hp ha ha', fun n _ => upper hp ha ha' n, ?_⟩
  let k := fun n : ℕ => ⌈a*n⌉₊
  let b := fun n : ℕ => (k n : ℝ) / n
  have h := hp.trans ha
  have hb : Tendsto b atTop (𝓝 a) :=
    (tendsto_nat_ceil_mul_div_atTop h.le).comp tendsto_natCast_atTop_atTop
  have hd : ContinuousAt (D p) a := by
    have := sub_pos.mpr ha'
    have hc := sub_pos.mpr (ha.trans ha')
    unfold D
    fun_prop (disch := positivity)
  have hl : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
  have lim : Tendsto (fun n => -D p (b n) - log ((n:ℝ)+1)/n) atTop (𝓝 (-D p a)) := by
    simpa using ((hd.tendsto.comp hb).neg.sub hl)
  have ev : ∀ᶠ n : ℕ in atTop, -D p (b n) - log ((n:ℝ)+1)/n ≤ log (tail p a n)/n ∧
      log (tail p a n)/n ≤ -D p a := by
    filter_upwards [eventually_gt_atTop 0, hb.eventually (lt_mem_nhds h),
      hb.eventually (gt_mem_nhds ha')] with n hn hb₀ hb₁
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have eq : b n * n = k n := div_mul_cancel₀ _ hn'.ne'
    have hk : k n < n := by
      have hh : (k n:ℝ) < n := by nlinarith
      exact_mod_cast hh
    have low := lower hp (ha.trans ha') hk (Nat.le_ceil (a*n)) hb₀ hb₁ eq
    have pos := lt_of_lt_of_le (by positivity) low
    have ll := log_le_log (by positivity) low
    rw [log_div (by positivity) (by positivity), log_exp] at ll
    have lu := log_le_log pos (upper hp ha ha' n)
    rw [log_exp] at lu
    constructor
    · apply (le_div_iff₀ hn').mpr
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
      linarith
    · exact (div_le_iff₀ hn').mpr (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (ev.mono fun _ he => he.1) (ev.mono fun _ he => he.2)

end Arche.Lessons.LimitTheorems.LargeDeviations