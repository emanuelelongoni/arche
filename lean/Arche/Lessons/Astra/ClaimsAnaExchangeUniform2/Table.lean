import Mathlib

/-! The six rows of the first table on uniform convergence. -/
namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Table
open Set Filter Topology

noncomputable section

def cut (n : ℕ) (x : ℝ) : ℝ := ⌊10 ^ n * x⌋ / (10 : ℝ) ^ n
def power (n : ℕ) (x : ℝ) := x ^ n
def tip (x : ℝ) : ℝ := if x = 1 then 1 else 0
def line (n : ℕ) (x : ℝ) := x / n
def hump (n : ℕ) (x : ℝ) := 2 * n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)

def errors (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :=
  (fun x => |F n x - f x|) '' S

private lemma uniform {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} {d : ℕ → ℝ}
    (h : ∀ n ≥ 1, IsLUB (errors F f S n) (d n)) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoUniformlyOn F f atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 1, hd.eventually (gt_mem_nhds hε)] with n hn he x hx
  rw [dist_comm, Real.dist_eq]
  exact ((h n hn).1 ⟨x, hx, rfl⟩).trans_lt he

private lemma notUniform {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ n ≥ 1, IsLUB (errors F f S n) 1) : ¬TendstoUniformlyOn F f atTop S := by
  intro u
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop 1).and
    (Metric.tendstoUniformlyOn_iff.mp u (1/2) (by norm_num))).exists
  have b : (1 : ℝ) ≤ 1/2 := (h n hn).2 (by
    rintro _ ⟨x, hx, rfl⟩
    simpa [Real.dist_eq, abs_sub_comm] using (he x hx).le)
  norm_num at b

private lemma cutBound (n : ℕ) :
    IsLUB (errors cut id (Ici 0) n) ((1/10 : ℝ)^n) := by
  rw [div_pow, one_pow]
  have hp : (0 : ℝ) < 10^n := by positivity
  constructor
  · rintro _ ⟨x, _, rfl⟩
    change |(⌊10^n * x⌋ : ℝ) / 10^n - x| ≤ 1 / 10^n
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
      (by rw [mul_comm x]; exact Int.floor_le _)))]
    field_simp
    linarith [Int.lt_floor_add_one (10^n * x)]
  · intro b hb
    apply (isLUB_Ico (one_div_pos.mpr hp)).2
    intro x hx
    have hz : ⌊10^n * x⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨mul_nonneg hp.le hx.1, by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hx.2⟩
    exact hb ⟨x, hx.1, by simp [cut, hz, abs_of_nonneg hx.1]⟩

private lemma halfBound (n : ℕ) :
    IsLUB (errors power 0 (Icc 0 (1/2)) n) ((1/2 : ℝ)^n) := by
  apply IsGreatest.isLUB
  refine ⟨⟨1/2, by norm_num, by simp [power, abs_of_nonneg (show (0:ℝ) ≤ (1/2)^n by positivity)]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [power, abs_of_nonneg (pow_nonneg hx.1 n)] using pow_le_pow_left₀ hx.1 hx.2 n

private lemma unitBound (n : ℕ) : IsLUB (errors power tip (Icc 0 1) n) 1 := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x = 1
    · simp [power, tip, h]
    simpa [power, tip, h, abs_of_nonneg (pow_nonneg hx.1 n)] using pow_le_one₀ hx.1 hx.2 (n := n)
  · intro b hb
    have h : Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1) := by
      simpa using (continuousWithinAt_id (x := (1 : ℝ)) (s := Iio 1)).pow n
    apply le_of_tendsto h
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    exact hb ⟨x, ⟨hx.1, hx.2.le⟩, by simp [power, tip, hx.2.ne, abs_of_nonneg (pow_nonneg hx.1 n)]⟩

private lemma lineBound (n : ℕ) : IsLUB (errors line 0 (Icc 0 1) n) (1 / n) := by
  apply IsGreatest.isLUB
  refine ⟨⟨1, by simp, by simp [line]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hp : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  simpa [line, abs_of_nonneg (div_nonneg hx.1 hp)] using div_le_div_of_nonneg_right hx.2 hp

private lemma lineUnbounded (n : ℕ) (hn : n ≥ 1) : ¬BddAbove (errors line 0 univ n) := by
  rintro ⟨b, hb⟩
  have ne : (n : ℝ) ≠ 0 := by positivity
  have h : |b + 1| ≤ b := hb ⟨(b+1)*n, trivial, by simp [line, ne]⟩
  linarith [le_abs_self (b + 1)]

private lemma top (n : ℕ) (hn : n ≥ 1) : hump n (1/n) = 1 := by
  have hp : (0 : ℝ) < n := by positivity
  unfold hump
  field_simp
  <;> ring

private lemma humpBound (n : ℕ) (hn : n ≥ 1) : IsLUB (errors hump 0 (Icc 0 1) n) 1 := by
  apply IsGreatest.isLUB
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨1/n, ⟨by positivity, by simpa using one_div_le_one_div_of_le zero_lt_one h⟩,
    by simp [top n hn]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 := hx.1
  change |hump n x - 0| ≤ 1
  rw [sub_zero, abs_of_nonneg (show 0 ≤ hump n x by unfold hump; positivity)]
  unfold hump
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ)*x - 1)]

private lemma tail (n : ℕ) (hn : n ≥ 1) (x : ℝ) (hx : 0 < x) :
    hump n x < 2 / (n*x) := by
  unfold hump
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma humpLimit (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => hump n x) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hump]
  have h : Tendsto (fun n : ℕ => 2 / ((n : ℝ)*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  exact squeeze_zero' (Eventually.of_forall fun n => by unfold hump; positivity)
    ((eventually_ge_atTop 1).mono fun n hn => (tail n hn x hx).le) h

