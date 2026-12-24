import Mathlib
open Filter Finset Topology
namespace Arche.Lessons.Series.Compound

noncomputable section
def x (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ n
def y (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ (n+1)

def Claim : Prop :=
  (∀ n ≥ 1, x n ≤ x (n+1) ∧ y (n+1) ≤ y n ∧ x n < y n) ∧
  ∃ l, Tendsto x atTop (𝓝 l) ∧ Tendsto y atTop (𝓝 l)

private lemma finish (up : ∀ n ≥ 1, x n ≤ x (n+1))
    (down : ∀ n ≥ 1, y (n+1) ≤ y n) : Claim := by
  have gap (n : ℕ) : y n - x n = x n / n := by unfold y x; rw [pow_succ]; ring
  have sep (n : ℕ) (hn : 1 ≤ n) : x n < y n := by
    apply sub_pos.mp
    rw [gap]
    unfold x
    positivity
  have bound (n : ℕ) : x (n+1) ≤ 4 := by
    have d : Antitone (fun i => y (i+1)) := antitone_nat_of_succ_le fun i => down _ (by omega)
    exact (sep _ (by omega)).le.trans ((d (Nat.zero_le n)).trans (by norm_num [y]))
  have m : Monotone (fun i => x (i+1)) := monotone_nat_of_le_succ fun i => up _ (by omega)
  have h := (tendsto_add_atTop_iff_nat (f := x) 1).mp
    (tendsto_atTop_ciSup m ⟨4, by rintro _ ⟨i,rfl⟩; exact bound i⟩)
  have g : Tendsto (fun n => y n - x n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn using sub_nonneg.mpr (sep n hn).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [gap]
      exact div_le_div_of_nonneg_right (by simpa [Nat.sub_add_cancel hn] using bound (n-1)) (by positivity)
  exact ⟨fun n hn => ⟨up n hn, down n hn, sep n hn⟩, _, h, by simpa using g.add h⟩

private lemma mean (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    a ^ n ≤ ((n*a+1)/(n+1))^(n+1) := by
  have h := Real.geom_mean_le_arith_mean (univ : Finset Bool)
    (fun b => if b then (n : ℝ) else 1) (fun b => if b then a else 1)
    (by intro b _; cases b <;> simp) (by simp; positivity) (by intro b _; cases b <;> simp [ha])
  simp at h
  have t := pow_le_pow_left₀ (by positivity) h (n+1)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add] at t
  rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)] at t
  simpa using t

/-- ana.series.compound-interest.proof-by-means -/
theorem means : Claim := by
  apply finish
  · intro n hn
    unfold x
    push_cast
    convert mean n (1+1/(n:ℝ)) (by positivity) using 2
    field_simp
  · intro n hn
    unfold y
    push_cast
    apply (inv_le_inv₀ (by positivity) (by positivity)).mp
    rw [← inv_pow, ← inv_pow]
    convert mean (n+1) (1+1/(n:ℝ))⁻¹ (by positivity) using 2
    push_cast
    field_simp


/-- ana.series.compound-interest.proof-by-bernoulli -/
theorem bernoulli : Claim := by
  apply finish
  · intro n hn
    let a := 1+1/(n:ℝ)
    let b := 1+1/((n:ℝ)+1)
    have ha : 0 < a := by unfold a; positivity
    have e : b/a = 1 + -(1/((n:ℝ)+1)^2) := by unfold a b; field_simp; ring
    have h := one_add_mul_le_pow (a := -(1/((n:ℝ)+1)^2))
      (by rw [le_neg]; rw [neg_neg]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith [(Nat.cast_nonneg (α := ℝ) n)]) (n+1)
    unfold x
    push_cast
    change a^n ≤ b^(n+1)
    apply (one_le_div (by positivity : 0 < a^n)).mp
    calc
      _ = (1 + ↑(n+1) * -(1/((n:ℝ)+1)^2))*a := by unfold a; push_cast; field_simp; ring
      _ ≤ (b/a)^(n+1)*a := by rw [e]; exact mul_le_mul_of_nonneg_right h ha.le
      _ = _ := by rw [div_pow, pow_succ a]; field_simp
  · intro n hn
    let a := 1+1/(n:ℝ)
    let b := 1+1/((n:ℝ)+1)
    have hb : 0 < b := by unfold b; positivity
    have hd : 0 < ((n:ℝ)+1)^2-1 := by nlinarith [(show (1:ℝ) ≤ n by exact_mod_cast hn)]
    have e : a/b = 1 + 1/(((n:ℝ)+1)^2-1) := by unfold a b; field_simp; ring
    have h := one_add_mul_le_pow (a := 1/(((n:ℝ)+1)^2-1)) (by linarith [one_div_pos.mpr hd]) (n+1)
    unfold y
    push_cast
    change b^(n+1+1) ≤ a^(n+1)
    apply (one_le_div (by positivity : 0 < b^(n+1+1))).mp
    calc
      _ = b/b := (div_self hb.ne').symm
      _ ≤ (1 + ↑(n+1) * (1/(((n:ℝ)+1)^2-1)))/b := by
        apply div_le_div_of_nonneg_right _ hb.le
        unfold b
        push_cast
        gcongr
        field_simp
        linarith
      _ ≤ (a/b)^(n+1)/b := by rw [e]; exact div_le_div_of_nonneg_right h hb.le
      _ = _ := by rw [div_pow, pow_succ b (n+1)]; field_simp

def f (k : ℕ) := 1 / (k.factorial : ℝ)
private def term (n k : ℕ) := f k * ∏ i ∈ range k, (1 - (i:ℝ)/n)

private lemma factorialSum : Summable f ∧ ∀ m : ℕ, ∑ k ∈ range (m+1), f k ≤ 3 := by
  have b (k : ℕ) : 2^k ≤ (k+1).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have bound (i : ℕ) : f (i+1) ≤ (1/2:ℝ)^i := by
    unfold f
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast b i)
  constructor
  · exact (summable_nat_add_iff 1).mp
      (Summable.of_nonneg_of_le (fun i => by unfold f; positivity) bound hg.summable)
  · intro m
    rw [sum_range_succ']
    have h := (sum_le_sum (s := range m) fun i _ => bound i).trans
      (hg.summable.sum_le_tsum _ (fun i _ => by positivity))
    rw [hg.tsum_eq] at h
    rw [show f 0 = 1 by simp [f]]
    linarith

private lemma expand (n : ℕ) (hn : 1 ≤ n) : x n = ∑ k ∈ range (n+1), term n k := by
  unfold x
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k hk => ?_
  have h : (∏ i ∈ range k, (1 - (i:ℝ)/n)) = (n.descFactorial k : ℝ) / n^k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, show (n:ℝ)^k = ∏ _i ∈ range k, (n:ℝ) by simp, ← prod_div_distrib]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := mem_range.mp hi; have := mem_range.mp hk; omega)]
    field_simp
  unfold term f
  rw [h, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, one_pow, mul_one, div_pow, one_pow]
  field_simp

private lemma bounds (n k : ℕ) (hk : k ≤ n) : 0 ≤ term n k ∧ term n k ≤ f k := by
  have h (i : ℕ) (hi : i ∈ range k) : 0 ≤ 1 - (i:ℝ)/n := by
    have t := mem_range.mp hi
    have : 0 < n := by omega
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast (show i ≤ n by omega)))
  unfold term
  have hf : 0 ≤ f k := by unfold f; positivity
  exact ⟨mul_nonneg hf (prod_nonneg h), mul_le_of_le_one_right hf
    (prod_le_one₀ h fun i _ => sub_le_self _ (by positivity))⟩

/-- ana.series.e-limit.proof -/
theorem eLimit : Summable f ∧ Tendsto x atTop (𝓝 (∑' k, f k)) := by
  obtain ⟨l, hl, _⟩ := means.2
  have hs := factorialSum.1
  have upper : l ≤ ∑' k, f k := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [expand n hn]
    exact (sum_le_sum fun k hk => (bounds n k (Nat.le_of_lt_succ (mem_range.mp hk))).2).trans
      (hs.sum_le_tsum _ fun k _ => by unfold f; positivity)
  have lower : ∑' k, f k ≤ l := by
    apply le_of_tendsto hs.hasSum.tendsto_sum_nat
    filter_upwards with m
    have ht : Tendsto (fun n => ∑ k ∈ range m, term n k) atTop (𝓝 (∑ k ∈ range m, f k)) := by
      apply tendsto_finsetSum
      intro k _
      have p := tendsto_finsetProd (range k) fun i _ =>
        (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (i:ℝ))
      simpa [term] using p.const_mul (f k)
    apply le_of_tendsto_of_tendsto ht hl
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop m] with n hn hm
    rw [expand n hn]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun k hk _ => (bounds n k (Nat.le_of_lt_succ (mem_range.mp hk))).1
  exact ⟨hs, (le_antisymm upper lower) ▸ hl⟩

end
end Arche.Lessons.Series.Compound
