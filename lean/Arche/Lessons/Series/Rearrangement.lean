import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Series.Rearrangement

private lemma cancellation {K : Type*} [RCLike K] (a : ℕ → K) (s t : Finset ℕ) :
    ‖(∑ k ∈ s, a k) - ∑ k ∈ t, a k‖ ≤ ∑ k ∈ (s \ t) ∪ (t \ s), ‖a k‖ := by
  have eq : (∑ k ∈ s, a k) - ∑ k ∈ t, a k =
      (∑ k ∈ s \ t, a k) - ∑ k ∈ t \ s, a k := by
    have u := sum_sdiff (inter_subset_left (s₁ := s) (s₂ := t)) (f := a)
    have v := sum_sdiff (inter_subset_right (s₁ := s) (s₂ := t)) (f := a)
    rw [show s \ (s ∩ t) = s \ t by ext; simp] at u
    rw [show t \ (s ∩ t) = t \ s by ext; simp] at v
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← u, ← v]; abel)
  rw [eq, sum_union disjoint_sdiff_sdiff]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

/-- ana.series.rearrangement.proof. Index zero represents the first term. -/
theorem rearrange {K : Type*} [RCLike K] (a : ℕ → K) (σ : Equiv.Perm ℕ)
    (A : ℝ) (h : Tendsto (fun n => ∑ i ∈ range n, ‖a i‖) atTop (𝓝 A)) :
    (∃ B, Tendsto (fun n => ∑ i ∈ range n, ‖a (σ i)‖) atTop (𝓝 B)) ∧
    ∃ S, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 S) ∧
      Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 S) := by
  have absSum := (hasSum_iff_tendsto_nat_of_nonneg (fun i => norm_nonneg (a i)) A).mpr h
  have bound (s : Finset ℕ) : ∑ i ∈ s, ‖a i‖ ≤ A := by
    rw [← absSum.tsum_eq]
    exact absSum.summable.sum_le_tsum s (fun i _ => norm_nonneg _)
  have step1 : Summable (fun i => ‖a (σ i)‖) := by
    apply summable_of_sum_range_le (c := A) (fun _ => norm_nonneg _)
    intro n
    simpa only [sum_image σ.injective.injOn] using bound ((range n).image σ)
  have orig := absSum.summable.of_norm.hasSum.tendsto_sum_nat
  refine ⟨⟨_, step1.hasSum.tendsto_sum_nat⟩, _, orig, ?_⟩
  have diff : Tendsto (fun n => (∑ i ∈ range n, a (σ i)) - ∑ i ∈ range n, a i)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨N, hn⟩ := (h.eventually (lt_mem_nhds (show A-e < A by linarith))).exists
    change A-e < ∑ i ∈ range N, ‖a i‖ at hn
    let M := (range N).sup σ.symm + 1
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop N] with n hm hN
    let s := (range n).image σ
    have cover : range N ⊆ s := by
      intro i hi
      have le := le_sup (f := σ.symm) hi
      exact mem_image.mpr ⟨σ.symm i, mem_range.mpr ((Nat.lt_succ_of_le le).trans_le hm),
        σ.apply_symm_apply i⟩
    let u := (s \ range n) ∪ (range n \ s)
    have dis : Disjoint (range N) u := by
      apply disjoint_left.mpr
      intro i hi hu
      rcases mem_union.mp hu with left | right
      · exact (mem_sdiff.mp left).2 (range_mono hN hi)
      · exact (mem_sdiff.mp right).2 (cover hi)
    have total := bound (range N ∪ u)
    rw [sum_union dis] at total
    rw [dist_zero_right, ← sum_image σ.injective.injOn]
    exact (cancellation a s (range n)).trans_lt (by change (∑ i ∈ u, ‖a i‖) < e; linarith)
  simpa using diff.add orig

def perm : Equiv.Perm ℕ where
  toFun n := if n%3 = 2 then 2*(n/3)+1 else 4*(n/3)+2*(n%3)
  invFun n := if n%2 = 1 then 3*(n/2)+2 else 3*(n/4)+(n%4)/2
  left_inv := by intro n; dsimp only; split_ifs <;> omega
  right_inv := by intro n; dsimp only; split_ifs <;> omega

private lemma perm_apply (n : ℕ) : perm n = if n%3 = 2 then 2*(n/3)+1 else 4*(n/3)+2*(n%3) := rfl

noncomputable def alt (i : ℕ) := (-1 : ℝ)^i * (1/(i+1))
noncomputable def P (n : ℕ) := ∑ i ∈ range n, alt i
noncomputable def Q (n : ℕ) := ∑ i ∈ range n, alt (perm i)

private lemma group (k : ℕ) : Q (3*k) = P (4*k) + P (2*k)/2 := by
  induction k with
  | zero => simp [P,Q]
  | succ k ih =>
    have u : perm (3*k) = 4*k := by rw [perm_apply]; split <;> omega
    have v : perm (3*k+1) = 4*k+2 := by rw [perm_apply]; split <;> omega
    have w : perm (3*k+2) = 2*k+1 := by rw [perm_apply]; split <;> omega
    unfold Q P at *
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
    simp only [sum_range_succ, ih, u, v, w]
    have p : (-1:ℝ)^(4*k) = 1 := by rw [pow_mul]; norm_num
    have q : (-1:ℝ)^(2*k) = 1 := by rw [pow_mul]; norm_num
    simp only [alt, pow_succ, p, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have d1 : (4:ℝ)*k+1+1 = 2*(2*k+1) := by ring
    have d2 : (4:ℝ)*k+3+1 = 2*(2*k+1+1) := by ring
    rw [d2, d1]
    simp only [one_div, mul_inv]
    ring

/-- ana.series.false-rearrangement.witness. Two positives followed by one negative. -/
theorem changed : ∃ S : ℝ, Tendsto P atTop (𝓝 S) ∧ 1/2 ≤ S ∧
    Tendsto Q atTop (𝓝 (3*S/2)) ∧ 3*S/2 ≠ S := by
  let f := fun n : ℕ => (1:ℝ)/(n+1)
  have anti : Antitone f := fun i j h => one_div_le_one_div_of_le (by positivity) (by gcongr)
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have z : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop inf
  obtain ⟨S, hs⟩ := anti.tendsto_alternating_series_of_tendsto_zero z
  have lo : 1/2 ≤ S := by
    have l := anti.alternating_series_le_tendsto hs 1
    norm_num [sum_range_succ, f] at l
    linarith
  change Tendsto P atTop (𝓝 S) at hs
  refine ⟨S, hs, lo, ?_, by linarith⟩
  have four : Tendsto (fun k : ℕ => 4*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have two : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have groups : Tendsto (fun k => Q (3*k)) atTop (𝓝 (3*S/2)) := by
    simp_rw [group]
    rw [show 3*S/2 = S+S/2 by ring]
    exact (hs.comp four).add ((hs.comp two).div_const 2)
  have terms : Tendsto (fun n => alt (perm n)) atTop (𝓝 0) := by
    have zz : Tendsto alt atTop (𝓝 0) := by
      simpa [Function.comp_def, P, sum_range_succ] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    apply zz.comp
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (3*m+3)] with n hn
    rw [perm_apply]
    split <;> omega
  have three : Tendsto (fun k : ℕ => 3*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have one : Tendsto (fun k => Q (3*k+1)) atTop (𝓝 (3*S/2)) := by
    simpa [Q, sum_range_succ, Function.comp_def] using groups.add (terms.comp three)
  have more : Tendsto (fun k : ℕ => 3*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ _) three
  have second : Tendsto (fun k => Q (3*k+2)) atTop (𝓝 (3*S/2)) := by
    simpa [Q, sum_range_succ, Function.comp_def] using one.add (terms.comp more)
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp groups e he
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp one e he
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp second e he
  refine ⟨3*(i+j+k), fun n hn => ?_⟩
  rcases show n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega with h|h|h
  · rw [h]; exact hi (n/3) (by omega)
  · rw [h]; exact hj (n/3) (by omega)
  · rw [h]; exact hk (n/3) (by omega)

end Arche.Lessons.Series.Rearrangement
