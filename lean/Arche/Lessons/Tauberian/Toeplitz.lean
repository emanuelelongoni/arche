import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Tauberian.Toeplitz
noncomputable section

open ZeroAtInfty
abbrev E := C₀(ℕ, ℂ)

def Regular (m : ℕ → ℕ → ℂ) : Prop :=
  ∀ (x : ℕ → ℂ) (l : ℂ), Tendsto x atTop (𝓝 l) →
    ∃ y : ℕ → ℂ, (∀ n, Tendsto (fun K => ∑ k ∈ range K, m n k * x k) atTop (𝓝 (y n))) ∧
      Tendsto y atTop (𝓝 l)

lemma bounded {x : ℕ → ℂ} {l : ℂ} (h : Tendsto x atTop (𝓝 l)) :
    ∃ C, ∀ i, ‖x i‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.norm.bddAbove_range
  exact ⟨C, fun i => hC (Set.mem_range_self i)⟩

def trunc (a : ℕ → ℂ) (K : ℕ) : E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x : E => ∑ k ∈ range K, a k * x k
       map_add' := by intros; simp [mul_add, sum_add_distrib]
       map_smul' := by intros; simp [mul_sum, mul_left_comm] } : E →ₗ[ℂ] ℂ)
    (∑ k ∈ range K, ‖a k‖) (by
      intro x
      change ‖∑ k ∈ range K, a k * x k‖ ≤ _
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm k) (norm_nonneg _))

def phase (z : ℂ) : ℂ := if z = 0 then 1 else ↑‖z‖ / z

lemma test (a : ℕ → ℂ) (K : ℕ) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ J ≥ K, ‖trunc a J x‖ = ∑ k ∈ range K, ‖a k‖ := by
  let x : E := ⟨⟨fun k => if k < K then phase (a k) else 0, continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with i hi
    exact (ite_eq_right (not_lt.mpr hi)).symm⟩
  refine ⟨x, ?_, ?_⟩
  · change ‖x.toBCF‖ ≤ 1
    apply (BoundedContinuousFunction.norm_le zero_le_one).2
    intro k
    change ‖if k < K then phase (a k) else (0 : ℂ)‖ ≤ 1
    by_cases h : a k = 0
    · simp [phase,h]; split <;> simp
    · split <;> simp [phase,h]
  intro J hJ
  change ‖∑ k ∈ range J, a k * x k‖ = _
  rw [← sum_subset (range_mono hJ) (by
    intro i _ hi
    change a i * (if i < K then phase (a i) else 0) = 0
    simp [show ¬i < K from fun h => hi (mem_range.mpr h)])]
  have h : (∑ k ∈ range K, a k * x k) = ↑(∑ k ∈ range K, ‖a k‖) := by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro k hk
    change a k * (if k < K then phase (a k) else 0) = _
    rw [ite_eq_left (mem_range.mp hk)]
    by_cases h : a k = 0
    · simp [h]
    · simp [phase,h]; field_simp
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma rowBound (m : ℕ → ℕ → ℂ) (h : Regular m) :
    ∃ M, ∀ n, Summable (fun k => ‖m n k‖) ∧ ∑' k, ‖m n k‖ ≤ M := by
  have hx (x : E) : Tendsto x atTop (𝓝 0) := by
    simpa [cocompact_eq_atTop] using zero_at_infty x
  choose y hy ly using fun x : E => h x 0 (hx x)
  have ub (n : ℕ) := banach_steinhaus (g := trunc (m n))
    (fun x => bounded (hy x n))
  have hs (n : ℕ) : Summable (fun k => ‖m n k‖) := by
    obtain ⟨C,hC⟩ := ub n
    apply summable_of_sum_range_le (c := C) (fun _ => norm_nonneg _)
    intro K
    obtain ⟨x,hx',ht⟩ := test (m n) K
    rw [← ht K le_rfl]
    exact ((trunc (m n) K).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx').trans (hC K))
  have hb (n : ℕ) : Bornology.IsBounded (Set.range (trunc (m n))) := by
    obtain ⟨C,hC⟩ := ub n
    exact isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨i,rfl⟩; exact hC i⟩
  let T (n : ℕ) := ContinuousLinearMap.ofTendstoOfBoundedRange
    (fun x => y x n) (trunc (m n)) (tendsto_pi_nhds.mpr (fun x => hy x n)) (hb n)
  obtain ⟨M,hM⟩ := banach_steinhaus (g := T) (fun x => bounded (ly x))
  refine ⟨M, fun n => ⟨hs n, Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) ?_⟩⟩
  intro K
  obtain ⟨x,hx',ht⟩ := test (m n) K
  have he : ‖T n x‖ = ∑ k ∈ range K, ‖m n k‖ :=
    tendsto_nhds_unique (hy x n).norm (tendsto_const_nhds.congr'
      ((eventually_ge_atTop K).mono fun J hJ => (ht J hJ).symm))
  rw [← he]
  exact ((T n).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx').trans (hM n))

lemma splitLimit {ι : Type} {L : Filter ι} (m : ι → ℕ → ℂ) (M : ℝ) (hm : 0 ≤ M)
    (hs : ∀ i, Summable (fun k => ‖m i k‖) ∧ ∑' k, ‖m i k‖ ≤ M)
    (hc : ∀ k, Tendsto (fun i => m i k) L (𝓝 0))
    (d : ℕ → ℂ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => ∑' k, m i k * d k) L (𝓝 0) := by
  obtain ⟨C,hC⟩ := bounded hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / (2*(M+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hd.norm.eventually
    (gt_mem_nhds (by simpa using hr : ‖(0 : ℂ)‖ < r)))
  have head : Tendsto (fun i => ∑ k ∈ range K, m i k * d k) L (𝓝 0) := by
    simpa using tendsto_finsetSum (range K) (fun k _ => (hc k).mul_const (d k))
  filter_upwards [head.norm.eventually (gt_mem_nhds
    (by simpa using half_pos hε : ‖(0 : ℂ)‖ < ε/2))] with i hi
  have sm : Summable (fun k => m i k * d k) := by
    apply Summable.of_norm_bounded ((hs i).1.mul_right C)
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
  rw [dist_zero_right, ← sm.sum_add_tsum_nat_add K]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hi ?_ |>.trans_le (le_of_eq (add_halves ε)))
  have tail : Summable (fun k => ‖m i (k+K)‖) :=
    (summable_nat_add_iff K).mpr (hs i).1
  have tb : ∑' k, ‖m i (k+K)‖ ≤ M := by
    have hu := (hs i).2
    rw [← (hs i).1.sum_add_tsum_nat_add K] at hu
    exact (le_add_of_nonneg_left (by positivity)).trans hu
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff K).mpr sm).norm).trans ?_
  refine (Summable.tsum_le_tsum ?_ ((summable_nat_add_iff K).mpr sm).norm
    (tail.mul_right r)).trans ?_
  · intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _ (Nat.le_add_left K k)).le (norm_nonneg _)
  rw [tail.tsum_mul_right]
  refine (mul_le_mul_of_nonneg_right tb hr.le).trans ?_
  unfold r
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- ana.tauberian.toeplitz.proof. Regularity is equivalent to bounded
absolute row sums, vanishing columns and row sums tending to one. -/
theorem toeplitz (m : ℕ → ℕ → ℂ) : Regular m ↔
    (∃ M, ∀ n, Summable (fun k => ‖m n k‖) ∧ ∑' k, ‖m n k‖ ≤ M) ∧
    (∀ k, Tendsto (fun n => m n k) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∑' k, m n k) atTop (𝓝 1) := by
  constructor
  · intro h
    refine ⟨rowBound m h, ?_, ?_⟩
    · intro k
      obtain ⟨y,hy,ly⟩ := h (fun j => if j = k then 1 else 0) 0 (by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop k] with j hj
        simp [hj.ne'])
      apply ly.congr
      intro n
      apply tendsto_nhds_unique (hy n)
      simpa [mul_ite] using (hasSum_ite_eq k (m n k)).tendsto_sum_nat
    · obtain ⟨y,hy,ly⟩ := h (fun _ => 1) 1 tendsto_const_nhds
      obtain ⟨M,hs⟩ := rowBound m h
      apply ly.congr
      intro n
      exact tendsto_nhds_unique (by simpa using hy n)
        (hs n).1.of_norm.hasSum.tendsto_sum_nat
  rintro ⟨⟨M,hs⟩,hc,ht⟩ x l hx
  obtain ⟨C,hC⟩ := bounded hx
  have sm (n : ℕ) : Summable (fun k => m n k * x k) := by
    apply Summable.of_norm_bounded ((hs n).1.mul_right C)
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
  refine ⟨_, fun n => (sm n).hasSum.tendsto_sum_nat, ?_⟩
  have hm : 0 ≤ M := (tsum_nonneg (fun _ => norm_nonneg _)).trans (hs 0).2
  have h := splitLimit m M hm hs hc (fun k => x k - l) (by simpa using hx.sub_const l)
  have H := h.add (ht.mul_const l)
  rw [zero_add, one_mul] at H
  apply H.congr
  intro n
  simp only [mul_sub]
  rw [(sm n).tsum_sub ((hs n).1.of_norm.mul_right l),
    (hs n).1.of_norm.tsum_mul_right, sub_add_cancel]

end
end Arche.Lessons.Tauberian.Toeplitz
