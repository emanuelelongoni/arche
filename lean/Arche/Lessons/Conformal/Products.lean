import Mathlib

open Filter Set Metric Topology Finset
noncomputable section
namespace Arche.Lessons.Conformal.Products

def P (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := ∏ i ∈ range n, (1 + f i z)
def L (f : ℕ → ℂ → ℂ) (z : ℂ) := atTop.limUnder fun n => P f n z
def Major (f : ℕ → ℂ → ℂ) (U : Set ℂ) :=
  ∀ c r, 0 < r → closedBall c r ⊆ U →
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ i, ∀ z ∈ closedBall c r, ‖f i z‖ ≤ M i

variable {f : ℕ → ℂ → ℂ} {U : Set ℂ}

lemma estimate {M : ℕ → ℝ} (hm : Summable M) {z : ℂ} (h : ∀ i, ‖f i z‖ ≤ M i)
    (n : ℕ) : ‖P f n z - 1‖ ≤ Real.exp (∑' i, M i) - 1 := by
  refine ((range n).norm_prod_one_add_sub_one_le (fun i => f i z)).trans ?_
  exact sub_le_sub (Real.exp_le_exp.mpr ((sum_le_sum fun i _ => h i).trans
    (hm.sum_le_tsum _ fun i _ => (norm_nonneg _).trans (h i)))) le_rfl

lemma tails (M : ℕ → ℝ) :
    Tendsto (fun n => Real.exp (∑' i, M (n+i)) - 1) atTop (𝓝 0) := by
  simpa [add_comm] using (tendsto_sum_nat_add M).rexp.sub_const 1

lemma uniform (b : Major f U) (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : closedBall c r ⊆ U) :
    TendstoUniformlyOn (P f) (L f) atTop (closedBall c r) := by
  obtain ⟨M, hm, h⟩ := b c r hr hc
  suffices H : UniformCauchySeqOn (P f) atTop (closedBall c r) from
    H.tendstoUniformlyOn_of_tendsto fun _ hx => (H.cauchySeq hx).tendsto_limUnder
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  have t := (tails M).const_mul (Real.exp (∑' i, M i))
  rw [mul_zero] at t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds he))
  refine ⟨N, ?_⟩
  intro m hm' n hn z hz
  wlog hnm : n ≤ m generalizing n m
  · rw [dist_comm]; exact this n hn m hm' (le_of_not_ge hnm)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  have A := estimate hm (fun i => h i z hz) n
  have B : ‖P f n z‖ ≤ Real.exp (∑' i, M i) := by
    have := norm_sub_norm_le (P f n z) 1
    rw [norm_one] at this
    linarith
  have C := estimate (f := fun i => f (n+i)) (M := fun i => M (n+i))
    (hm.comp_injective (i := fun i => n+i) (add_right_injective n))
    (fun i => h (n+i) z hz) k
  rw [dist_eq_norm, show P f (n+k) z = P f n z * P (fun i => f (n+i)) k z from
    prod_range_add _ _ _, ← mul_sub_one, norm_mul]
  exact lt_of_le_of_lt (mul_le_mul B C (norm_nonneg _) (Real.exp_pos _).le) (hN n hn)

lemma allDiscs (o : IsOpen U) (b : Major f U) (c : ℂ) (r : ℝ) (hc : closedBall c r ⊆ U) :
    TendstoUniformlyOn (P f) (L f) atTop (closedBall c r) := by
  rcases lt_trichotomy r 0 with neg|eq|pos
  · simp [closedBall_eq_empty.mpr neg, TendstoUniformlyOn]
  · subst r
    obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp
      (o.mem_nhds (hc (mem_closedBall_self le_rfl)))
    exact (uniform b c s hs sub).mono (closedBall_subset_closedBall hs.le)
  · exact uniform b c r pos hc

lemma finiteHol (d : ∀ i, DifferentiableOn ℂ (f i) U) (n : ℕ) :
    DifferentiableOn ℂ (P f n) U :=
  DifferentiableOn.fun_finsetProd (f := fun i z => 1 + f i z)
    fun i _ => (differentiableOn_const (1 : ℂ)).add (d i)

lemma hol (o : IsOpen U) (d : ∀ i, DifferentiableOn ℂ (f i) U) (b : Major f U) :
    DifferentiableOn ℂ (L f) U := by
  have H : TendstoLocallyUniformlyOn (P f) (L f) atTop U := by
    intro u hu a ha
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a hr),
      uniform b a r hr h u hu⟩
  exact H.differentiableOn (Eventually.of_forall (finiteHol d)) o

lemma orders (o : IsOpen U) (d : ∀ i, DifferentiableOn ℂ (f i) U)
    {a : ℂ} (ha : a ∈ U) (n : ℕ) :
    analyticOrderAt (P f n) a =
      ∑ i ∈ range n, analyticOrderAt (fun z => 1 + f i z) a := by
  induction n with
  | zero => simp [P, analyticOrderAt_eq_zero]
  | succ n ih =>
    have e : P f (n+1) = P f n * (fun z => 1 + f n z) := by
      ext z; simp [P, prod_range_succ]
    rw [e, analyticOrderAt_mul (g := fun z => 1 + f n z) ((finiteHol d n).analyticAt (o.mem_nhds ha))
      (((differentiableOn_const (1 : ℂ)).add (d n)).analyticAt (o.mem_nhds ha)), ih, sum_range_succ]

/-- ana.conformal.products.proof. The order sum has finite support at each point. -/
theorem products (o : IsOpen U) (d : ∀ i, DifferentiableOn ℂ (f i) U) (b : Major f U) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
      (∀ c r, closedBall c r ⊆ U → TendstoUniformlyOn (P f) F atTop (closedBall c r)) ∧
      (∀ a ∈ U, F a = 0 ↔ ∃ i, 1 + f i a = 0) ∧
      (IsConnected U → (∀ i, ∃ z ∈ U, 1 + f i z ≠ 0) →
        ∀ a ∈ U, F a = 0 → HasSum (fun i => analyticOrderAt (fun z => 1 + f i z) a)
          (analyticOrderAt F a)) := by
  refine ⟨L f, hol o d b, allDiscs o b, ?_⟩
  suffices H : ∀ a ∈ U, (L f a = 0 ↔ ∃ i, 1 + f i a = 0) ∧
      HasSum (fun i => analyticOrderAt (fun z => 1 + f i z) a) (analyticOrderAt (L f) a)
    from ⟨fun a ha => (H a ha).1, fun _ _ a ha _ => (H a ha).2⟩
  intro a ha
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  obtain ⟨M, hm, hM⟩ := b a r hr h
  obtain ⟨N,hN⟩ := ((tails M).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  let g := fun i => f (N+i)
  have bg : Major g U := by
    intro c s hs hc
    obtain ⟨m, sm, bm⟩ := b c s hs hc
    exact ⟨fun i => m (N+i), sm.comp_injective (i := fun i => N+i) (add_right_injective N),
      fun i => bm (N+i)⟩
  have dg : ∀ i, DifferentiableOn ℂ (g i) U := fun i => d _
  have split : L f =ᶠ[𝓝 a] P f N * L g := by
    filter_upwards [closedBall_mem_nhds a hr] with z hz
    have t := ((uniform b a r hr h).tendsto_at hz).comp
      (show Tendsto (fun k : ℕ => N+k) atTop atTop by simpa [add_comm] using tendsto_add_atTop_nat N)
    exact tendsto_nhds_unique t ((((uniform bg a r hr h).tendsto_at hz).const_mul
      (P f N z)).congr' (Eventually.of_forall fun k => (prod_range_add (fun i => 1 + f i z) N k).symm))
  have ha' := mem_closedBall_self (x := a) hr.le
  have bound (k : ℕ) : ‖P g k a - 1‖ ≤ 1/2 :=
    (estimate (M := fun i => M (N+i))
      (hm.comp_injective (i := fun i => N+i) (add_right_injective N))
      (fun i => hM (N+i) a ha') k).trans (le_of_lt hN)
  have nz {x : ℂ} (hx : ‖x - 1‖ ≤ 1/2) : x ≠ 0 := by
    rintro rfl; norm_num at hx
  have ne := nz (le_of_tendsto (((uniform bg a r hr h).tendsto_at ha').sub_const 1).norm
    (Eventually.of_forall bound))
  have late (i : ℕ) (hi : i ∉ range N) : 1 + f i a ≠ 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt (mt mem_range.mpr hi))
    exact (prod_ne_zero_iff.mp (nz (bound (k+1)))) k (mem_range.mpr (by omega))
  constructor
  · rw [split.eq_of_nhds, Pi.mul_apply, mul_eq_zero, or_iff_left ne, P, prod_eq_zero_iff]
    exact ⟨fun ⟨i,_,hi⟩ => ⟨i,hi⟩, fun ⟨i,hi⟩ => ⟨i, Classical.byContradiction fun hn => late i hn hi, hi⟩⟩
  · rw [analyticOrderAt_congr split, analyticOrderAt_mul ((finiteHol d N).analyticAt
      (o.mem_nhds ha)) ((hol o dg bg).analyticAt (o.mem_nhds ha)),
      analyticOrderAt_eq_zero.mpr (.inr ne), add_zero, orders o d ha]
    exact hasSum_sum_of_ne_finset_zero fun i hi => analyticOrderAt_eq_zero.mpr (.inr (late i hi))

end Arche.Lessons.Conformal.Products
