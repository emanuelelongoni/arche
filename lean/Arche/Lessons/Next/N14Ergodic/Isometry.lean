import Arche.Lessons.Next.N14Ergodic.ArcsUniformly

open Filter Topology Finset MeasureTheory
universe u
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Isometry
open ArcsUniformly Arche.Lessons.Ergodic.InvariantMean

section Motion
variable {X : Type*} [MetricSpace X] [CompactSpace X] (T : C(X,X))

/-- Step 1: one `δ` serves all averages, so a subsequence converges uniformly. -/
lemma subsequence (hT : ∀ x y, dist (T x) (T y) = dist x y) (f : C(X,ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(X,ℝ),
      TendstoUniformly (fun k x => A T (φ k) f x) g atTop := by
  have it (i : ℕ) (x y : X) : dist (T^[i] x) (T^[i] y) = dist x y := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT, ih]
  let F (n : ℕ) : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact (A T n f)
  have small {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x y, dist x y < δ → ∀ n,
      dist (A T n f x) (A T n f y) ≤ ε := by
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    refine ⟨δ,hδ,fun x y hxy n => ?_⟩
    rw [A_apply, A_apply, Real.dist_eq, ← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast]
    apply div_le_of_le_mul₀ (by positivity) hε.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ε fun i _ => ?_).trans (by simp [mul_comm])
    rw [← Real.dist_eq]
    exact (h (by rwa [it i x y])).le
  have cp : IsCompact (closure (Set.range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:ℝ) ‖f‖)
      (isCompact_closedBall _ _)
    · rintro _ x ⟨n,rfl⟩
      rw [mem_closedBall_zero_iff]
      exact ((A T n f).norm_coe_le_norm x).trans (contract T n f)
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := small (half_pos hε)
      refine ⟨δ,hδ,fun y hy g => ?_⟩
      obtain ⟨_,n,rfl⟩ := g
      have := (h y x hy n).trans_lt (half_lt_self hε)
      rw [dist_comm] at this
      exact this
  obtain ⟨g,_,φ,hφ,hg⟩ := cp.tendsto_subseq (x := F) fun n => subset_closure ⟨n,rfl⟩
  exact ⟨φ,hφ,g.toContinuousMap,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg⟩

/-- Step 2: the limit is invariant, so it is constant on the dense orbit. -/
lemma constant {f : C(X,ℝ)} {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : C(X,ℝ)}
    (hg : TendstoUniformly (fun k x => A T (φ k) f x) g atTop) {x₀ : X}
    (hd : DenseRange fun n : ℕ => T^[n] x₀) (x : X) : g x = g x₀ := by
  have inv (x : X) : g (T x) = g x := by
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique ((hg.tendsto_at (T x)).sub (hg.tendsto_at x))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (2*‖f‖)).comp hφ.tendsto_atTop)
    have e : A T (φ k) f (T x) = A T (φ k) (f.comp T) x := by
      rw [A_apply, A_apply]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; rfl
    rw [e]
    exact endpoint T (φ k) f x
  have orb (n : ℕ) : g (T^[n] x₀) = g x₀ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', inv, ih]
  exact congrFun (hd.equalizer g.continuous continuous_const (funext orb)) x

/-- Part (a). -/
lemma partA (hT : ∀ x y, dist (T x) (T y) = dist x y) {x₀ : X}
    (hd : DenseRange fun n : ℕ => T^[n] x₀) (f : C(X,ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ,
      TendstoUniformly (fun k x => A T (φ k) f x) (fun _ => c) atTop := by
  obtain ⟨φ,hφ,g,hg⟩ := subsequence T hT f
  refine ⟨φ,hφ,g x₀,?_⟩
  have : (g : X → ℝ) = fun _ => g x₀ := funext (constant T hφ hg hd)
  rwa [this] at hg

/-- Step 3, part (b): `I(f) = I(A_n f)` tends to the constant. -/
lemma partB (hT : ∀ x y, dist (T x) (T y) = dist x y) {x₀ : X}
    (hd : DenseRange fun n : ℕ => T^[n] x₀) : ∃! I, Mean T I := by
  obtain ⟨_,_,I,hi,_⟩ := extractMean T id tendsto_id fun _ => x₀
  refine ⟨I,hi,fun J hj => ?_⟩
  ext f
  obtain ⟨φ,hφ,c,hc⟩ := partA T hT hd f
  have val {K} (hk : Mean T K) : c = K f := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨k,h0,hs⟩ := ((hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
      (Metric.tendstoUniformly_iff.mp hc ε hε)).exists
    have b := near T hk (A T (φ k) f) c ε hs
    rwa [fixed T hk f h0] at b
  rw [← val hj, ← val hi]
end Motion

/-! ### Step 4: doubling -/

/-- Doubling on the circle. -/
def dbl : C(S,S) := ⟨fun x => 2 • x, by fun_prop⟩

lemma dbl_iterate (i : ℕ) (x : S) : dbl^[i] x = 2^i • x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    change 2 • 2^i • x = _
    rw [smul_smul, pow_succ']

/-- Doubling has a dense orbit (even almost every orbit is dense). -/
lemma dbl_dense : ∃ x₀ : S, DenseRange fun n : ℕ => dbl^[n] x₀ := by
  have erg : Ergodic (dbl : S → S) (volume : Measure S) :=
    AddCircle.ergodic_nsmul (T := 1) (n := 2) (by norm_num)
  let B := TopologicalSpace.countableBasis S
  have hit : ∀ U ∈ B, ∀ᵐ x : S, ∃ n : ℕ, dbl^[n] x ∈ U := by
    intro U hU
    have ho : IsOpen U := (TopologicalSpace.isBasis_countableBasis S).isOpen hU
    have hn : U.Nonempty := TopologicalSpace.nonempty_of_mem_countableBasis hU
    let W : Set S := {x | ∃ n : ℕ, dbl^[n] x ∈ U}
    have oW : IsOpen W := by
      have : W = ⋃ n : ℕ, dbl^[n] ⁻¹' U := by ext; simp [W]
      rw [this]
      exact isOpen_iUnion fun n => ho.preimage (dbl.continuous.iterate n)
    have sub : dbl ⁻¹' W ⊆ W := fun x ⟨n,hx⟩ => ⟨n+1,by rwa [Function.iterate_succ_apply]⟩
    rcases erg.ae_empty_or_univ_of_preimage_ae_le oW.measurableSet.nullMeasurableSet
      (Eventually.of_forall sub) with h | h
    · have z : volume W = 0 := ae_eq_empty.mp h
      exact absurd z ((oW.measure_pos _ (hn.mono fun x hx => ⟨0,hx⟩)).ne')
    · filter_upwards [h] with x hx
      exact hx.mpr trivial
  have all := (ae_ball_iff (TopologicalSpace.countable_countableBasis S)).mpr hit
  obtain ⟨x,hx⟩ := all.exists
  refine ⟨x,?_⟩
  rw [DenseRange, (TopologicalSpace.isBasis_countableBasis S).dense_iff]
  intro U hU _
  obtain ⟨n,hn⟩ := hx U hU
  exact ⟨_,hn,n,rfl⟩

/-- The point `1/(2^m-1)`. -/
def pt (m : ℕ) : S := ((1/(2^m-1) : ℝ) : S)

lemma pt_iterate (m i : ℕ) : dbl^[i] (pt m) = ((2^i/(2^m-1) : ℝ) : S) := by
  rw [dbl_iterate, pt, ← AddCircle.coe_nsmul]
  congr 1; simp [div_eq_mul_inv]

lemma pt_fixed {m : ℕ} (hm : 1 ≤ m) : dbl^[m] (pt m) = pt m := by
  have h : (1:ℝ) < 2^m := one_lt_pow₀ (by norm_num) (by omega)
  have h : (2:ℝ)^m-1 ≠ 0 := by linarith
  rw [pt_iterate, pt, show (2:ℝ)^m/(2^m-1) = 1/(2^m-1) + 1 by field_simp; ring,
    AddCircle.coe_add_period]

/-- The points `2^i/(2^m-1)` with `0 ≤ i < m` lie in `[0,1)` and are different. -/
lemma pt_distinct {m : ℕ} (hm : 2 ≤ m) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : dbl^[i] (pt m) = dbl^[j] (pt m)) : i = j := by
  have big : (2:ℝ)^(m-1) + 1 < 2^m := by
    have : (1:ℝ) < 2^(m-1) := one_lt_pow₀ (by norm_num) (by omega)
    have e : (2:ℝ)^m = 2*2^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have pos : (0:ℝ) < 2^m-1 := by
    have : (0:ℝ) < 2^(m-1) := by positivity
    linarith
  have mem {i : ℕ} (hi : i < m) : (2:ℝ)^i/(2^m-1) ∈ Set.Ico (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [div_lt_one pos]
    have : (2:ℝ)^i ≤ 2^(m-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [pt_iterate, pt_iterate] at h
  have := coe_inj (mem hi) (mem hj) h
  rw [div_left_inj₀ pos.ne'] at this
  exact pow_right_injective₀ (by norm_num) (by norm_num) this

/-- The cycle has the length `m`. -/
lemma pt_period {m : ℕ} (hm : 2 ≤ m) : Function.minimalPeriod dbl (pt m) = m := by
  have per : Function.IsPeriodicPt dbl m (pt m) := pt_fixed (by omega)
  have le := per.minimalPeriod_le (by omega)
  have pos := per.minimalPeriod_pos (by omega)
  by_contra hne
  have := pt_distinct hm (i := Function.minimalPeriod dbl (pt m)) (j := 0) (by omega) (by omega)
    (Function.isPeriodicPt_minimalPeriod dbl (pt m))
  omega

def cycle (m : ℕ) : Set S := (fun i => dbl^[i] (pt m)) '' (range m : Set ℕ)

/-- Cycles of different length are disjoint. -/
lemma cycle_disjoint {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m ≠ n) :
    Disjoint (cycle m) (cycle n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,e⟩
  have p {m : ℕ} (hm : 2 ≤ m) (i : ℕ) : Function.minimalPeriod dbl (dbl^[i] (pt m)) = m := by
    rw [Function.minimalPeriod_apply_iterate, pt_period hm]
    exact ⟨m,by omega,pt_fixed (by omega)⟩
  have e : dbl^[j] (pt n) = dbl^[i] (pt m) := e
  exact h ((p hm i).symm.trans ((congrArg _ e.symm).trans (p hn j)))

/-- The mean of `f` over the cycle of `1/(2^m-1)`. -/
def cycleMean (m : ℕ) : C(S,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i ∈ range m, f (dbl^[i] (pt m))) / m
  map_add' f g := by simp [sum_add_distrib, add_div]
  map_smul' c f := by simp [← mul_sum, mul_div_assoc]

lemma cycleMean_mean {m : ℕ} (hm : 1 ≤ m) : Mean dbl (cycleMean m) := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  refine ⟨by simp [cycleMean, hp], fun f hf => ?_, fun f => ?_⟩
  · exact div_nonneg (sum_nonneg fun i _ => hf _) (by positivity)
  · change (∑ i ∈ range m, f (dbl (dbl^[i] (pt m)))) / m = (∑ i ∈ range m, f (dbl^[i] (pt m))) / m
    congr 1
    simp_rw [← Function.iterate_succ_apply' dbl]
    have a := sum_range_succ (fun i => f (dbl^[i] (pt m))) m
    rw [sum_range_succ', pt_fixed hm] at a
    exact add_right_cancel a

lemma cycleMean_ne {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m ≠ n) :
    cycleMean m ≠ cycleMean n := by
  have cl (m : ℕ) : IsClosed (cycle m) := ((range m).finite_toSet.image _).isClosed
  obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed (cl n) (cl m)
    (cycle_disjoint hn hm h.symm)
  intro e
  have e := LinearMap.congr_fun e f
  have a : cycleMean m f = 1 := by
    change (∑ i ∈ range m, f (dbl^[i] (pt m))) / m = 1
    rw [sum_congr rfl fun i hi => h1 ⟨i,by simpa using hi,rfl⟩]
    have : (m:ℝ) ≠ 0 := by positivity
    simp [this]
  have b : cycleMean n f = 0 := by
    change (∑ i ∈ range n, f (dbl^[i] (pt n))) / n = 0
    rw [sum_congr rfl fun i hi => h0 ⟨i,by simpa using hi,rfl⟩]
    simp
  rw [a, b] at e
  exact one_ne_zero e

/-- `T^i` enlarges small distances by the factor `2^i`. -/
lemma enlarge (i : ℕ) (x y : S) (h : 2^i * dist x y ≤ 1/2) :
    dist (dbl^[i] x) (dbl^[i] y) = 2^i * dist x y := by
  rw [dbl_iterate, dbl_iterate, dist_eq_norm, dist_eq_norm, ← smul_sub]
  rw [dist_eq_norm] at h
  generalize x-y = z at h ⊢
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
  change 2^i * ‖(t:S)‖ ≤ 1/2 at h
  change ‖2^i • (t:S)‖ = 2^i * ‖(t:S)‖
  have p : (0:ℝ) < 2^i := by positivity
  have e : (t:S) = ((t - round t : ℝ) : S) := by
    rw [AddCircle.coe_sub, eq_comm, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round t,by simp⟩
  have n : ‖(t:S)‖ = |t - round t| := by rw [AddCircle.norm_eq]; simp
  rw [n] at h ⊢
  rw [e, ← AddCircle.coe_nsmul]
  have a : |(2^i • (t - round t) : ℝ)| = 2^i * |t - round t| := by
    rw [nsmul_eq_mul, abs_mul]; simp
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [a]; simpa using h), a]

/-- x.ana.orbit-means.isometry.solution. (a) and (b) for a map that keeps distances and has a dense
orbit; (c) doubling has a dense orbit and infinitely many invariant means, and its powers enlarge
small distances. -/
theorem isometry :
    (∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : C(X,X)),
      (∀ x y, dist (T x) (T y) = dist x y) → ∀ x₀ : X, DenseRange (fun n : ℕ => T^[n] x₀) →
      (∀ f, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ,
        TendstoUniformly (fun k x => A T (φ k) f x) (fun _ => c) atTop) ∧
      (∃! I, Mean T I) ∧
      ∀ f, ∃ c, TendstoUniformly (fun n x => A T n f x) (fun _ => c) atTop) ∧
    (∃ x₀ : S, DenseRange fun n : ℕ => dbl^[n] x₀) ∧
    (∀ m, 1 ≤ m → Mean dbl (cycleMean m)) ∧ {I | Mean dbl I}.Infinite ∧
    (∀ (i : ℕ) (x y : S), 2^i * dist x y ≤ 1/2 →
      dist (dbl^[i] x) (dbl^[i] y) = 2^i * dist x y) := by
  refine ⟨fun X _ _ T hT x₀ hd => ?_, dbl_dense, fun m hm => cycleMean_mean hm, ?_, enlarge⟩
  · have : Nonempty X := ⟨x₀⟩
    have b := partB T hT hd
    exact ⟨partA T hT hd, b, (unique_iff T).mp b⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => cycleMean (m+2)) ?_
      fun m => cycleMean_mean (by omega)
    intro m n h
    by_contra hne
    exact cycleMean_ne (by omega) (by omega) (by omega) h

end Arche.Lessons.Next.N14Ergodic.Isometry
