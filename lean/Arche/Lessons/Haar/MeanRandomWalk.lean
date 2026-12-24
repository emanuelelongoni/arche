import Mathlib
import Arche.Lessons.Haar.Mean

noncomputable section
namespace Arche.Lessons.Haar.MeanRandomWalk
open Mean Filter Topology Set
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]

def w (i : ℕ) : ℝ := (1/2 : ℝ)^i / 2
lemma pos (i : ℕ) : 0 < w i := by unfold w; positivity
lemma mass : HasSum w 1 := by unfold w; simpa using hasSum_geometric_two.div_const 2

variable (b : Bool) (g : ℕ → G)

def T : Op G := ∑' i, w i • tr b (g i)

lemma series : HasSum (fun i => w i • tr b (g i)) (T b g) := by
  unfold T
  refine (Summable.of_norm_bounded (f := fun i => w i • tr b (g i)) mass.summable (fun i => ?_)).hasSum
  apply ContinuousLinearMap.opNorm_le_bound _ (pos i).le
  intro f
  change ‖w i • tr b (g i) f‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (pos i).le]
  exact mul_le_mul_of_nonneg_left (contract (basic b _) f) (pos i).le

lemma limitAv : T b g ∈ closure (av b) := by
  have lim := (mass.tendsto_sum_nat.inv₀ one_ne_zero).smul (series b g).tendsto_sum_nat
  rw [inv_one,one_smul] at lim
  apply isClosed_closure.mem_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := Finset.sum_pos (s := Finset.range n) (fun i _ => pos i)
    ⟨0, Finset.mem_range.mpr hn⟩
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  exact subset_closure ((convex_convexHull ℝ _).sum_mem
    (fun i _ => mul_nonneg (inv_nonneg.mpr hp.le) (pos i).le)
    (by rw [← Finset.mul_sum,inv_mul_cancel₀ hp.ne']) (fun i _ => basic b (g i)))

lemma Tstable {f h : F G} (hh : h ∈ Q b f) : T b g h ∈ Q b f := by
  have ct : Continuous fun a : Op G => a h := by fun_prop
  exact closure_minimal (t := (fun a : Op G => a h) ⁻¹' Q b f)
    (fun _ ha => stable hh ha) (isClosed_closure.preimage ct) (limitAv b g)

lemma Tbound (h : F G) : ‖T b g h‖ ≤ ‖h‖ := by
  exact closure_minimal (t := {a : Op G | ‖a h‖ ≤ ‖h‖})
    (fun _ ha => contract ha h) (isClosed_le (by fun_prop) continuous_const) (limitAv b g)

lemma Tone : T b g (K 1) = K 1 := by
  exact closure_minimal (t := {a : Op G | a (K 1) = K 1})
    (fun _ ha => fixK ha 1) (isClosed_eq (by fun_prop) continuous_const) (limitAv b g)

/-- top.haar.mean.proof-by-random-walk step 1. Average the iterates, extract a
uniformly convergent subsequence and telescope the defect. -/
theorem stationary (f : F G) : ∃ h ∈ Q b f, T b g h = h := by
  let u := fun n : ℕ => (T b g)^[n] f
  have step (n : ℕ) : u (n+1) = T b g (u n) := Function.iterate_succ_apply' _ _ _
  have mem (n : ℕ) : u n ∈ Q b f := by
    induction n with
    | zero =>
      apply subset_closure
      exact ⟨_,basic b 1,by change tr b 1 f = f; ext x; change f (τ b 1 x) = f x; simp [τ]⟩
    | succ n ih => rw [step]; exact Tstable b g ih
  have bound (n : ℕ) : ‖u n‖ ≤ ‖f‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [step]; exact (Tbound b g _).trans ih
  let a := fun n : ℕ => (1 : ℝ) / (n+1)
  let H := fun n => a n • ∑ i ∈ Finset.range (n+1), u i
  have inQ (n : ℕ) : H n ∈ Q b f := by
    have cv : Convex ℝ (Q b f) := by unfold Q; rw [orbit]; exact (convex_convexHull _ _).closure
    unfold H
    rw [Finset.smul_sum]
    exact cv.sum_mem (fun _ _ => by unfold a; positivity)
      (by simp [a,show (n : ℝ)+1 ≠ 0 by positivity]) (fun i _ => mem i)
  obtain ⟨h,hh,φ,hφ,hlim⟩ := (compactQ b f).tendsto_subseq inQ
  have small (n : ℕ) : ‖T b g (H n) - H n‖ ≤ a n * (‖f‖ + ‖f‖) := by
    unfold H
    rw [map_smul,map_sum,← smul_sub,← Finset.sum_sub_distrib]
    simp_rw [← step]
    rw [Finset.sum_range_sub,norm_smul,Real.norm_of_nonneg (by unfold a; positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (bound _) (bound _)))
      (by unfold a; positivity)
  have lim : Tendsto (fun n => T b g (H n) - H n) atTop (𝓝 0) := by
    apply squeeze_zero_norm small
    simpa using (show Tendsto a atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (‖f‖ + ‖f‖)
  exact ⟨h,hh,sub_eq_zero.mp (tendsto_nhds_unique
    (((T b g).continuous.continuousAt.tendsto.comp hlim).sub hlim)
    (lim.comp hφ.tendsto_atTop))⟩

/-- top.haar.mean.proof-by-random-walk step 2. Equality at a maximum forces
equality at every step of positive weight, hence on a dense set. -/
theorem constant (dense : DenseRange g) (h : F G) (hh : T b g h = h) : K (peak h) = h := by
  obtain ⟨x,hx,ub⟩ := maximum h
  have s := (ContinuousMap.evalCLM ℝ (M := ℝ) x).hasSum
    ((ContinuousLinearMap.apply ℝ (F G) h).hasSum (series b g))
  change HasSum (fun i => w i * h (τ b (g i) x)) (T b g h x) at s
  rw [hh,hx] at s
  have t := mass.mul_right (peak h)
  rw [one_mul] at t
  have eq (i : ℕ) : h (τ b (g i) x) = peak h := by
    by_contra hn
    have lt := s.summable.tsum_lt_tsum (i := i)
      (fun j => mul_le_mul_of_nonneg_left (ub (τ b (g j) x)) (pos j).le)
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne (ub _) hn) (pos i)) t.summable
    rw [s.tsum_eq,t.tsum_eq] at lt
    exact lt_irrefl _ lt
  have sur : Function.Surjective fun z => τ b z x := by
    intro y
    refine ⟨if b then x⁻¹*y else y*x⁻¹,?_⟩
    cases b <;> simp [τ]
  have dr := sur.denseRange.comp dense (by cases b <;> simp [τ] <;> fun_prop)
  exact DFunLike.coe_injective (dr.equalizer (K (G := G) (peak h)).continuous h.continuous
    (funext fun i => (eq i).symm))

/-- top.haar.mean.proof-by-random-walk. The two walks supply the constants
for the commuting-averages construction, independently of minimization. -/
theorem meanByWalk : FullResult G := by
  obtain ⟨steps,hd⟩ := TopologicalSpace.exists_dense_seq G
  apply completeMean
  intro side f
  obtain ⟨h,hm,he⟩ := stationary side steps f
  exact ⟨peak h,by rw [constant side steps hd h he]; exact hm⟩
end Arche.Lessons.Haar.MeanRandomWalk
