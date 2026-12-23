import Mathlib

noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace Arche.Lessons.Packing.Density

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

set_option linter.dupNamespace false in
def Packing (P : Set (Space n)) : Prop :=
  P.Pairwise fun p q => 2 ≤ dist p q

def cut (P : Set (Space n)) (R : ℝ) := P ∩ closedBall 0 R

def ratio (P : Set (Space n)) (R : ℝ) : ℝ :=
  ((cut P R).ncard : ℝ) / R ^ n

def upperDensity (P : Set (Space n)) := limsup (ratio P) atTop

lemma finite_cut {P : Set (Space n)} (h : Packing P) (R : ℝ) : (cut P R).Finite := by
  have hc := (isCompact_closedBall (0 : Space n) R).inter_left
    (Metric.isClosed_of_pairwise_le_dist (by norm_num : (0:ℝ) < 2) h)
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  refine ⟨ball x 2, isOpen_ball, ?_⟩
  ext y
  constructor
  · intro hy
    exact show y = x from by
      by_contra hn
      exact (not_lt.mpr (h hy.2.1 hx.1 hn)) hy.1
  · rintro rfl
    exact ⟨mem_ball_self (by norm_num), hx⟩

def V (n : ℕ) := volume.real (ball (0 : Space n) 1)

lemma V_pos : 0 < V n :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

variable [NeZero n]

omit [NeZero n] in
lemma vol (x : Space n) {R : ℝ} (hr : 0 ≤ R) :
    volume.real (closedBall x R) = R ^ n * V n := by
  simp [Measure.addHaar_real_closedBall _ _ hr, V]

lemma ratio_bound {P : Set (Space n)} (h : Packing P) :
    IsBoundedUnder (· ≤ ·) atTop (ratio P) := by
  refine ⟨2 ^ n, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  let s := (finite_cut h R).toFinset
  have mem (p) : p ∈ s ↔ p ∈ cut P R := Finite.mem_toFinset _
  have hd : (↑s : Set (Space n)).PairwiseDisjoint (fun p => ball p 1) := by
    intro p hp q hq hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    have := h ((mem p).mp hp).1 ((mem q).mp hq).1 hn
    linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_left p q x]
  have sub : (⋃ p ∈ s, ball p 1) ⊆ closedBall 0 (2*R) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    apply mem_closedBall.mpr
    linarith [dist_triangle x p 0, mem_ball.mp hx,
      mem_closedBall.mp ((mem p).mp hp).2]
  have hv := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne),
    vol _ (by linarith)] at hv
  have unit (p : Space n) : volume.real (ball p 1) = V n := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, vol _ zero_le_one, one_pow, one_mul]
  simp only [unit, Finset.sum_const, nsmul_eq_mul, mul_pow] at hv
  change ratio P R ≤ _
  rw [ratio, div_le_iff₀ (pow_pos (by linarith : 0 < R) n), ncard_eq_toFinset_card _ (finite_cut h R)]
  exact le_of_mul_le_mul_right hv V_pos

end Arche.Lessons.Packing.Density
