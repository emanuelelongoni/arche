import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.CountableProduct
noncomputable section
variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
def w (i : ℕ) : ℝ := (1 / 2) ^ (i + 1)
private theorem pos (i : ℕ) : 0 < w i := by unfold w; positivity
private theorem sw : Summable w := (summable_nat_add_iff 1).2 summable_geometric_two
private theorem total : ∑' i, w i = 1 := by
  have h := summable_geometric_two.sum_add_tsum_nat_add 1
  rw [tsum_geometric_two, Finset.sum_range_one, pow_zero] at h
  exact add_left_cancel (h.trans (by norm_num : (2 : ℝ) = 1 + 1))

def term (x y : ∀ i, X i) (i : ℕ) := w i * dist (x i) (y i)
def d (x y : ∀ i, X i) := ∑' i, term x y i
private theorem nn (x y : ∀ i, X i) (i : ℕ) : 0 ≤ term x y i :=
  mul_nonneg (pos i).le dist_nonneg

variable (b : ∀ i (x y : X i), dist x y ≤ 1)
include b
private theorem dom (x y : ∀ i, X i) (i : ℕ) : term x y i ≤ w i :=
  mul_le_of_le_one_right (pos i).le (b i _ _)
private theorem st (x y : ∀ i, X i) : Summable (term x y) :=
  .of_nonneg_of_le (nn x y) (dom b x y) sw
private theorem lower (x y : ∀ i, X i) (i : ℕ) : term x y i ≤ d x y :=
  (st b x y).le_tsum i (fun j _ => nn x y j)

@[instance_reducible] private def metric (b : ∀ i (x y : X i), dist x y ≤ 1) : MetricSpace (∀ i, X i) where
  dist := d
  dist_self x := by simp [d,term]
  dist_comm x y := by simp only [d,term,dist_comm]
  dist_triangle x y z := by
    unfold d
    rw [← (st b x y).tsum_add (st b y z)]
    apply (st b x z).tsum_le_tsum _ ((st b x y).add (st b y z))
    intro i
    unfold term
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (pos i).le
  eq_of_dist_eq_zero := by
    intro x y h
    funext i
    have e := lower b x y i
    change d x y = 0 at h
    rw [h] at e
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right e (pos i)) dist_nonneg)

private theorem small (x : ∀ i, X i) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, d y x < ε := by
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add w).eventually (gt_mem_nhds (half_pos he))).exists
  have near : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, dist (y i) (x i) < ε / 2 :=
    (eventually_all_finset _).mpr fun i _ =>
      Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) _ (half_pos he)
  filter_upwards [near] with y hy
  have head : ∑ i ∈ Finset.range N, term y x i ≤ ε / 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, w i * (ε / 2) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi).le (pos i).le
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (half_pos he).le
          ((sw.sum_le_tsum _ (fun i _ => (pos i).le)).trans total.le)
  have tail : ∑' i, term y x (i + N) < ε / 2 :=
    lt_of_le_of_lt (((summable_nat_add_iff N).2 (st b y x)).tsum_le_tsum
      (fun i => dom b y x _) ((summable_nat_add_iff N).2 sw)) hN
  unfold d
  rw [← (st b y x).sum_add_tsum_nat_add N]
  exact (add_lt_add_of_le_of_lt head tail).trans_eq (add_halves ε)

omit b in
private theorem balls {A : Type*} (m : MetricSpace A) (x : A) :
    (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | dist y x < r}) :=
  Metric.nhds_basis_ball

private theorem agrees : (metric b).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    Pi.topologicalSpace (Y := X) := by
  apply TopologicalSpace.ext_nhds
  intro x
  have hb := balls (metric b) x
  apply le_antisymm
  · rw [nhds_pi,Filter.le_pi]
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hb.mem_of_mem (i := w i * ε) (mul_pos (pos i) he)] with y hy
    exact lt_of_mul_lt_mul_left ((lower b y x i).trans_lt hy) (pos i).le
  · exact hb.ge_iff.mpr (small b x)

omit b in
private theorem diagonal [∀ i, CompactSpace (X i)] (u : ℕ → ∀ i, X i) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  choose limit next mono conv using fun i (r : ℕ → ℕ) =>
    CompactSpace.tendsto_subseq (fun k => u (r k) i)
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun i r => r ∘ next i r)
  have step (i : ℕ) : row (i+1) = row i ∘ next i (row i) := rfl
  have inc (i : ℕ) : StrictMono (row i) := by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (mono i _)
  let φ := fun k => row (k+1) k
  have strict : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact inc (k+1) (lt_of_lt_of_le (Nat.lt_succ_self k) ((mono (k+1) (row (k+1))).id_le (k+1)))
  have nested (n m : ℕ) (h : n ≤ m) (k : ℕ) :
      ∃ j ≥ k, row m k = row n j := by
    induction m, h using Nat.le_induction generalizing k with
    | base => exact ⟨k,le_rfl,rfl⟩
    | succ m _ ih =>
      obtain ⟨j,hj,e⟩ := ih (next m (row m) k)
      exact ⟨j,le_trans ((mono m _).id_le k) hj,e⟩
  refine ⟨fun i => limit i (row i), φ, strict, tendsto_pi_nhds.mpr fun i => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (conv i (row i)) ε he)
  filter_upwards [eventually_ge_atTop (max i N)] with k hk
  obtain ⟨j,hj,e⟩ := nested (i+1) (k+1) (by omega) k
  change dist (u (row (k+1) k) i) _ < ε
  rw [e,step]
  exact hN j (by omega)

/-- top.compact.countable-product.proof. Index zero is the first coordinate, of weight one half. -/
theorem countable :
    (∃ m : MetricSpace (∀ i, X i), (∀ x y, @dist _ m.toDist x y = d x y) ∧
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace (Y := X)) ∧
    (∀ (u : ℕ → ∀ i, X i) a, Tendsto u atTop (𝓝 a) ↔
      ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (a i))) ∧
    ((∀ i, CompactSpace (X i)) → CompactSpace (∀ i, X i)) := by
  refine ⟨⟨metric b,fun _ _ => rfl,agrees b⟩,fun _ _ => tendsto_pi_nhds,fun hc => ?_⟩
  apply isCompact_univ_iff.mp
  apply IsSeqCompact.isCompact
  intro u _
  obtain ⟨a,φ,hφ,ha⟩ := diagonal u
  exact ⟨a,trivial,φ,hφ,ha⟩
end
end Arche.Lessons.CompactSpaces.CountableProduct
