import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-!
Partitions of unity on a metric space, from the distances to the outside. Only what exceeds half of
the greatest of these distances is kept.
-/

namespace Arche.Lessons.Next.N4Functions.Partition
open Set Filter Topology Function

universe u v w
variable {X : Type u} [MetricSpace X] {J : Type w} {V : J → Set X}

/-! ### Step 2 -/

open Classical in
/-- The smaller of 1 and the distance to the outside of `V`, and 1 if nothing is outside. -/
noncomputable def depth (V : Set X) (x : X) : ℝ :=
  if V = univ then 1 else min 1 (Metric.infDist x Vᶜ)

lemma depth_continuous (V : Set X) : Continuous (depth V) := by
  unfold depth
  split_ifs
  · exact continuous_const
  · exact continuous_const.min (Metric.continuous_infDist_pt _)

lemma depth_nonneg (V : Set X) (x : X) : 0 ≤ depth V x := by
  unfold depth
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one Metric.infDist_nonneg

lemma depth_le_one (V : Set X) (x : X) : depth V x ≤ 1 := by
  unfold depth
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- The function is positive exactly on `V`. -/
lemma depth_pos {V : Set X} (hV : IsOpen V) (x : X) : 0 < depth V x ↔ x ∈ V := by
  unfold depth
  split_ifs with h
  · simp [h]
  · have ne : (Vᶜ).Nonempty := nonempty_compl.2 h
    rw [lt_min_iff, and_iff_right zero_lt_one, ← not_iff_not, not_lt, ← mem_compl_iff,
      hV.isClosed_compl.mem_iff_infDist_zero ne]
    exact ⟨fun h => h.antisymm Metric.infDist_nonneg, fun h => h.le⟩

lemma depth_zero {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∉ V) : depth V x = 0 :=
  (not_lt.1 fun h => hx ((depth_pos hV x).1 h)).antisymm (depth_nonneg V x)

/-- The greatest of the numbers `depth (V j) x`. That it is attained is `top_attained`. -/
noncomputable def top (V : J → Set X) (x : X) : ℝ := ⨆ j, depth (V j) x

lemma le_top (V : J → Set X) (j : J) (x : X) : depth (V j) x ≤ top V x :=
  le_ciSup (f := fun j => depth (V j) x) ⟨1, by rintro _ ⟨j, rfl⟩; exact depth_le_one _ x⟩ j

/-- In a neighbourhood of a point `top` is the greatest of finitely many of the functions. -/
lemma near (oV : ∀ j, IsOpen (V j)) (cover : ⋃ j, V j = univ) (lf : LocallyFinite V) (x : X) :
    ∃ (F : Finset J) (hF : F.Nonempty), ∀ᶠ y in 𝓝 x,
      top V y = F.sup' hF fun j => depth (V j) y := by
  obtain ⟨N, hN, fin⟩ := lf x
  obtain ⟨j₀, hj₀⟩ := iUnion_eq_univ_iff.1 cover x
  have h₀ : j₀ ∈ fin.toFinset := fin.mem_toFinset.2 ⟨x, hj₀, mem_of_mem_nhds hN⟩
  refine ⟨fin.toFinset, ⟨j₀, h₀⟩, ?_⟩
  filter_upwards [hN] with y hy
  have : Nonempty J := ⟨j₀⟩
  refine le_antisymm (ciSup_le fun j => ?_) (Finset.sup'_le _ _ fun j _ => le_top V j y)
  by_cases hj : y ∈ V j
  · exact Finset.le_sup' (fun j => depth (V j) y) (fin.mem_toFinset.2 ⟨y, hj, hy⟩)
  · rw [depth_zero (oV j) hj]
    exact (depth_nonneg (V j₀) y).trans (Finset.le_sup' (fun j => depth (V j) y) h₀)

lemma top_attained (oV : ∀ j, IsOpen (V j)) (cover : ⋃ j, V j = univ) (lf : LocallyFinite V)
    (x : X) : ∃ j, depth (V j) x = top V x := by
  obtain ⟨F, hF, h⟩ := near oV cover lf x
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hF fun j => depth (V j) x
  exact ⟨j, (h.self_of_nhds.trans hj).symm⟩

lemma top_pos (oV : ∀ j, IsOpen (V j)) (cover : ⋃ j, V j = univ) (x : X) : 0 < top V x := by
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.1 cover x
  exact ((depth_pos (oV j) x).2 hj).trans_le (le_top V j x)

lemma top_continuous (oV : ∀ j, IsOpen (V j)) (cover : ⋃ j, V j = univ) (lf : LocallyFinite V) :
    Continuous (top V) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨F, hF, h⟩ := near oV cover lf x
  exact ((Continuous.finset_sup'_apply hF fun j _ => depth_continuous (V j)).continuousAt).congr
    (h.mono fun _ hy => hy.symm)

/-! ### Step 3 -/

/-- What exceeds half of the greatest number. -/
noncomputable def cut (V : J → Set X) (j : J) (x : X) : ℝ := max 0 (depth (V j) x - top V x / 2)

/-- The set where the function is at least half of the greatest number. -/
def core (V : J → Set X) (j : J) : Set X := {x | top V x / 2 ≤ depth (V j) x}

lemma cut_nonneg (j : J) (x : X) : 0 ≤ cut V j x := le_max_left _ _

lemma cut_core {j : J} {x : X} (h : cut V j x ≠ 0) : x ∈ core V j := by
  by_contra hx
  have hx : depth (V j) x < top V x / 2 := not_le.1 hx
  exact h (max_eq_left (by linarith))

lemma core_subset (oV : ∀ j, IsOpen (V j)) (cover : ⋃ j, V j = univ) (j : J) : core V j ⊆ V j :=
  fun x hx => (depth_pos (oV j) x).1 ((half_pos (top_pos oV cover x)).trans_le hx)

/-- The sum of all `cut V j`, and the sum of those with `i j = k`, divided by it. -/
noncomputable def total (V : J → Set X) (x : X) : ℝ := ∑ᶠ j, cut V j x

open Classical in
noncomputable def part {I : Type v} (V : J → Set X) (i : J → I) (k : I) (x : X) : ℝ :=
  ∑ᶠ j, if i j = k then cut V j x else 0

/-- The step from a covering that is finite near each point to the weights. The indices of the finer
covering form an arbitrary set `J`, and `V j` lies in `U (i j)`. -/
theorem weights {I : Type v} {U : I → Set X} (oV : ∀ j, IsOpen (V j)) (cover : ⋃ j, V j = univ)
    (lf : LocallyFinite V) (i : J → I) (hi : ∀ j, V j ⊆ U (i j)) :
    ∃ ρ : I → X → ℝ, (∀ k, Continuous (ρ k)) ∧ (∀ k x, ρ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, closure {x | ρ k x ≠ 0} ⊆ U k) ∧
      (∀ x, ∃ N ∈ 𝓝 x, {k | ∃ y ∈ N, ρ k y ≠ 0}.Finite) ∧
      ∀ x, {k | ρ k x ≠ 0}.Finite ∧ ∑ᶠ k, ρ k x = 1 := by
  classical
  have cont (j : J) : Continuous (cut V j) := continuous_const.max
    ((depth_continuous _).sub ((top_continuous oV cover lf).div_const 2))
  have inV {j : J} {x : X} (h : cut V j x ≠ 0) : x ∈ V j := core_subset oV cover j (cut_core h)
  -- the sums are finite near each point
  have fin (x : X) : {j | cut V j x ≠ 0}.Finite :=
    (lf.point_finite x).subset fun j hj => inV hj
  have ifne {k : I} {j : J} {x : X} (h : (if i j = k then cut V j x else 0) ≠ 0) :
      i j = k ∧ cut V j x ≠ 0 := by
    by_cases hk : i j = k
    · exact ⟨hk, by simpa [hk] using h⟩
    · simp [hk] at h
  have total_sum (x : X) : total V x = ∑ j ∈ (fin x).toFinset, cut V j x :=
    finsum_eq_sum_of_support_subset _ fun j hj => by simpa using hj
  have part_sum (k : I) (x : X) :
      part V i k x = ∑ j ∈ (fin x).toFinset, if i j = k then cut V j x else 0 :=
    finsum_eq_sum_of_support_subset _ fun j hj => by simpa using (ifne hj).2
  -- the sum of all is continuous and positive
  have total_cont : Continuous (total V) :=
    continuous_finsum cont (lf.subset fun j x hx => inV hx)
  have total_pos (x : X) : 0 < total V x := by
    obtain ⟨j, hj⟩ := top_attained oV cover lf x
    have hp : 0 < cut V j x := by
      refine lt_max_of_lt_right ?_
      rw [hj]; linarith [top_pos oV cover x]
    rw [total_sum]
    exact Finset.sum_pos' (fun j _ => cut_nonneg j x) ⟨j, by simpa using hp.ne', hp⟩
  have part_cont (k : I) : Continuous (part V i k) := by
    refine continuous_finsum (fun j => ?_) (lf.subset fun j x hx => inV (ifne hx).2)
    split_ifs
    · exact cont j
    · exact continuous_const
  have part_nonneg (k : I) (x : X) : 0 ≤ part V i k x := by
    rw [part_sum]
    exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [cut_nonneg j x, le_rfl]
  have part_le (k : I) (x : X) : part V i k x ≤ total V x := by
    rw [part_sum, total_sum]
    exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, cut_nonneg j x]
  -- where a part is not 0, one of its terms is not 0
  have term {k : I} {x : X} (h : part V i k x / total V x ≠ 0) : ∃ j, i j = k ∧ cut V j x ≠ 0 := by
    have h1 : part V i k x ≠ 0 := fun h0 => h (by rw [h0, zero_div])
    by_contra! hn
    refine h1 ((finsum_congr fun j => ?_).trans finsum_zero)
    by_contra hj
    exact (ifne hj).2 (hn j (ifne hj).1)
  have near_fin (x : X) : ∃ N ∈ 𝓝 x, {k | ∃ y ∈ N, part V i k y / total V y ≠ 0}.Finite := by
    obtain ⟨N, hN, hf⟩ := lf x
    refine ⟨N, hN, (hf.image i).subset ?_⟩
    rintro k ⟨y, hy, h⟩
    obtain ⟨j, hj, hc⟩ := term h
    exact ⟨j, ⟨y, inV hc, hy⟩, hj⟩
  refine ⟨fun k x => part V i k x / total V x,
    fun k => (part_cont k).div total_cont fun x => (total_pos x).ne',
    fun k x => ⟨div_nonneg (part_nonneg k x) (total_pos x).le,
      (div_le_one (total_pos x)).2 (part_le k x)⟩, fun k => ?_, near_fin, fun x => ?_⟩
  · -- the union of the sets `core V j` with `i j = k` is closed
    have closed : IsClosed (⋃ j : {j // i j = k}, core V j.1) := by
      refine LocallyFinite.isClosed_iUnion ?_ fun j =>
        isClosed_le ((top_continuous oV cover lf).div_const 2) (depth_continuous _)
      exact (lf.comp_injective Subtype.val_injective).subset fun j => core_subset oV cover j.1
    refine (closure_minimal (fun x hx => ?_) closed).trans (iUnion_subset fun j => ?_)
    · obtain ⟨j, hj, hc⟩ := term hx
      exact mem_iUnion.2 ⟨⟨j, hj⟩, cut_core hc⟩
    · exact (core_subset oV cover j.1).trans ((hi j.1).trans (by rw [j.2]))
  · have hf : {k | part V i k x / total V x ≠ 0}.Finite := by
      obtain ⟨N, hN, h⟩ := near_fin x
      exact h.subset fun k hk => ⟨x, mem_of_mem_nhds hN, hk⟩
    refine ⟨hf, ?_⟩
    rw [finsum_eq_sum_of_support_subset (s := (fin x).toFinset.image i) _ fun k hk => ?_]
    · rw [← Finset.sum_div, div_eq_one_iff_eq (total_pos x).ne', total_sum]
      simp only [part_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem i hj)]
    · obtain ⟨j, hj, hc⟩ := term hk
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, by simpa using hc, hj⟩)

/-- `top.functions.partition.proof`. Every open covering of a metric space has a partition of unity.
Step 1, the finer covering, is the theorem that metric spaces are paracompact. -/
theorem partition (X : Type u) [MetricSpace X] {I : Type v} (U : I → Set X)
    (oU : ∀ k, IsOpen (U k)) (cover : ⋃ k, U k = univ) :
    ∃ ρ : I → X → ℝ, (∀ k, Continuous (ρ k)) ∧ (∀ k x, ρ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, closure {x | ρ k x ≠ 0} ⊆ U k) ∧
      (∀ x, ∃ N ∈ 𝓝 x, {k | ∃ y ∈ N, ρ k y ≠ 0}.Finite) ∧
      ∀ x, {k | ρ k x ≠ 0}.Finite ∧ ∑ᶠ k, ρ k x = 1 := by
  obtain ⟨V, oV, hV, lf, sub⟩ := precise_refinement U oU cover
  exact weights oV hV lf id sub

end Arche.Lessons.Next.N4Functions.Partition
