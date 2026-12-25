import Arche.Lessons.First.W4Topology.Graphs
import Arche.Lessons.First.W4Topology.Diagonals
import Arche.Lessons.First.W4Topology.Products
import Mathlib.Data.PNat.Interval

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.top.built.product-map.all-coordinates`, the three problems.
The endless lists are the functions `ℕ+ → ℝ`.
-/

namespace Arche.Developments.AllCoordinates.Claim6

open Set Topology
open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.MetricTopology
open Arche.Lessons.First.W4Topology.Products (isBase_boxes)
open Arche.Lessons.First.W4Topology.Graphs (graph toGraph recip)
open Arche.Lessons.First.W4Topology.Diagonals (diag)

universe u v

/-! ### A distance for endless lists -/

/-- The number `m_n`: the smaller one of `|x_n - y_n|` and `1/n`. -/
noncomputable def m (x y : ℕ+ → ℝ) (n : ℕ+) : ℝ := min |x n - y n| (1 / (n : ℝ))

/-- `d(x, y)`, the largest of the numbers `m_n`. That there is a largest one is `isGreatest_d`. -/
noncomputable def d (x y : ℕ+ → ℝ) : ℝ := sSup (range (m x y))

theorem inv_pos' (n : ℕ+) : 0 < 1 / (n : ℝ) := one_div_pos.2 (Nat.cast_pos.2 n.pos)

theorem m_nonneg (x y : ℕ+ → ℝ) (n : ℕ+) : 0 ≤ m x y n := le_min (abs_nonneg _) (inv_pos' n).le

/-- Only finitely many of the numbers `1/n` are at least `r > 0`. -/
theorem finite_large {r : ℝ} (hr : 0 < r) : {n : ℕ+ | r ≤ 1 / (n : ℝ)}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine (finite_Iic N.succPNat).subset fun n hn => (PNat.coe_le_coe _ _).1 ?_
  have h : (n : ℝ) ≤ 1 / r := (le_one_div hr (Nat.cast_pos.2 n.pos)).1 hn
  have : (n : ℕ) < N := Nat.cast_lt.1 (h.trans_lt hN)
  rw [Nat.succPNat_coe]
  omega

theorem exists_greatest (x y : ℕ+ → ℝ) : ∃ c, IsGreatest (range (m x y)) c := by
  by_cases h : ∀ n, m x y n = 0
  · exact ⟨0, ⟨1, h 1⟩, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have hk : 0 < m x y k := (m_nonneg x y k).lt_of_ne' hk
    have hf : {n | m x y k ≤ m x y n}.Finite :=
      (finite_large hk).subset fun n (hn : m x y k ≤ m x y n) =>
        show m x y k ≤ 1 / (n : ℝ) from hn.trans (min_le_right _ _)
    obtain ⟨l, hl, hmax⟩ := hf.exists_maximalFor (m x y) _ ⟨k, le_refl (m x y k)⟩
    refine ⟨m x y l, ⟨l, rfl⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : m x y k ≤ m x y n
    · exact (le_total (m x y n) (m x y l)).elim id fun h => hmax hn h
    · exact (not_le.1 hn).le.trans hl

theorem isGreatest_d (x y : ℕ+ → ℝ) : IsGreatest (range (m x y)) (d x y) := by
  obtain ⟨c, hc⟩ := exists_greatest x y
  rwa [d, hc.csSup_eq]

theorem m_le_d (x y : ℕ+ → ℝ) (n : ℕ+) : m x y n ≤ d x y := (isGreatest_d x y).2 ⟨n, rfl⟩

theorem d_lt_iff (x y : ℕ+ → ℝ) (r : ℝ) : d x y < r ↔ ∀ n, m x y n < r := by
  refine ⟨fun h n => (m_le_d x y n).trans_lt h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (isGreatest_d x y).1
  exact hn ▸ h n

theorem m_triangle (x y z : ℕ+ → ℝ) (n : ℕ+) : m x y n ≤ m x z n + m z y n := by
  unfold m
  have h := abs_sub_le (x n) (z n) (y n)
  have hp := inv_pos' n
  have h1 := abs_nonneg (x n - z n)
  have h2 := abs_nonneg (z n - y n)
  rcases min_cases |x n - y n| (1 / (n : ℝ)) with a | a <;>
  rcases min_cases |x n - z n| (1 / (n : ℝ)) with b | b <;>
  rcases min_cases |z n - y n| (1 / (n : ℝ)) with c | c <;> linarith

theorem isMetric_d : IsMetric d where
  nonneg x y := (m_nonneg x y 1).trans (m_le_d x y 1)
  eq_zero x y := by
    constructor
    · intro h
      funext n
      have h0 : m x y n = 0 := le_antisymm (h ▸ m_le_d x y n) (m_nonneg x y n)
      rcases min_choice |x n - y n| (1 / (n : ℝ)) with a | a
      · exact sub_eq_zero.1 (abs_eq_zero.1 (a.symm.trans h0))
      · exact absurd (a.symm.trans h0) (inv_pos' n).ne'
    · rintro rfl
      obtain ⟨n, hn⟩ := (isGreatest_d x x).1
      rw [← hn, m, sub_self, abs_zero, min_eq_left (inv_pos' n).le]
  symm x y := by
    have : m x y = m y x := funext fun n => by rw [m, m, abs_sub_comm]
    rw [d, d, this]
  triangle x y z := by
    obtain ⟨n, hn⟩ := (isGreatest_d x y).1
    rw [← hn]
    exact (m_triangle x y z n).trans (add_le_add (m_le_d x z n) (m_le_d z y n))

/-- A ball around `x` restricts finitely many entries, each to an open interval. -/
theorem ball_mem_boxes (x : ℕ+ → ℝ) (r : ℝ) :
    0 < r → ball d x r ∈ Products.boxes fun _ : ℕ+ => (inferInstance : TopologicalSpace ℝ) := by
  classical
  intro hr
  refine ⟨fun n => if 1 / (n : ℝ) < r then univ else Metric.ball (x n) r, fun n => ?_,
    (finite_large hr).subset fun n hn => ?_, ?_⟩
  · by_cases h : 1 / (n : ℝ) < r
    · simp only [ite_eq_left h]
      exact isOpen_univ
    · simp only [ite_eq_right h]
      exact Metric.isOpen_ball
  · by_contra h
    exact hn (ite_eq_left (not_le.1 h))
  · ext y
    change d y x < r ↔ _
    rw [d_lt_iff]
    refine forall_congr' fun n => ?_
    by_cases h : 1 / (n : ℝ) < r
    · simp only [ite_eq_left h]
      exact iff_of_true ((min_le_right _ _).trans_lt h) trivial
    · simp only [ite_eq_right h]
      rw [m, min_lt_iff, or_iff_left h]
      rfl

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_radius {F : Set ℕ+} (hF : F.Finite) {g : ℕ+ → ℝ} (hg : ∀ n, 0 < g n) :
    ∃ r > 0, ∀ n ∈ F, r ≤ g n := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun n hn => hn.elim⟩
  | @insert a F _ _ ih =>
    obtain ⟨r, hr, h⟩ := ih
    refine ⟨min r (g a), lt_min hr (hg a), ?_⟩
    rintro n (rfl | hn)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h n hn)

theorem topology_d : metricTopology d = Pi.topologicalSpace := by
  apply TopologicalSpace.ext
  funext V
  refine propext ⟨fun hV => ?_, fun hV x hx => ?_⟩
  · refine (isBase_boxes.isOpen_iff V).2 (Bases.isUnion_of_forall fun x hx => ?_)
    obtain ⟨r, hr, hrV⟩ := hV x hx
    refine ⟨_, ball_mem_boxes x r hr, ?_, hrV⟩
    change d x x < r
    rwa [(isMetric_d.eq_zero x x).2 rfl]
  · obtain ⟨_, ⟨U, hU, hfin, rfl⟩, hxU, hUV⟩ := isBase_boxes.2 V hV x hx
    choose s hs hsU using fun n => Metric.isOpen_iff.1 (hU n) (x n) (hxU n)
    obtain ⟨r, hr, h⟩ := exists_radius hfin fun n => lt_min (hs n) (inv_pos' n)
    refine ⟨r, hr, fun y hy => hUV fun n => ?_⟩
    by_cases hn : U n = univ
    · rw [hn]
      trivial
    · have hrn := le_min_iff.1 (h n hn)
      rcases min_lt_iff.1 ((d_lt_iff y x r).1 hy n) with a | a
      · exact hsU n (a.trans_le hrn.1)
      · exact absurd a hrn.2.not_gt

/-- Certifies the claim. (1) A map is continuous if and only if `x ↦ (x, f(x))` is a homeomorphism to
the graph with the subspace topology; the graph of a continuous map into a Hausdorff space is closed;
the function `1/x` with the value `0` at `0` has a closed graph and is not continuous. (2) The
diagonal is closed if and only if the space is a Hausdorff space, and then the set where two
continuous maps agree is closed. (3) The numbers `m_n` have a largest one `d(x, y)`, and `d` is a
distance that gives the product topology. -/
theorem certificate :
    ((∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
        (Continuous f ↔ ∃ e : X ≃ₜ graph f, ∀ x, (e x : X × Y) = (x, f x)) ∧
        ((∀ y y' : Y, y ≠ y' → ∃ V V', IsOpen V ∧ IsOpen V' ∧ y ∈ V ∧ y' ∈ V' ∧ V ∩ V' = ∅) →
          Continuous f → IsClosed (graph f))) ∧
      (∀ x, recip x = if x = 0 then 0 else 1 / x) ∧
      IsClosed (graph recip) ∧ ¬ Continuous recip) ∧
    ((∀ (X : Type u) [TopologicalSpace X], IsClosed (diag X) ↔
        ∀ x y : X, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅) ∧
      ∀ (X : Type u) (W : Type v) [TopologicalSpace X] [TopologicalSpace W],
        (∀ x y : X, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅) →
        ∀ f g : W → X, Continuous f → Continuous g → IsClosed {w | f w = g w}) ∧
    ((∀ x y, IsGreatest (range fun n : ℕ+ => min |x n - y n| (1 / (n : ℝ))) (d x y)) ∧
      IsMetric d ∧ metricTopology d = Pi.topologicalSpace) := by
  have hd : ∀ (X : Type u) [TopologicalSpace X], IsClosed (diag X) ↔
      ∀ x y : X, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅ := by
    intro X _
    simp only [Diagonals.isClosed_diag_iff, Diagonals.rectangle_iff]
  refine ⟨⟨fun X Y _ _ f => ⟨?_, fun hY hf => ?_⟩, fun _ => rfl, Graphs.isClosed_graph_recip,
    fun h => Graphs.not_continuousAt_recip h.continuousAt⟩, ⟨hd, fun X W _ _ hX f g hf hg => ?_⟩,
    isGreatest_d, isMetric_d, topology_d⟩
  · rw [Graphs.continuous_iff_homeomorphism]
    exact exists_congr fun e => forall_congr' fun x => Subtype.ext_iff
  · have : T2Space Y := (t2Space_iff Y).2 fun y y' h => by
      simpa only [disjoint_iff_inter_eq_empty] using hY y y' h
    exact Graphs.isClosed_graph hf
  · have : T2Space X := Diagonals.hausdorff_iff.2 ((hd X).2 hX)
    exact Diagonals.isClosed_agree hf hg

end Arche.Developments.AllCoordinates.Claim6
