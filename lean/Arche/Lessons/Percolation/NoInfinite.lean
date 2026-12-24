import Mathlib
import Arche.Lessons.Percolation.Critical
import Arche.Lessons.Percolation.Uniqueness
import Arche.Lessons.Percolation.Arms

/-! Harris's theorem by the argument of Zhang: for `p = 1/2` there is no infinite cluster in the
square grid. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.NoInfinite
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Symmetry Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.ContourCount Arche.Lessons.Percolation.Separation
open Arche.Lessons.Percolation.Rectangle Arche.Lessons.Percolation.Strands
open Arche.Lessons.Percolation.FalseMany Arche.Lessons.Percolation.Arms

/-! ### The uniqueness for the square grid -/

/-- The grid `ℤ^2` of `Lattice` is the square grid of `Grid`. -/
def plane : Lattice.lattice 2 ≃g grid where
  toEquiv := finTwoArrowEquiv ℤ
  map_rel_iff' := fun {u v} => by
    change |u 0 - v 0| + |u 1 - v 1| = 1 ↔ ∑ i, |u i - v i| = 1
    rw [Fin.sum_univ_two]

/-- Almost surely the square grid has at most one infinite cluster. -/
lemma unique (p : I) : ∀ᵐ ω ∂law grid.edgeSet p, (infiniteClusters ω).Subsingleton := by
  have h := Uniqueness.uniqueness (d := 2) (by norm_num) p
  rw [← map_pull plane p] at h
  filter_upwards [ae_of_ae_map (measurable_pull plane).aemeasurable h] with ω a
  rintro _ ⟨i, v, rfl⟩ _ ⟨j, w, rfl⟩
  obtain ⟨v, rfl⟩ := plane.surjective v
  obtain ⟨w, rfl⟩ := plane.surjective w
  have := a ⟨(infinite_pull plane ω v).mpr i, v, rfl⟩ ⟨(infinite_pull plane ω w).mpr j, w, rfl⟩
  rw [cluster_pull, cluster_pull] at this
  exact plane.surjective.preimage_injective this

/-! ### Step 3 -/

variable {n : ℕ}

/-- All edges at the square are closed except for the exits `l` and `r`. -/
def two (n : ℕ) (i j : ℤ) : grid.edgeSet → Bool :=
  fun e => decide (e = edge (false, -(n : ℤ) - 1, i) ∨ e = edge (false, (n : ℤ), j))

/-- The event `D` for the exit `l` from `(-n, i)` to the left and the exit `r` from `(n, j)` to the
right. -/
def D (n : ℕ) (i j : ℤ) : Set (grid.edgeSet → Bool) :=
  {ω | (|i| ≤ n ∧ |j| ≤ n) ∧ ((cluster (cut (square n) ω) (-(n : ℤ) - 1, i)).Infinite ∧
    (cluster (cut (square n) ω) ((n : ℤ) + 1, j)).Infinite) ∧
    Arm (dualSquare n) {e | e.1 ∈ part n 1} (dualState ω) ∧
    Arm (dualSquare n) {e | e.1 ∈ part n 3} (dualState ω)}

/-- A change of the edges at `S` does not concern the closed dual paths outside of `S*`. -/
lemma exists_dualArm (hn : 1 ≤ n) {ω η : grid.edgeSet → Bool}
    (same : ∀ e ∉ touch (square n), η e = ω e) {P : Set Pt}
    (h : Arm (dualSquare n) {e | e.1 ∈ P} (dualState ω)) :
    ∃ f, DualArm n η f ∧ f 0 ∈ dualSquare n ∧ f 0 ∈ P := by
  obtain ⟨f, inj, f0, e, out, adj⟩ := exists_path h
  refine ⟨f, ⟨inj, fun k => ?_, fun k h => out k h.2⟩, f0, e⟩
  obtain ⟨g, o⟩ := adj k
  refine ⟨g, ?_⟩
  rw [← o]
  obtain ⟨m, hm⟩ := (crossName.trans edge).surjective ⟨s(f k, f (k + 1)), g⟩
  have hm : cross (edge m) = ⟨s(f k, f (k + 1)), g⟩ := (cross_edge m).trans hm
  have ends : s((ends (crossName m)).1, (ends (crossName m)).2) = s(f k, f (k + 1)) := by
    rw [← edge_val, ← cross_edge, hm]
  rw [← hm, dualState_cross, dualState_cross, same]
  intro t
  obtain ⟨h1, h2⟩ := (touch_iff hn m).mp t
  rcases Sym2.eq_iff.mp ends with ⟨-, x⟩ | ⟨x, -⟩
  · exact out k (x ▸ h2)
  · exact out k (x ▸ h1)

/-- Step 3. If `D` holds and the edges at `S` are changed as described, there are two infinite
clusters. -/
lemma two_clusters (hn : 1 ≤ n) {i j : ℤ} {ω : grid.edgeSet → Bool} (h : ω ∈ D n i j) :
    ¬ (infiniteClusters (mix (touch (square n)) (two n i j) ω)).Subsingleton := by
  obtain ⟨⟨hi, hj⟩, ⟨il, ir⟩, up, down⟩ := h
  set η := mix (touch (square n)) (two n i j) ω
  have same : ∀ e ∉ touch (square n), η e = ω e := fun e he => mix_of_notMem he
  rw [← cut_congr same] at il ir
  have inf : ∀ {v}, (cluster (cut (square n) η) v).Infinite → (cluster η v).Infinite := fun h =>
    h.mono (cluster_mono (cut_le _ _) _)
  obtain ⟨f, F, f0, f1⟩ := exists_dualArm hn same up
  obtain ⟨g, G, g0, g1⟩ := exists_dualArm hn same down
  have sep := separate hn hi hj (η := η) (fun m hm h1 h2 => by
    have : η (edge m) = two n i j (edge m) := mix_of_mem hm
    rw [this, two]
    simp only [edge.injective.eq_iff, h1, h2, or_self, decide_false]) F G ⟨f0, f1⟩ ⟨g0, g1⟩
  intro s
  have e := s ⟨inf il, _, rfl⟩ ⟨inf ir, _, rfl⟩
  exact sep (show _ ∈ cluster η _ from e ▸ mem_cluster_self _ _)

/-- So `D` has the probability `0`. -/
lemma D_null (hn : 1 ≤ n) (i j : ℤ) : law grid.edgeSet half (D n i j) = 0 :=
  modify (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    (touch_finite (Crossings.finite_square n) neighbours_finite) (two n i j)
    (ae_iff.mp (unique half)) fun _ => two_clusters hn

/-! ### Step 2 and the theorem -/

/-- Almost surely there is no infinite cluster. -/
theorem none : law grid.edgeSet half {ω | Percolates ω} = 0 := by
  refine (Critical.zero_or_one half).resolve_right fun one => ?_
  -- a large square
  have large := eventually_large (S := fun n => square n)
    (fun m n l v hv => ⟨hv.1.trans (by exact_mod_cast l), hv.2.trans (by exact_mod_cast l)⟩)
    (fun v => ⟨(max |v.1| |v.2|).toNat, by
      have := le_max_left |v.1| |v.2|
      have := le_max_right |v.1| |v.2|
      constructor <;> omega⟩) one
  have large' := eventually_large (S := fun n => dualSquare n)
    (fun m n l v ⟨h1, h2, h3, h4⟩ => ⟨by omega, by omega, by omega, by omega⟩)
    (fun v => ⟨(max |v.1| |v.2|).toNat, by
      have := le_max_left |v.1| |v.2|
      have := le_max_right |v.1| |v.2|
      have := neg_abs_le v.1
      have := neg_abs_le v.2
      have := le_abs_self v.1
      have := le_abs_self v.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩) one
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := ((large.and large').and (eventually_ge_atTop 1)).exists
  -- each of the four conditions has a probability larger than `7/8`
  let L : Set (grid.edgeSet → Bool) := {ω | Arm (square n) (exits 2) ω}
  let R : Set (grid.edgeSet → Bool) := {ω | Arm (square n) (exits 0) ω}
  let U : Set (grid.edgeSet → Bool) := {ω | Arm (dualSquare n) {e | e.1 ∈ part n 1} (dualState ω)}
  let W : Set (grid.edgeSet → Bool) := {ω | Arm (dualSquare n) {e | e.1 ∈ part n 3} (dualState ω)}
  have pL : 7 / 8 < (law grid.edgeSet half).real L := open_arms h1 2
  have pR : 7 / 8 < (law grid.edgeSet half).real R := open_arms h1 0
  have dual_law : ∀ i, (law grid.edgeSet half).real
      {ω | Arm (dualSquare n) {e | e.1 ∈ part n i} (dualState ω)} =
      (law dual.edgeSet half).real {ω | Arm (dualSquare n) {e | e.1 ∈ part n i} ω} := fun i =>
    congrArg ENNReal.toReal (law_dualState (measurableSet_arm _ _))
  have pU : 7 / 8 < (law grid.edgeSet half).real U := (dual_arms h2 1).trans_eq (dual_law 1).symm
  have pW : 7 / 8 < (law grid.edgeSet half).real W := (dual_arms h2 3).trans_eq (dual_law 3).symm
  have mL : MeasurableSet L := measurableSet_arm _ _
  have mR : MeasurableSet R := measurableSet_arm _ _
  have mU : MeasurableSet U := measurable_dualState (measurableSet_arm _ _)
  have mW : MeasurableSet W := measurable_dualState (measurableSet_arm _ _)
  -- so all four hold together with a probability larger than `1/2`
  have pos : 1 / 2 < (law grid.edgeSet half).real ((L ∩ R) ∩ (U ∩ W)) := by
    have sub : ((L ∩ R) ∩ (U ∩ W))ᶜ ⊆ (Lᶜ ∪ Rᶜ) ∪ (Uᶜ ∪ Wᶜ) := by
      intro ω; simp only [mem_compl_iff, mem_inter_iff, mem_union]; tauto
    have b := (measureReal_mono (μ := law grid.edgeSet half) sub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
    rw [probReal_compl_eq_one_sub ((mL.inter mR).inter (mU.inter mW)), probReal_compl_eq_one_sub mL,
      probReal_compl_eq_one_sub mR, probReal_compl_eq_one_sub mU, probReal_compl_eq_one_sub mW] at b
    linarith
  -- there are only countably many pairs `(l, r)`
  have cover : (L ∩ R) ∩ (U ∩ W) ⊆ ⋃ i : ℤ, ⋃ j : ℤ, D n i j := by
    rintro ω ⟨⟨⟨s, hs, t, ht, e, a, inf⟩, ⟨s', hs', t', ht', e', a', inf'⟩⟩, up, down⟩
    obtain ⟨x, y⟩ := s
    obtain ⟨x', y'⟩ := s'
    obtain rfl : t = (x - 1, y) := e.trans (by simp [Paths.vec, sub_eq_add_neg])
    obtain rfl : t' = (x' + 1, y') := e'.trans (by simp [Paths.vec])
    simp only [square, mem_ofPred_eq, abs_le] at hs hs' ht ht'
    obtain rfl : x = -(n : ℤ) := by omega
    obtain rfl : x' = (n : ℤ) := by omega
    exact mem_iUnion₂.mpr ⟨y, y', ⟨abs_le.mpr hs.2, abs_le.mpr hs'.2⟩, ⟨inf, inf'⟩, up, down⟩
  have null : law grid.edgeSet half ((L ∩ R) ∩ (U ∩ W)) = 0 :=
    measure_mono_null cover (measure_iUnion_null fun i => measure_iUnion_null fun j => D_null hn i j)
  rw [measureReal_def, null, ENNReal.toReal_zero] at pos
  linarith

/-- prob.percolation.no-infinite.proof. For `p = 1/2` almost surely all clusters of the square grid are
finite, and so the critical value is at least `1/2`. -/
theorem noInfinite : (∀ᵐ ω ∂law grid.edgeSet half, ∀ v, (cluster ω v).Finite) ∧
    (1 : ℝ) / 2 ≤ pc grid := by
  have h : ∀ᵐ ω ∂law grid.edgeSet half, ¬ Percolates ω := by simpa [ae_iff] using none
  refine ⟨h.mono fun ω n v => not_infinite.mp fun i => n ⟨v, i⟩, ?_⟩
  have : half ≤ pc grid := le_sSup none
  exact this

end Arche.Lessons.Percolation.NoInfinite
