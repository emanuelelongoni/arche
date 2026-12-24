import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Every metric space lies in a space of bounded functions, by differences of distances. -/
namespace Arche.Lessons.Metrisation.Kuratowski
open Set Filter Topology
open scoped ENNReal
variable {X : Type*} [MetricSpace X]

/-- The function `y ↦ d(x,y) - d(a,y)`. -/
def diff (a x y : X) : ℝ := dist x y - dist a y

/-- The triangle inequality for two distance functions. -/
lemma gap (x x' y : X) : |dist x y - dist x' y| ≤ dist x x' := abs_dist_sub_le x x' y

/-- Bounded functions on an index set, with the supremum norm. -/
abbrev Bounded (S : Type*) := lp (fun _ : S => ℝ) ∞

lemma diffBounded (a x : X) {S : Type*} (q : S → X) :
    Memℓp (fun s => diff a x (q s)) ∞ :=
  memℓp_infty ⟨dist x a, by rintro _ ⟨s, rfl⟩; exact gap x a (q s)⟩

/-- The differences of distances, read at the points `q s`. -/
def read (a : X) {S : Type*} (q : S → X) (x : X) : Bounded S := ⟨_, diffBounded a x q⟩

/-- The map `i` of Kuratowski: all distances are read. -/
def i (a : X) : X → Bounded X := read a id

@[simp] lemma read_apply (a : X) {S : Type*} (q : S → X) (x : X) (s : S) :
    read a q x s = dist x (q s) - dist a (q s) := rfl

/-- Step 1. The value at `x'` shows that the bound is reached. -/
theorem all (a x x' : X) :
    IsLUB (range fun y => |i a x y - i a x' y|) (dist x x') := by
  constructor
  · rintro _ ⟨y, rfl⟩
    simpa [i] using gap x x' y
  · intro c hc
    simpa [i] using hc ⟨x', rfl⟩

/-- Step 2. A dense sequence comes close enough to `x'`. -/
theorem countable (a : X) {q : ℕ → X} (hq : DenseRange q) (x x' : X) :
    IsLUB (range fun n => |read a q x n - read a q x' n|) (dist x x') := by
  constructor
  · rintro _ ⟨n, rfl⟩
    simpa using gap x x' (q n)
  · intro c hc
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨n, hn⟩ := hq.exists_dist_lt x' (half_pos he)
    have h : |read a q x n - read a q x' n| ≤ c := hc ⟨n, rfl⟩
    have low : dist x x' - 2 * (ε / 2) ≤ dist x (q n) - dist x' (q n) := by
      linarith [dist_triangle x (q n) x', dist_comm x' (q n)]
    have := le_abs_self (read a q x n - read a q x' n)
    simp only [read_apply] at this h
    linarith

omit [MetricSpace X] in
lemma normOf {S : Type*} [Nonempty S] (f g : Bounded S) {c : ℝ}
    (h : IsLUB (range fun s => |f s - g s|) c) : ‖f - g‖ = c := by
  rw [lp.norm_eq_ciSup]
  exact h.sSup_eq

/-- Step 3. In a convex combination that is a limit of points `i (y n)`, look at `y n` itself. -/
theorem hull (a : X) {f : Bounded X} (hf : f ∈ convexHull ℝ (range (i a)))
    (lim : f ∈ closure (range (i a))) : f ∈ range (i a) := by
  have : Nonempty X := ⟨a⟩
  obtain ⟨ι, _, w, z, w0, w1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hf
  choose p hp using hz
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! h
    have : ∑ k, w k ≤ 0 := Finset.sum_nonpos fun k _ => h k
    linarith
  set f := ∑ k, w k • z k
  have value (y : X) : f y = ∑ k, w k * dist (p k) y - dist a y := by
    have : f y = ∑ k, w k * (dist (p k) y - dist a y) := by
      simp only [f, ← hp, FunLike.coe_sum, Finset.sum_apply]
      rfl
    rw [this]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul]
  obtain ⟨g, hg, tg⟩ := mem_closure_iff_seq_limit.mp lim
  choose y hy using hg
  have close (n : ℕ) : w k * dist (p k) (y n) ≤ ‖f - i a (y n)‖ := by
    have cancel : f (y n) - i a (y n) (y n) = ∑ k, w k * dist (p k) (y n) := by
      rw [value]; simp [i]
    calc w k * dist (p k) (y n) ≤ ∑ k, w k * dist (p k) (y n) :=
          Finset.single_le_sum (f := fun k => w k * dist (p k) (y n))
            (fun j _ => mul_nonneg (w0 j) dist_nonneg) (Finset.mem_univ k)
      _ = (f - i a (y n)) (y n) := cancel.symm
      _ ≤ ‖(f - i a (y n)) (y n)‖ := Real.le_norm_self _
      _ ≤ ‖f - i a (y n)‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
  have small : Tendsto (fun n => ‖f - i a (y n)‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := f)).sub tg
    simpa [hy] using this.norm
  have ty : Tendsto y atTop (𝓝 (p k)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => (w k)⁻¹ * ‖f - i a (y n)‖) (fun n => ?_) (by simpa using small.const_mul _))
    rw [dist_comm, le_inv_mul_iff₀ hk]
    exact close n
  have ti : Tendsto (fun n => i a (y n)) atTop (𝓝 (i a (p k))) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have same (n : ℕ) : dist (i a (y n)) (i a (p k)) = dist (y n) (p k) := by
      rw [dist_eq_norm, normOf _ _ (all a _ _)]
    simpa only [same] using tendsto_iff_dist_tendsto_zero.mp ty
  exact ⟨p k, tendsto_nhds_unique ti (by simpa only [hy] using tg)⟩

/-- `top.metrisation.kuratowski.proof`. Parts (a), (b) and (c), for a metric space with the
chosen point `a`; `Bounded S` is the normed space of the bounded real functions on `S`. -/
theorem kuratowski (a : X) :
    ((∀ x, ∃ c, ∀ y, |dist x y - dist a y| ≤ c) ∧
      (∀ x y, i a x y = dist x y - dist a y) ∧ ∀ x x', ‖i a x - i a x'‖ = dist x x') ∧
    (∀ q : ℕ → X, DenseRange q →
      (∀ x, ∃ c, ∀ n, |dist x (q n) - dist a (q n)| ≤ c) ∧
      ∀ x x', ⨆ n, |(dist x (q n) - dist a (q n)) - (dist x' (q n) - dist a (q n))| =
        dist x x') ∧
    convexHull ℝ (range (i a)) ∩ closure (range (i a)) = range (i a) := by
  have : Nonempty X := ⟨a⟩
  refine ⟨⟨fun x => ⟨dist x a, gap x a⟩, fun _ _ => rfl, fun x x' => normOf _ _ (all a x x')⟩,
    fun q hq => ⟨fun x => ⟨dist x a, fun n => gap x a (q n)⟩, fun x x' => ?_⟩, ?_⟩
  · exact (countable a hq x x').sSup_eq
  · exact Subset.antisymm (fun f hf => hull a hf.1 hf.2)
      (subset_inter (subset_convexHull ℝ _) subset_closure)

end Arche.Lessons.Metrisation.Kuratowski
