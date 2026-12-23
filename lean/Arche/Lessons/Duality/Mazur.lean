import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Tactic
import Arche.Lessons.Duality.Separation

/-! The theorem of Mazur. The weak topology of `X` is the topology of `WeakSpace ℝ X`; it is
given by the seminorms `x ↦ |f x|` with `f` in the dual space. -/

namespace Arche.Lessons.Duality.Mazur

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The weak topology is the one given by the seminorms `x ↦ |f x|`. -/
theorem weak_seminorms :
    WithSeminorms (WeakSpace.pairing ℝ X).toSeminormFamily ∧
      ∀ (f : X →L[ℝ] ℝ) (x : X),
        (WeakSpace.pairing ℝ X).toSeminormFamily f (toWeakSpace ℝ X x) = |f x| :=
  ⟨LinearMap.IsWeak.withSeminorms _, fun _ _ => rfl⟩

/-- Step 1, part (a). A hyperplane between a point `x ∉ C` and `C` gives a weakly open set that
contains `x` and does not meet `C`. -/
theorem weakly_closed {C : Set X} (convC : Convex ℝ C) (closedC : IsClosed C) :
    IsClosed (toWeakSpace ℝ X '' C) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x' hx'
  obtain ⟨x, rfl⟩ := (toWeakSpace ℝ X).surjective x'
  have hx : x ∉ C := fun h => hx' ⟨x, h, rfl⟩
  rcases C.eq_empty_or_nonempty with rfl | neC
  · simp
  obtain ⟨f, c, c', h1, h2, h3⟩ := Separation.separate_compact (norm_withSeminorms ℝ X)
    (convex_singleton x) convC (disjoint_singleton_left.2 hx) (singleton_nonempty x) neC
    isCompact_singleton closedC
  have cont : Continuous fun z : WeakSpace ℝ X => WeakSpace.pairing ℝ X z f :=
    LinearMap.IsWeak.continuous_eval _ f
  have openU : IsOpen {z : WeakSpace ℝ X | WeakSpace.pairing ℝ X z f < c'} :=
    isOpen_lt cont continuous_const
  refine mem_of_superset (openU.mem_nhds (show f x < c' from (h1 x rfl).trans_lt h2)) ?_
  rintro _ hz ⟨y, hy, rfl⟩
  exact (h3 y hy).not_gt hz

/-- The convex combinations of finitely many of the points `x n`: a weight function `w` with
finite support gives the point `∑ w n • x n`. -/
def combinations (x : ℕ → X) : Set X :=
  {y | ∃ w : ℕ →₀ ℝ, (∀ n, 0 ≤ w n) ∧ ∑ n ∈ w.support, w n = 1 ∧ ∑ n ∈ w.support, w n • x n = y}

theorem combinations_convex (x : ℕ → X) : Convex ℝ (combinations x) := by
  rintro _ ⟨v, hv, sv, rfl⟩ _ ⟨w, hw, sw, rfl⟩ a b ha hb hab
  refine ⟨a • v + b • w, fun n => ?_, ?_, ?_⟩
  · have := mul_nonneg ha (hv n)
    have := mul_nonneg hb (hw n)
    simp only [add_apply, smul_apply, smul_eq_mul]
    linarith
  · have key (u : ℕ →₀ ℝ) : ∑ n ∈ u.support, u n = Finsupp.linearCombination ℝ (fun _ => (1:ℝ)) u := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [key, map_add, map_smul, map_smul, ← key, ← key, sv, sw]
    simpa using hab
  · have key (u : ℕ →₀ ℝ) : ∑ n ∈ u.support, u n • x n = Finsupp.linearCombination ℝ x u := rfl
    rw [key, map_add, map_smul, map_smul, ← key, ← key]

theorem mem_combinations (x : ℕ → X) (n : ℕ) : x n ∈ combinations x := by
  classical
  refine ⟨Finsupp.single n 1, fun m => ?_, ?_, ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · exact (Finsupp.sum_single_index (h := fun _ t => t) rfl)
  · exact (Finsupp.sum_single_index (h := fun m t => t • x m) (zero_smul _ _)).trans (one_smul _ _)

/-- Step 2, part (b). The norm closure of the convex combinations is weakly closed by (a), so it
contains the weak limit. -/
theorem weak_limit {x : ℕ → X} {a : X}
    (h : ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 (f a))) :
    a ∈ closure (combinations x) := by
  have closed := weakly_closed (combinations_convex x).closure isClosed_closure
  have ind : IsInducing fun (z : WeakSpace ℝ X) (f : X →L[ℝ] ℝ) => WeakSpace.pairing ℝ X z f :=
    ⟨rfl⟩
  have lim : Tendsto (fun n => toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X a)) :=
    ind.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 h)
  obtain ⟨b, hb, e⟩ := closed.mem_of_tendsto lim
    (Eventually.of_forall fun n => ⟨x n, subset_closure (mem_combinations x n), rfl⟩)
  rwa [← (toWeakSpace ℝ X).injective e]

/-- `ana.duality.mazur.proof`. (a) A convex set that is closed in the norm is closed in the weak
topology. (b) If `x n` converges weakly to `a`, some convex combinations `y k` of finitely many of
the `x n` converge to `a` in the norm. -/
theorem mazur (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∀ C : Set X, Convex ℝ C → IsClosed C → IsClosed (toWeakSpace ℝ X '' C)) ∧
    (∀ (x : ℕ → X) (a : X),
      (∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 (f a))) →
      ∃ w : ℕ → ℕ →₀ ℝ, (∀ k n, 0 ≤ w k n) ∧ (∀ k, ∑ n ∈ (w k).support, w k n = 1) ∧
        Tendsto (fun k => ‖∑ n ∈ (w k).support, w k n • x n - a‖) atTop (𝓝 0)) := by
  refine ⟨fun C h1 h2 => weakly_closed h1 h2, fun x a h => ?_⟩
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 (weak_limit h)
  choose w h0 h1 h2 using hy
  refine ⟨w, h0, h1, ?_⟩
  simp only [h2]
  exact tendsto_iff_norm_sub_tendsto_zero.1 lim

end Arche.Lessons.Duality.Mazur
