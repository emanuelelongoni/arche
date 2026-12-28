import Arche.Lessons.Next.N4Functions.BoundedCompact
import Arche.Lessons.Next.N4Functions.ConvexChoice

/-! Continuous functions above a function and between two functions, from constants near each point. -/

namespace Arche.Lessons.Next.N4Functions.Between
open Set Filter Topology

universe u
variable {X : Type u} [MetricSpace X]

/-- Each point has a neighbourhood on which `g` is bounded above. -/
def LocallyBelow (g : X → ℝ) : Prop := ∀ p, ∃ N ∈ 𝓝 p, ∃ c, ∀ x ∈ N, g x ≤ c

/-- Step 1. The allowed values at `x` are the numbers from `g x` on. -/
theorem part_a {g : X → ℝ} (hg : LocallyBelow g) : ∃ f : X → ℝ, Continuous f ∧ ∀ x, g x ≤ f x := by
  refine ConvexChoice.average (fun x => Ici (g x)) (fun x => convex_Ici _) fun p => ?_
  obtain ⟨N, hN, c, hc⟩ := hg p
  obtain ⟨U, hU, oU, hp⟩ := mem_nhds_iff.1 hN
  exact ⟨U, oU, hp, fun _ => c, continuousOn_const, fun x hx => hc x (hU hx)⟩

/-- Step 2. The allowed values at `x` are the numbers between `g x` and `h x`. -/
theorem part_b {g h : X → ℝ} (hgh : ∀ x, g x < h x) (hg : ∀ c, IsOpen {x | g x < c})
    (hh : ∀ c, IsOpen {x | c < h x}) : ∃ f : X → ℝ, Continuous f ∧ ∀ x, g x < f x ∧ f x < h x := by
  refine ConvexChoice.average (fun x => Ioo (g x) (h x)) (fun x => convex_Ioo _ _) fun p => ?_
  obtain ⟨c, h1, h2⟩ := exists_between (hgh p)
  exact ⟨{x | g x < c} ∩ {x | c < h x}, (hg c).inter (hh c), ⟨h1, h2⟩, fun _ => c,
    continuousOn_const, fun x hx => hx⟩

/-- Step 3. The absolute value of an unbounded continuous function. -/
theorem part_c (hX : ¬ CompactSpace X) : ∃ g : X → ℝ, LocallyBelow g ∧ ¬ ∃ M, ∀ x, g x ≤ M := by
  obtain ⟨f, hf, hu⟩ := BoundedCompact.unbounded hX
  exact ⟨fun x => |f x|, fun p => ⟨{x | |f x| < |f p| + 1},
    (isOpen_lt hf.abs continuous_const).mem_nhds (lt_add_one |f p|), |f p| + 1, fun x hx => le_of_lt hx⟩,
    hu⟩

/-- `x.top.functions.between.solution`. The three parts. -/
theorem solution (X : Type u) [MetricSpace X] :
    (∀ g : X → ℝ, LocallyBelow g → ∃ f : X → ℝ, Continuous f ∧ ∀ x, g x ≤ f x) ∧
    (∀ g h : X → ℝ, (∀ x, g x < h x) → (∀ c, IsOpen {x | g x < c}) → (∀ c, IsOpen {x | c < h x}) →
      ∃ f : X → ℝ, Continuous f ∧ ∀ x, g x < f x ∧ f x < h x) ∧
    (¬ CompactSpace X → ∃ g : X → ℝ, LocallyBelow g ∧ ¬ ∃ M, ∀ x, g x ≤ M) :=
  ⟨fun _ => part_a, fun _ _ => part_b, part_c⟩

end Arche.Lessons.Next.N4Functions.Between
