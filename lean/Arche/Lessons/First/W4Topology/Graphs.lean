import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The graph of a function: when it is a copy of the source, and when it is closed. -/

namespace Arche.Lessons.First.W4Topology.Graphs

open Set Topology Filter

variable {X Y : Type*}

/-- The graph of `f`. As a type it carries the subspace topology of `X × Y`. -/
def graph (f : X → Y) : Set (X × Y) := {z | ∃ x, z = (x, f x)}

/-- The map `γ(x) = (x, f(x))` from `X` to the graph. -/
def toGraph (f : X → Y) (x : X) : graph f := ⟨(x, f x), x, rfl⟩

/-- Step 1: the first projection is inverse to `γ`. -/
def graphEquiv (f : X → Y) : X ≃ graph f where
  toFun := toGraph f
  invFun z := z.1.1
  left_inv _ := rfl
  right_inv := by rintro ⟨_, x, rfl⟩; rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Step 1: the inverse of `γ` is always continuous. -/
theorem continuous_inverse (f : X → Y) : Continuous (graphEquiv f).symm :=
  continuous_fst.comp continuous_subtypeVal

/-- Step 1: `γ` is continuous exactly if `f` is. -/
theorem continuous_toGraph (f : X → Y) : Continuous (toGraph f) ↔ Continuous f := by
  rw [continuous_induced_rng, continuous_prodMk]
  exact ⟨fun h => h.2, fun h => ⟨continuous_id, h⟩⟩

/-- Step 1: `f` is continuous if and only if `γ` is a homeomorphism. -/
theorem continuous_iff_homeomorphism (f : X → Y) :
    Continuous f ↔ ∃ e : X ≃ₜ graph f, ∀ x, e x = toGraph f x := by
  constructor
  · intro hf
    exact ⟨⟨graphEquiv f, (continuous_toGraph f).2 hf, continuous_inverse f⟩, fun _ => rfl⟩
  · rintro ⟨e, he⟩
    apply (continuous_toGraph f).1
    rw [← funext he]
    exact e.continuous

/-- Step 2: the graph of a continuous function into a Hausdorff space is closed. -/
theorem isClosed_graph [T2Space Y] {f : X → Y} (hf : Continuous f) : IsClosed (graph f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  have hne : f x ≠ y := fun h => hxy ⟨x, by rw [h]⟩
  obtain ⟨V, V', hV, hV', hx, hy, hd⟩ := t2_separation hne
  refine ⟨(f ⁻¹' V) ×ˢ V', ?_, (hV.preimage hf).prod hV', ⟨hx, hy⟩⟩
  rintro _ ⟨h1, h2⟩ ⟨x', rfl⟩
  exact disjoint_left.1 hd h1 h2

/-- The function with `f(x) = 1/x` for `x ≠ 0` and `f(0) = 0`. -/
noncomputable def recip (x : ℝ) : ℝ := if x = 0 then 0 else 1 / x

/-- Step 3: its graph is a hyperbola together with the origin. -/
theorem graph_recip : graph recip = {z : ℝ × ℝ | z.1 * z.2 = 1} ∪ {(0, 0)} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨x', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    by_cases hx : x = 0
    · right; simp [recip, hx]
    · left; simp [recip, hx]
  · rintro (h | h)
    · have h : x * y = 1 := h
      have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one h
      refine ⟨x, ?_⟩
      rw [recip, ite_eq_right hx, eq_one_div_of_mul_eq_one_right h]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨0, by simp [recip]⟩

theorem isClosed_graph_recip : IsClosed (graph recip) := by
  rw [graph_recip]
  exact (isClosed_singleton.preimage (continuous_fst.mul continuous_snd)).union
    isClosed_singleton

/-- Step 3: `f(1/n) = n` does not tend to `f(0) = 0`. -/
theorem not_continuousAt_recip : ¬ ContinuousAt recip 0 := by
  intro h
  have hlim : Tendsto (fun n : ℕ => recip (1 / ((n : ℝ) + 1))) atTop (𝓝 (recip 0)) :=
    h.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : ∀ n : ℕ, recip (1 / ((n : ℝ) + 1)) = n + 1 := fun n => by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [recip, ite_eq_right (one_div_ne_zero this), one_div_one_div]
  have h0 : recip 0 = 0 := ite_eq_left rfl
  rw [funext hval, h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- Certifies `x.top.built.graph.solution`: (a) `f` is continuous if and only if `γ` is a
homeomorphism; (b) the graph of a continuous function into a Hausdorff space is closed; (c) the
function `1/x`, with the value `0` at `0`, has a closed graph and is not continuous at `0`. -/
theorem graphs :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f ↔ ∃ e : X ≃ₜ graph f, ∀ x, e x = toGraph f x) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (f : X → Y),
      Continuous f → IsClosed (graph f)) ∧
    (IsClosed (graph recip) ∧ ¬ ContinuousAt recip 0) ∧
    ¬ ∀ f : ℝ → ℝ, IsClosed (graph f) → Continuous f :=
  ⟨fun _ _ _ _ => continuous_iff_homeomorphism, fun _ _ _ _ _ _ => isClosed_graph,
    ⟨isClosed_graph_recip, not_continuousAt_recip⟩,
    fun h => not_continuousAt_recip (h recip isClosed_graph_recip).continuousAt⟩

end Arche.Lessons.First.W4Topology.Graphs
