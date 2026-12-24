import Arche.Lessons.NetworkFlows.Network

/-!
# A largest flow for real capacities (comb.flows.max-flow.proof)
-/

namespace Arche.Lessons.NetworkFlows.MaxFlow
open Finset
open Arche.Lessons.Matchings.Flow (net cap Cut Bounds Feasible balance weak)
open Arche.Lessons.NetworkFlows.Network

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {c f : V → V → ℝ}

/-- Step 1, first part: a largest flow has no augmenting path. -/
lemma no_path (ne : s ≠ t) (hf : Feasible s t c f)
    (h : ∀ g, Feasible s t c g → net g s ≤ net f s) : ¬ ∃ k x, Augmenting c f s t k x := by
  rintro ⟨k, x, p⟩
  obtain ⟨d, l, pos⟩ := exists_largest ne p
  obtain ⟨g, e⟩ := send_flow ne hf p l.1.1 l.1.2
  have := h _ g
  linarith

/-- Step 1, second part: without an augmenting path the points that can be reached by open steps
form a cut that is used completely. -/
lemma reachable_cut (hf : Feasible s t c f) (h : ¬ ∃ k x, Augmenting c f s t k x) :
    ∃ S, Cut s t S ∧ net f s = cap c S := by
  classical
  let S : Finset V := univ.filter fun y => ∃ n x, Walk (Open c f) s y n x
  have hs : s ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨0, fun _ => s, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have ht : t ∉ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    rintro ⟨n, x, w⟩
    obtain ⟨m, -, z, hz⟩ := simple w
    exact h ⟨m, z, hz⟩
  have closed : ∀ x ∈ S, ∀ y ∉ S, ¬ Open c f x y := by
    intro x hx y hy o
    apply hy
    simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨n, z, hz⟩ := hx
    exact ⟨n + 1, _, hz.snoc o⟩
  refine ⟨S, ⟨hs, ht⟩, ?_⟩
  rw [balance hf ⟨hs, ht⟩]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hy := mem_compl.mp hy
  have r0 : room c f x y ≤ 0 := not_lt.mp fun p =>
    closed x hx y hy ⟨by rintro rfl; exact hy hx, p⟩
  have full : f x y = c x y := by
    have := hf.1 x y
    have := hf.1 y x
    unfold room at r0
    linarith
  have empty : f y x = 0 := by
    have := hf.1 x y
    have := hf.1 y x
    unfold room at r0
    linarith
  change f x y - f y x = c x y
  rw [full, empty, sub_zero]

/-- comb.flows.max-flow.proof (a). For a flow these are equivalent: its value is the largest one;
it has no augmenting path; its value is the capacity of some cut. -/
theorem criterion (ne : s ≠ t) (hf : Feasible s t c f) :
    List.TFAE [∀ g, Feasible s t c g → net g s ≤ net f s,
      ¬ ∃ k x, Augmenting c f s t k x,
      ∃ S, Cut s t S ∧ cap c S = net f s] := by
  tfae_have 1 → 2 := no_path ne hf
  tfae_have 2 → 3 := fun h => by
    obtain ⟨S, hS, e⟩ := reachable_cut hf h
    exact ⟨S, hS, e.symm⟩
  tfae_have 3 → 1 := by
    rintro ⟨S, hS, e⟩ g hg
    exact e ▸ weak hg hS
  tfae_finish

omit [DecidableEq V] in
/-- Step 2: the flows form a closed and bounded set, and the value is continuous on it. -/
lemma exists_largest_flow (hc : Capacity c) :
    ∃ f, Feasible s t c f ∧ ∀ g, Feasible s t c g → net g s ≤ net f s := by
  have cont : ∀ x, Continuous fun f : V → V → ℝ => net f x := by
    intro x
    unfold net
    fun_prop
  have closed : IsClosed {f : V → V → ℝ | Feasible s t c f} := by
    simp only [Feasible, Bounds, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (cont x) continuous_const
  have bounded : Bornology.IsBounded {f : V → V → ℝ | Feasible s t c f} :=
    (Metric.isBounded_Icc (0 : V → V → ℝ) c).subset
      fun f hf => ⟨fun i j => (hf.1 i j).1, fun i j => (hf.1 i j).2⟩
  have zero : Feasible s t c 0 := ⟨fun i j => ⟨le_rfl, hc.1 i j⟩, by simp [net]⟩
  obtain ⟨f, hf, m⟩ := (Metric.isCompact_of_isClosed_isBounded closed bounded).exists_isMaxOn
    ⟨0, zero⟩ (cont s).continuousOn
  exact ⟨f, hf, fun g hg => m hg⟩

/-- comb.flows.max-flow.proof (b). There is a flow with the largest value, and this value is the
smallest capacity of a cut. -/
theorem maximum (ne : s ≠ t) (hc : Capacity c) :
    ∃ f, Feasible s t c f ∧ (∀ g, Feasible s t c g → net g s ≤ net f s) ∧
      ∃ S, Cut s t S ∧ cap c S = net f s ∧ ∀ T, Cut s t T → cap c S ≤ cap c T := by
  obtain ⟨f, hf, m⟩ := exists_largest_flow (s := s) (t := t) hc
  obtain ⟨S, hS, e⟩ := ((criterion ne hf).out 1 3).mp m
  exact ⟨f, hf, m, S, hS, e, fun T hT => e ▸ weak hf hT⟩

/-- comb.flows.max-flow.proof. Both parts together. -/
theorem certificate (ne : s ≠ t) (hc : Capacity c) :
    (∀ f, Feasible s t c f → List.TFAE [∀ g, Feasible s t c g → net g s ≤ net f s,
      ¬ ∃ k x, Augmenting c f s t k x, ∃ S, Cut s t S ∧ cap c S = net f s]) ∧
    ∃ f, Feasible s t c f ∧ (∀ g, Feasible s t c g → net g s ≤ net f s) ∧
      ∃ S, Cut s t S ∧ cap c S = net f s ∧ ∀ T, Cut s t T → cap c S ≤ cap c T :=
  ⟨fun _ hf => criterion ne hf, maximum ne hc⟩

end Arche.Lessons.NetworkFlows.MaxFlow
