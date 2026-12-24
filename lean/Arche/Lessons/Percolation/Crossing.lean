import Mathlib
import Arche.Lessons.Percolation.Parity

/-! Crossing a rectangle: either an open path crosses it from left to right, or a path of closed dual
edges from the bottom to the top (`Parity`), and at `1/2` both have the probability `1/2`. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Crossing
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Parity Arche.Lessons.Percolation.Strands
open Arche.Lessons.Percolation.Symmetry Arche.Lessons.Percolation.Rectangle

variable {n : ℕ} {ω : grid.edgeSet → Bool}

/-! ### Step 3: one half -/

/-- Turning by a right angle, from the dual grid to the grid: `(x, y)` goes to a translate of
`(y, -x)`. -/
def turn (n : ℕ) : dual ≃g grid where
  toFun c := (c.2 + 1, n - c.1)
  invFun v := (n - v.2, v.1 - 1)
  left_inv c := by ext <;> simp
  right_inv v := by ext <;> simp
  map_rel_iff' := fun {c d} => by
    change |c.2 + 1 - (d.2 + 1)| + |(n : ℤ) - c.1 - (n - d.1)| = 1 ↔ |c.1 - d.1| + |c.2 - d.2| = 1
    rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm d.1, add_comm]

/-- It maps `R*` to `R`. -/
lemma turn_mem (c : Pt) : turn n c ∈ rect n ↔ c ∈ rectDual n := by
  change (0 ≤ c.2 + 1 ∧ c.2 + 1 ≤ n + 1 ∧ 0 ≤ n - c.1 ∧ n - c.1 ≤ n) ↔
    (0 ≤ c.1 ∧ c.1 ≤ n ∧ -1 ≤ c.2 ∧ c.2 ≤ n)
  omega

lemma pathIn_turn {η : dual.edgeSet → Bool} {c d : Pt}
    (h : PathIn (openGraph η) (rectDual n) c d) :
    PathIn (openGraph (pull (turn n).symm η)) (rect n) (turn n c) (turn n d) := by
  obtain ⟨w, -, hw⟩ := h
  have a : ∀ {x y}, (openGraph η).Adj x y →
      (openGraph (pull (turn n).symm η)).Adj (turn n x) (turn n y) := fun {x y} h => by
    refine (adj_pull (turn n).symm η _ _).mp ?_
    rwa [RelIso.symm_apply_apply, RelIso.symm_apply_apply]
  let f : openGraph η →g openGraph (pull (turn n).symm η) := ⟨turn n, a⟩
  refine pathIn_of_walk (w.map f) fun x hx => ?_
  rw [SimpleGraph.Walk.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (turn_mem y).mpr (hw y hy)

lemma pathIn_turn_symm {η : dual.edgeSet → Bool} {u v : Pt}
    (h : PathIn (openGraph (pull (turn n).symm η)) (rect n) u v) :
    PathIn (openGraph η) (rectDual n) ((turn n).symm u) ((turn n).symm v) := by
  obtain ⟨w, -, hw⟩ := h
  let f : openGraph (pull (turn n).symm η) →g openGraph η :=
    ⟨(turn n).symm, fun h => (adj_pull (turn n).symm η _ _).mpr h⟩
  refine pathIn_of_walk (w.map f) fun x hx => ?_
  rw [SimpleGraph.Walk.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  refine (turn_mem _).mp ?_
  change turn n ((turn n).symm y) ∈ rect n
  rw [RelIso.apply_symm_apply]
  exact hw y hy

/-- The bottom and the top become the left and the right side. -/
lemma crossesDual_iff : CrossesDual n ω ↔ Crosses n (pull (turn n).symm (dualState ω)) := by
  constructor
  · rintro ⟨a, b, ha, hb, p⟩
    refine ⟨_, _, ?_, ?_, pathIn_turn p⟩
    · change a.2 + 1 = 0; omega
    · change b.2 + 1 = n + 1; omega
  · rintro ⟨u, v, hu, hv, p⟩
    refine ⟨_, _, ?_, ?_, pathIn_turn_symm p⟩
    · change u.1 - 1 = -1; omega
    · change v.1 - 1 = n; omega

lemma measurableSet_crosses (n : ℕ) : MeasurableSet {ω | Crosses n ω} := by
  -- a path in `R` is a path that uses only edges with both ends in `R`
  let S : Set grid.edgeSet := {e | ∀ x ∈ e.1, x ∈ rect n}
  let cl : (grid.edgeSet → Bool) → grid.edgeSet → Bool := fun ω => mix S ω fun _ => false
  have mc : Measurable cl := (measurable_mix S).comp (measurable_id.prodMk measurable_const)
  have on : ∀ ω, ∀ e ∈ S, cl ω e = ω e := fun ω e he => mix_of_mem he
  have off : ∀ ω, ∀ e ∉ S, cl ω e = false := fun ω e he => mix_of_notMem he
  have e : ∀ u v : Pt, {ω | PathIn (openGraph ω) (rect n) u v} =
      {ω | u ∈ rect n ∧ (openGraph (cl ω)).Reachable u v} := by
    intro u v
    ext ω
    constructor
    · rintro ⟨w, -, hw⟩
      refine ⟨hw u w.start_mem_support, ?_⟩
      induction w with
      | nil => exact .refl _
      | @cons u x v a w ih =>
        have o : (openGraph (cl ω)).Adj u x := ⟨a.1, (on ω _ fun y hy => by
          rcases Sym2.mem_iff.mp hy with rfl | rfl
          exacts [hw _ (by simp), hw _ (by simp)]).trans a.2⟩
        exact o.reachable.trans (ih fun y hy => hw y (by simp [hy]))
    · rintro ⟨hu, r⟩
      replace r := (SimpleGraph.reachable_iff_reflTransGen _ _).mp r
      induction r with
      | refl => exact .refl hu
      | @tail x y _ a ih =>
        obtain ⟨a, o⟩ := a
        have m : (⟨s(x, y), a⟩ : grid.edgeSet) ∈ S := by
          by_contra c
          exact Bool.false_ne_true ((off ω _ c).symm.trans o)
        exact PathIn.tail ih ⟨a, (on ω _ m).symm.trans o⟩ (m y (Sym2.mem_mk_right _ _))
  have : {ω | Crosses n ω} = ⋃ (u : Pt) (v : Pt) (_ : u.1 = 0) (_ : v.1 = n + 1),
      {ω | u ∈ rect n ∧ (openGraph (cl ω)).Reachable u v} := by
    simp only [← e]
    ext ω; simp [Crosses]
  rw [this]
  exact .iUnion fun u => .iUnion fun v => .iUnion fun _ => .iUnion fun _ =>
    (MeasurableSet.const _).inter (mc (measurableSet_reachable u v))

/-- Step 3. Both events have the same probability. -/
lemma same_probability : law grid.edgeSet half {ω | CrossesDual n ω} =
    law grid.edgeSet half {ω | Crosses n ω} := by
  simp only [crossesDual_iff]
  have m := measurable_pull (turn n).symm (measurableSet_crosses n)
  exact (law_dualState m).trans (law_pull (turn n).symm half (measurableSet_crosses n))

/-! ### Both ways to count the dual edges of `R*` -/

/-- The configuration in which all edges that do not belong to `R` have been opened. Its closed dual
edges are the dual edges that cross a closed edge of `R`, so the dual edges between two vertices of the
lowest or of the highest row of `R*` are ignored. -/
def onlyR (n : ℕ) (ω : grid.edgeSet → Bool) : grid.edgeSet → Bool :=
  mix {e | ∀ x ∈ e.1, x ∈ rect n} ω fun _ => true

lemma le_onlyR : ω ≤ onlyR n ω := fun e => by
  by_cases h : e ∈ {e : grid.edgeSet | ∀ x ∈ e.1, x ∈ rect n}
  · exact (mix_of_mem (x := ω) h).ge
  · have t : onlyR n ω e = true := mix_of_notMem h
    rw [t]; exact Bool.le_true _

/-- A path in `R` uses only edges of `R`. -/
lemma crosses_of_onlyR (h : Crosses n (onlyR n ω)) : Crosses n ω := by
  obtain ⟨u, v, hu, hv, w, -, hw⟩ := h
  suffices ∃ w : (openGraph ω).Walk u v, ∀ x ∈ w.support, x ∈ rect n by
    obtain ⟨w, hw⟩ := this
    exact ⟨u, v, hu, hv, pathIn_of_walk w hw⟩
  clear hu hv
  induction w with
  | @nil u => exact ⟨.nil, hw⟩
  | @cons u x v a w ih =>
    obtain ⟨w', hw'⟩ := ih fun y hy => hw y (by simp [hy])
    have m : (⟨s(u, x), a.1⟩ : grid.edgeSet) ∈ {e : grid.edgeSet | ∀ x ∈ e.1, x ∈ rect n} := by
      intro y hy
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      exacts [hw _ (by simp), hw _ (by simp)]
    have o : (openGraph ω).Adj u x := ⟨a.1, (mix_of_mem (x := ω) m).symm.trans a.2⟩
    refine ⟨.cons o w', fun y hy => ?_⟩
    rcases List.mem_cons.mp (by simpa using hy) with rfl | hy
    exacts [hw _ (by simp), hw' y hy]

lemma crossesDual_of_onlyR (h : CrossesDual n (onlyR n ω)) : CrossesDual n ω := by
  obtain ⟨a, b, ha, hb, w, -, hw⟩ := h
  have le : dualState (onlyR n ω) ≤ dualState ω := fun f => by
    have := le_onlyR (n := n) (ω := ω) (cross.symm f)
    unfold dualState
    revert this
    generalize ω (cross.symm f) = x; generalize onlyR n ω (cross.symm f) = y
    cases x <;> cases y <;> simp
  exact ⟨a, b, ha, hb, pathIn_of_walk (w.mapLe (openGraph_mono le)) (by simpa using hw)⟩

/-- prob.percolation.crossing.proof. Part (a) holds if all dual edges between vertices of `R*` are
used, and also if only those are used that cross edges of `R`. -/
theorem crossing (n : ℕ) :
    (∀ ω : grid.edgeSet → Bool,
      ((Crosses n ω ∧ ¬ CrossesDual n ω) ∨ (CrossesDual n ω ∧ ¬ Crosses n ω)) ∧
      ((Crosses n ω ∧ ¬ CrossesDual n (onlyR n ω)) ∨
        (CrossesDual n (onlyR n ω) ∧ ¬ Crosses n ω))) ∧
    (law grid.edgeSet half).real {ω | Crosses n ω} = 1 / 2 := by
  have a : ∀ ω : grid.edgeSet → Bool,
      (Crosses n ω ∧ ¬ CrossesDual n ω) ∨ (CrossesDual n ω ∧ ¬ Crosses n ω) := fun ω => by
    by_cases h : Crosses n ω
    · exact .inl ⟨h, not_both h⟩
    · exact .inr ⟨at_least_one h, h⟩
  refine ⟨fun ω => ⟨a ω, ?_⟩, ?_⟩
  · by_cases h : Crosses n ω
    · exact .inl ⟨h, fun d => not_both h (crossesDual_of_onlyR d)⟩
    · exact .inr ⟨at_least_one (mt crosses_of_onlyR h), h⟩
  · have c : {ω : grid.edgeSet → Bool | CrossesDual n ω} = {ω | Crosses n ω}ᶜ := by
      ext ω
      rcases a ω with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    have s := congrArg ENNReal.toReal (same_probability (n := n))
    rw [c, ← measureReal_def, ← measureReal_def,
      probReal_compl_eq_one_sub (measurableSet_crosses n)] at s
    linarith

end Arche.Lessons.Percolation.Crossing
