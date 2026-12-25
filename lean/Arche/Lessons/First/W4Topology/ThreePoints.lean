import Arche.Lessons.First.W4Topology.Preorders
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Basic

/-! The twenty-nine topologies on three points. -/

namespace Arche.Lessons.First.W4Topology.ThreePoints

open Topology Preorders

/-- Relations on three points, as tables. -/
abbrev Tab := Fin 3 → Fin 3 → Bool

/-- The table is reflexive and transitive. -/
abbrev Pre (r : Tab) : Prop :=
  (∀ x, r x x = true) ∧ ∀ x y z, r x y = true → r y z = true → r x z = true

/-- The class of `x` for the relation "`x ≤ y` and `y ≤ x`". -/
def cls (r : Tab) (x : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter fun y => r x y = true ∧ r y x = true

/-- The number of classes. -/
def classes (r : Tab) : ℕ := (Finset.univ.image (cls r)).card

/-- The number of relations `x < y`, that is `x ≤ y` with `x ≠ y`. -/
def strict (r : Tab) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2 ∧ r p.1 p.2 = true).card

/-- Some element is below the two others. -/
abbrev Bottom (r : Tab) : Prop := ∃ a, ∀ y, r a y = true

/-- Some element is above the two others. -/
abbrev Top (r : Tab) : Prop := ∃ a, ∀ y, r y a = true

/-- Antisymmetric tables. -/
abbrev Anti (r : Tab) : Prop := ∀ x y, r x y = true → r y x = true → x = y

/-- The partial orders, by the number of relations `x < y`. -/
theorem three_classes :
    Fintype.card {r : Tab // Pre r ∧ classes r = 3 ∧ strict r = 0} = 1 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3 ∧ strict r = 1} = 6 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3 ∧ strict r = 2 ∧ Bottom r} = 3 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3 ∧ strict r = 2 ∧ Top r} = 3 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3 ∧ strict r = 2} = 6 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3 ∧ strict r = 3 ∧
      ∀ x y, r x y = true ∨ r y x = true} = 6 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3} = 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Two classes: for each element `a` that stands alone the two classes are incomparable, or `a`
is below the others, or `a` is above them. -/
theorem two_classes :
    (∀ a : Fin 3,
      Fintype.card {r : Tab // Pre r ∧ classes r = 2 ∧ cls r a = {a}} = 3 ∧
      Fintype.card {r : Tab // Pre r ∧ classes r = 2 ∧ cls r a = {a} ∧
        ∀ y, y ≠ a → r a y = false ∧ r y a = false} = 1 ∧
      Fintype.card {r : Tab // Pre r ∧ classes r = 2 ∧ cls r a = {a} ∧
        ∀ y, r a y = true} = 1 ∧
      Fintype.card {r : Tab // Pre r ∧ classes r = 2 ∧ cls r a = {a} ∧
        ∀ y, r y a = true} = 1) ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 2} = 9 := by
  decide +kernel

/-- One class: only the relation that holds always. -/
theorem one_class : (∀ r : Tab, Pre r ∧ classes r = 1 ↔ r = fun _ _ => true) ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 1} = 1 := by
  decide +kernel

theorem classes_cases : ∀ r : Tab, Pre r → classes r = 3 ∨ classes r = 2 ∨ classes r = 1 := by
  decide +kernel

/-- Three classes means antisymmetric. -/
theorem classes_eq_three_iff : ∀ r : Tab, Pre r → (classes r = 3 ↔ Anti r) := by
  decide +kernel

/-- Counting by the value of a function that is 3, 2 or 1. -/
theorem card_by_value {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] (f : A → ℕ)
    (h : ∀ a, P a → f a = 3 ∨ f a = 2 ∨ f a = 1) :
    Fintype.card {a // P a} = Fintype.card {a // P a ∧ f a = 3} +
      Fintype.card {a // P a ∧ f a = 2} + Fintype.card {a // P a ∧ f a = 1} := by
  classical
  simp only [Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    have := h a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- The number of preorders is the sum over the number of classes. -/
theorem card_pre : Fintype.card {r : Tab // Pre r} = 19 + 9 + 1 := by
  rw [card_by_value Pre classes classes_cases, three_classes.2.2.2.2.2.2, two_classes.2,
    one_class.2]

/-- Topologies on three points are the same as tables of preorders, by `preorderEquiv`. -/
noncomputable def tabEquiv : {r : Tab // Pre r} ≃ TopologicalSpace (Fin 3) where
  toFun r := upTop fun x y => r.1 x y = true
  invFun t := by
    classical
    exact ⟨fun x y => decide (Spec t x y), by simpa [Pre, IsPre] using spec_isPre t⟩
  left_inv r := by
    apply Subtype.ext
    funext x y
    have h : Spec (upTop fun x y => r.1 x y = true) = _ := spec_upTop r.2
    simp [h]
  right_inv t := by
    simpa using upTop_spec (interClosed_of_finite t)

theorem spec_tabEquiv (r : {r : Tab // Pre r}) (x y : Fin 3) :
    Spec (tabEquiv r) x y ↔ r.1 x y = true :=
  iff_of_eq (congrFun (congrFun (spec_upTop (r := fun x y => r.1 x y = true) r.2) x) y)

/-- The space of a preorder is `T₀` exactly if there are three classes. -/
theorem t0_iff_classes (r : {r : Tab // Pre r}) :
    @T0Space (Fin 3) (tabEquiv r) ↔ classes r.1 = 3 := by
  rw [t0_iff, classes_eq_three_iff r.1 r.2]
  simp only [spec_tabEquiv]

/-- In a finite metric space the ball around `x` whose radius is the smallest distance to
another point contains no other point. -/
theorem ball_eq_singleton {X : Type*} [MetricSpace X] [Finite X] (x : X) :
    ∃ e > 0, Metric.ball x e = {x} := by
  classical
  by_cases h : ∃ y, y ≠ x
  · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image {y | y ≠ x} (fun y => dist y x)
      (Set.toFinite _) h
    refine ⟨dist z x, dist_pos.2 hz, ?_⟩
    ext y
    constructor
    · intro hy
      by_contra hne
      exact absurd (Metric.mem_ball.1 hy) (not_lt.2 (hmin y hne))
    · rintro rfl
      exact Metric.mem_ball_self (dist_pos.2 hz)
  · refine ⟨1, one_pos, ?_⟩
    ext y
    have : y = x := by
      by_contra hne
      exact h ⟨y, hne⟩
    simp [this]

/-- A metric on a finite set gives the discrete topology. -/
theorem metric_discrete {X : Type*} [Finite X] (m : MetricSpace X) :
    m.toUniformSpace.toTopologicalSpace = ⊥ := by
  apply eq_bot_of_singletons_open
  intro x
  obtain ⟨e, _, h⟩ := ball_eq_singleton x
  rw [← h]
  exact Metric.isOpen_ball

/-- A topology on three points comes from a metric if and only if it is discrete. -/
theorem from_metric_iff (t : TopologicalSpace (Fin 3)) :
    (∃ m : MetricSpace (Fin 3), m.toUniformSpace.toTopologicalSpace = t) ↔ t = ⊥ := by
  constructor
  · rintro ⟨m, rfl⟩
    exact metric_discrete m
  · rintro rfl
    let m : MetricSpace (Fin 3) := MetricSpace.induced (fun i => ((i : ℕ) : ℝ))
      (fun i j h => Fin.ext (Nat.cast_injective h)) inferInstance
    exact ⟨m, metric_discrete m⟩

/-- Certifies `top.nearness.eg-three-points`: topologies correspond to preorders; these number
19, 9 and 1 with three, two and one classes; so there are 29 topologies. The 19 are the `T₀`
ones, one class gives the indiscrete topology, and only the discrete one comes from a metric. -/
theorem three_points :
    (∀ r x y, Spec (tabEquiv r) x y ↔ r.1 x y = true) ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 3} = 19 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 2} = 9 ∧
    Fintype.card {r : Tab // Pre r ∧ classes r = 1} = 1 ∧
    (∀ r, classes r.1 = 1 → tabEquiv r = ⊤) ∧
    Nat.card (TopologicalSpace (Fin 3)) = 29 ∧
    (∀ r, @T0Space (Fin 3) (tabEquiv r) ↔ classes r.1 = 3) ∧
    Nat.card {t : TopologicalSpace (Fin 3) // @T0Space (Fin 3) t} = 19 ∧
    (∀ t : TopologicalSpace (Fin 3),
      (∃ m : MetricSpace (Fin 3), m.toUniformSpace.toTopologicalSpace = t) ↔ t = ⊥) := by
  refine ⟨spec_tabEquiv, three_classes.2.2.2.2.2.2, two_classes.2, one_class.2, ?_, ?_,
    t0_iff_classes, ?_, from_metric_iff⟩
  · intro r hr
    have h : r.1 = fun _ _ => true := (one_class.1 r.1).1 ⟨r.2, hr⟩
    refine top_le_iff.1 fun U hU => ?_
    rw [TopologicalSpace.isOpen_top_iff]
    rcases U.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact Or.inl h0
    · refine Or.inr (Set.eq_univ_of_forall fun y => ?_)
      exact (spec_tabEquiv r x y).2 (by rw [h]) U hU hx
  · rw [← Nat.card_congr tabEquiv, Nat.card_eq_fintype_card, card_pre]
  · have e : {r : {r : Tab // Pre r} // classes r.1 = 3} ≃
        {t : TopologicalSpace (Fin 3) // @T0Space (Fin 3) t} :=
      tabEquiv.subtypeEquiv fun r => (t0_iff_classes r).symm
    rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Pre
      fun r => classes r = 3), Nat.card_eq_fintype_card]
    exact three_classes.2.2.2.2.2.2

end Arche.Lessons.First.W4Topology.ThreePoints
