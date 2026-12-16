import Arche.Lessons.Category.Evaluation
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic.Linarith

/-! M066. Countable always means at most countable. The two sides
use actual sets of marks and actual bases, possibly empty. -/

namespace Arche.CountableBase

open TopologicalSpace Set Metric

section MetricMap

variable {X : Type*} [MetricSpace X]

noncomputable def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem positive (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

/-- All entries are fixed before x and U arrive. -/
noncomputable def entries (D : Set X) : Set (Set X) :=
  range (fun p : D × ℕ => ball (p.1 : X) (radius p.2))

theorem prepare {D : Set X} (small : D.Countable) :
    (entries D).Countable ∧ ∀ V ∈ entries D, IsOpen V := by
  have : Countable D := small
  refine ⟨countable_range _, ?_⟩
  rintro V ⟨p, rfl⟩
  exact isOpen_ball

/-- Both legs of the trip are strict. In particular x lies inside the moved ball. -/
theorem moveCentre {D : Set X} (dense : Dense D) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ D, ∃ n : ℕ, 2 * radius n < ε ∧ x ∈ ball a (radius n) ∧
      ball a (radius n) ⊆ ball x ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have room : 2 * radius n < ε := by unfold radius; linarith
  obtain ⟨a, ha, mark⟩ := dense_iff_inter_open.mp dense (ball x (radius n))
    isOpen_ball ⟨x, mem_ball_self (positive n)⟩
  have leg : dist a x < radius n := mem_ball.mp ha
  have caller : x ∈ ball a (radius n) := mem_ball.mpr (by rw [dist_comm]; exact leg)
  refine ⟨a, mark, n, room, caller, ?_⟩
  intro y hy
  apply mem_ball.mpr
  calc
    dist y x ≤ dist y a + dist a x := dist_triangle y a x
    _ < radius n + radius n := add_lt_add (mem_ball.mp hy) leg
    _ < ε := by rw [← two_mul]; exact room

theorem makeBase {D : Set X} (small : D.Countable) (dense : Dense D) :
    (entries D).Countable ∧ IsTopologicalBasis (entries D) := by
  obtain ⟨size, opens⟩ := prepare small
  refine ⟨size, isTopologicalBasis_of_isOpen_of_nhds opens ?_⟩
  intro x U hx hU
  obtain ⟨ε, hε, fits⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨a, ha, n, _, inside, step⟩ := moveCentre dense x hε
  exact ⟨_, ⟨(⟨a, ha⟩, n), rfl⟩, inside, step.trans fits⟩

end MetricMap

section Mark

variable {X : Type*}

def kept (B : Set (Set X)) := {V ∈ B | V.Nonempty}

/-- The simultaneous choice is confined to this countable family. -/
theorem select {B : Set (Set X)} (small : B.Countable) :
    (kept B).Countable ∧ ∃ p : kept B → X, ∀ V, p V ∈ V.val := by
  have size : (kept B).Countable := small.mono fun _ h => h.1
  exact ⟨size, fun V => V.property.2.choose, fun V => V.property.2.choose_spec⟩

variable [TopologicalSpace X]

theorem markRange {B : Set (Set X)} (basis : IsTopologicalBasis B)
    (size : (kept B).Countable) (p : kept B → X) (picks : ∀ V, p V ∈ V.val) :
    (range p).Countable ∧ Dense (range p) := by
  have : Countable (kept B) := size
  refine ⟨countable_range _, dense_iff_inter_open.mpr ?_⟩
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, hxV, fits⟩ := basis.exists_subset_of_mem_open hx hU
  let i : kept B := ⟨V, hV, x, hxV⟩
  exact ⟨p i, fits (picks i), mem_range_self i⟩

theorem makeMarks {B : Set (Set X)} (small : B.Countable) (basis : IsTopologicalBasis B) :
    ∃ D : Set X, D.Countable ∧ Dense D := by
  obtain ⟨size, p, picks⟩ := select small
  exact ⟨range p, markRange basis size p picks⟩

end Mark

theorem maps (X : Type*) [MetricSpace X] :
    (∃ D : Set X, D.Countable ∧ Dense D) ↔
      ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B := by
  constructor
  · rintro ⟨D, small, dense⟩
    exact ⟨entries D, makeBase small dense⟩
  · rintro ⟨B, small, basis⟩
    exact makeMarks small basis

theorem noCallers (X : Type*) [MetricSpace X] [IsEmpty X] (B : Set (Set X)) :
    Dense (∅ : Set X) ∧ entries (∅ : Set X) = ∅ ∧
      IsTopologicalBasis (∅ : Set (Set X)) ∧ kept B = ∅ ∧
      ∀ p : kept B → X, range p = ∅ := by
  have dense : Dense (∅ : Set X) := dense_iff_inter_open.mpr fun _ _ ⟨x, _⟩ => isEmptyElim x
  have none : entries (∅ : Set X) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨a, n⟩, _⟩
    exact isEmptyElim a.val
  have basis := (makeBase countable_empty dense).2
  rw [none] at basis
  refine ⟨dense, none, basis, eq_empty_of_forall_notMem ?_, ?_⟩
  · rintro _ ⟨_, x, _⟩
    exact isEmptyElim x
  · exact fun _ => eq_empty_of_forall_notMem fun x => isEmptyElim x

def LocalList {X : Type*} [TopologicalSpace X] (x : X) (L : Set (Set X)) : Prop :=
  L.Countable ∧ (∀ V ∈ L, IsOpen V ∧ x ∈ V) ∧
    ∀ U : Set X, IsOpen U → x ∈ U → ∃ V ∈ L, V ⊆ U

theorem fixedCentre {X : Type*} [MetricSpace X] (x : X) :
    LocalList x (range (fun n => ball x (radius n))) := by
  refine ⟨countable_range _, ?_, ?_⟩
  · rintro V ⟨n, rfl⟩
    exact ⟨isOpen_ball, mem_ball_self (positive n)⟩
  · intro U hU hx
    obtain ⟨ε, hε, fits⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨_, ⟨n, rfl⟩, (ball_subset_ball hn.le).trans fits⟩

theorem prune {X : Type*} [TopologicalSpace X] (x : X) {B : Set (Set X)}
    (small : B.Countable) (basis : IsTopologicalBasis B) :
    LocalList x {V ∈ B | x ∈ V} := by
  refine ⟨small.mono fun _ h => h.1, fun _ h => ⟨basis.isOpen h.1, h.2⟩, ?_⟩
  intro U hU hx
  obtain ⟨V, hV, hxV, fits⟩ := basis.exists_subset_of_mem_open hx hU
  exact ⟨V, ⟨hV, hxV⟩, fits⟩

theorem singletonTest (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    (unc : ¬ Countable X) :
    (∀ x : X, LocalList x {{x}}) ∧ (∀ D : Set X, Dense D → D = univ) ∧
    ¬ (∃ D : Set X, D.Countable ∧ Dense D) ∧
    ¬ (∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B) := by
  have one (x : X) : LocalList x {{x}} := by
    refine ⟨countable_singleton _, ?_, fun _ _ hx => ⟨{x}, rfl, singleton_subset_iff.mpr hx⟩⟩
    rintro V (rfl : V = {x})
    exact ⟨isOpen_discrete _, rfl⟩
  have allMarks (D : Set X) (hd : Dense D) : D = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, (rfl : y = x), hy⟩ :=
      dense_iff_inter_open.mp hd {x} (isOpen_discrete _) (singleton_nonempty x)
    exact hy
  have impossible : ¬ ∃ D : Set X, D.Countable ∧ Dense D := by
    rintro ⟨D, small, dense⟩
    rw [allMarks D dense] at small
    exact unc (countable_univ_iff.mp small)
  refine ⟨one, allMarks, impossible, ?_⟩
  rintro ⟨B, small, basis⟩
  exact impossible (makeMarks small basis)

open scoped Classical in
theorem unitDistance (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace X› ∧
      (∀ x y, @dist X m.toPseudoMetricSpace.toDist x y = if x = y then 0 else 1) ∧
      ∀ x, @ball X m.toPseudoMetricSpace x 1 = {x} := by
  let d (x y : X) : ℝ := if x = y then 0 else 1
  have nonneg (x y : X) : 0 ≤ d x y := by unfold d; split <;> simp
  have triangle (x y z : X) : d x z ≤ d x y + d y z := by
    by_cases h : x = z
    · simpa [d, h] using add_nonneg (nonneg x y) (nonneg y z)
    by_cases hxy : x = y
    · subst y; simp [d]
    rw [show d x z = 1 from ite_eq_right h, show d x y = 1 from ite_eq_right hxy]
    exact le_add_of_nonneg_right (nonneg y z)
  have near (x y : X) : d x y < 1 ↔ x = y := by
    by_cases h : x = y <;> simp [d, h]
  have compatible (U : Set X) :
      IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, d x y < ε → y ∈ U := by
    refine ⟨fun _ x hx => ⟨1, zero_lt_one, fun y hy => ?_⟩, fun _ => isOpen_discrete _⟩
    exact (near x y |>.mp hy) ▸ hx
  let m := MetricSpace.ofDistTopology d (by simp [d]) (by simp [d, eq_comm])
    triangle compatible (by simp [d])
  refine ⟨m, rfl, fun _ _ => rfl, fun x => ?_⟩
  exact Set.ext fun y => near y x

abbrev Signal := ℕ → Bool

/-- Use ordinary evaluation of signals as the proposed reader in M020. -/
theorem tooMany : ¬ Countable Signal := by
  intro small
  apply Arche.Evaluation.noListing (D := Signal) (fun p => p.1 p.2)
  exact fun s => ⟨s, fun _ => rfl⟩

def exactFailure : Prop :=
  letI : TopologicalSpace Signal := ⊥
  (∀ x : Signal, LocalList x {{x}}) ∧
    ¬ (∃ D : Set Signal, D.Countable ∧ Dense D) ∧
    ¬ (∃ B : Set (Set Signal), B.Countable ∧ IsTopologicalBasis B)

theorem exactRequests : exactFailure := by
  let : TopologicalSpace Signal := ⊥
  have : DiscreteTopology Signal := ⟨rfl⟩
  obtain ⟨one, _, noMarks, noList⟩ := singletonTest Signal tooMany
  exact ⟨one, noMarks, noList⟩

abbrev Word := Σ n : ℕ, Fin n → Bool

def play (w : Word) (i : ℕ) : Bool :=
  if h : i < w.1 then w.2 ⟨i, h⟩ else false

theorem request (s : Signal) (n : ℕ) :
    (∀ i < n, play ⟨n, fun j => s j.val⟩ i = s i) ∧
    (∀ i ≥ n, play ⟨n, fun j => s j.val⟩ i = false) := by
  constructor
  · intro i hi; simp [play, hi]
  · intro i hi; simp [play, not_lt.mpr hi]

/-- From here on use the ordinary product of discrete copies of Bool. -/
theorem padWords : (range play).Countable ∧ Dense (range play) := by
  have : Countable Word := inferInstance
  refine ⟨countable_range _, dense_iff_inter_open.mpr ?_⟩
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, ⟨s, n, rfl⟩, _, fits⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ => Bool).exists_subset_of_mem_open hx hU
  let w : Word := ⟨n, fun j => s j.val⟩
  have matchPrefix : play w ∈ PiNat.cylinder s n :=
    PiNat.mem_cylinder_iff.mpr (request s n).1
  exact ⟨play w, fits matchPrefix, mem_range_self w⟩

theorem prefixBase :
    ∃ B : Set (Set Signal), B.Countable ∧ IsTopologicalBasis B := by
  let : MetricSpace Signal := PiNat.metricSpace
  exact ⟨entries (range play), makeBase padWords.1 padWords.2⟩

theorem missing : (fun _ => true) ∉ range play := by
  rintro ⟨w, hw⟩
  have on := congrFun hw w.1
  simp [play] at on

theorem supply :
    (range play).Countable ∧ Dense (range play) ∧ (fun _ => true) ∉ range play :=
  ⟨padWords.1, padWords.2, missing⟩

theorem signalAnswer :
    exactFailure ∧ (range play).Countable ∧ Dense (range play) ∧
    (∃ B : Set (Set Signal), B.Countable ∧ IsTopologicalBasis B) ∧
    (fun _ => true) ∉ range play :=
  ⟨exactRequests, supply.1, supply.2.1, prefixBase, supply.2.2⟩

end Arche.CountableBase
