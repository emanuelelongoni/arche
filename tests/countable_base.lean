import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.CountableBase TopologicalSpace Set Metric

example (X : Type*) [MetricSpace X] :
    (∃ D : Set X, D.Countable ∧ Dense D) ↔
      ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B :=
  maps X

-- Inspect both demands on the moved ball independently.
example {X : Type*} [MetricSpace X] {D : Set X} (hd : Dense D)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ D, ∃ n : ℕ, 2 * (1 / (n + 1 : ℝ)) < ε ∧
      x ∈ ball a (1 / (n + 1 : ℝ)) ∧ ball a (1 / (n + 1 : ℝ)) ⊆ ball x ε :=
  moveCentre hd x hε

-- Every pair is drawn before the neighbourhood is given.
example {X : Type*} [MetricSpace X] {D : Set X} (small : D.Countable) (dense : Dense D) :
    (range (fun p : D × ℕ => ball (p.1 : X) (1 / (p.2 + 1 : ℝ)))).Countable ∧
    IsTopologicalBasis (range (fun p : D × ℕ => ball (p.1 : X) (1 / (p.2 + 1 : ℝ)))) :=
  makeBase small dense

-- No metric, nonempty space or exclusion of the empty basic open is required.
example {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (small : B.Countable) (basis : IsTopologicalBasis B) :
    ∃ D : Set X, D.Countable ∧ Dense D :=
  makeMarks small basis

-- The selector has exactly the surviving entries as its domain.
example {X : Type*} {B : Set (Set X)} (small : B.Countable) :
    {V ∈ B | V.Nonempty}.Countable ∧
    ∃ p : {V ∈ B | V.Nonempty} → X, ∀ V, p V ∈ V.val :=
  Arche.CountableBase.select small

example {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (basis : IsTopologicalBasis B) (size : (kept B).Countable)
    (p : kept B → X) (picks : ∀ V, p V ∈ V.val) :
    (range p).Countable ∧ Dense (range p) :=
  markRange basis size p picks

-- The marked-ball construction is unavailable with only a bare topology.
example {X : Type*} [TopologicalSpace X] {D : Set X} (_small : D.Countable)
    (_dense : Dense D) : True := by
  fail_if_success have _ := makeBase _small _dense
  trivial

example (X : Type*) [MetricSpace X] [IsEmpty X] (B : Set (Set X)) :
    Dense (∅ : Set X) ∧ entries (∅ : Set X) = ∅ ∧
      IsTopologicalBasis (∅ : Set (Set X)) ∧ kept B = ∅ ∧
      ∀ p : kept B → X, range p = ∅ :=
  noCallers X B

example {X : Type*} [MetricSpace X] (x : X) :
    LocalList x (range (fun n : ℕ => ball x (1 / (n + 1 : ℝ)))) :=
  fixedCentre x

example {X : Type*} [TopologicalSpace X] (x : X) {B : Set (Set X)}
    (small : B.Countable) (basis : IsTopologicalBasis B) :
    LocalList x {V ∈ B | x ∈ V} := prune x small basis

example (X : Type*) [TopologicalSpace X] [DiscreteTopology X] (unc : ¬ Countable X) :
    (∀ x : X, LocalList x {{x}}) ∧ (∀ D : Set X, Dense D → D = univ) ∧
    ¬ (∃ D : Set X, D.Countable ∧ Dense D) ∧
    ¬ (∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B) :=
  singletonTest X unc

open scoped Classical in
example (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace X› ∧
      (∀ x y, @dist X m.toPseudoMetricSpace.toDist x y = if x = y then 0 else 1) ∧
      ∀ x, @ball X m.toPseudoMetricSpace x 1 = {x} :=
  unitDistance X

example : ¬ Countable (ℕ → Bool) := tooMany

example :
    (letI : TopologicalSpace (ℕ → Bool) := ⊥
     (∀ x : ℕ → Bool, LocalList x {{x}}) ∧
       ¬ (∃ D : Set (ℕ → Bool), D.Countable ∧ Dense D) ∧
       ¬ (∃ B : Set (Set (ℕ → Bool)), B.Countable ∧ IsTopologicalBasis B)) ∧
    (range play).Countable ∧ Dense (range play) ∧
    (∃ B : Set (Set (ℕ → Bool)), B.Countable ∧ IsTopologicalBasis B) ∧
    (fun _ => true) ∉ range play :=
  signalAnswer

example (s : ℕ → Bool) (n : ℕ) :
    (∀ i < n, play ⟨n, fun j => s j.val⟩ i = s i) ∧
    (∀ i ≥ n, play ⟨n, fun j => s j.val⟩ i = false) :=
  request s n

open Lean in
run_cmd do
  for (decl, steps) in [
      (``prepare, [``countable_range, ``isOpen_ball]),
      (``moveCentre, [``exists_nat_one_div_lt, ``dense_iff_inter_open, ``dist_comm, ``dist_triangle]),
      (``makeBase, [``prepare, ``Metric.isOpen_iff, ``moveCentre, ``isTopologicalBasis_of_isOpen_of_nhds]),
      (``Arche.CountableBase.select, [``Set.Countable.mono, ``Exists.choose]),
      (``markRange, [``countable_range, ``IsTopologicalBasis.exists_subset_of_mem_open, ``dense_iff_inter_open]),
      (``makeMarks, [``Arche.CountableBase.select, ``markRange]),
      (``maps, [``makeBase, ``makeMarks]),
      (``noCallers, [``makeBase, ``isEmptyElim]),
      (``fixedCentre, [``exists_nat_one_div_lt, ``ball_subset_ball]),
      (``prune, [``Set.Countable.mono, ``IsTopologicalBasis.exists_subset_of_mem_open]),
      (``singletonTest, [``isOpen_discrete, ``dense_iff_inter_open, ``makeMarks]),
      (``unitDistance, [``MetricSpace.ofDistTopology]),
      (``tooMany, [``Arche.Evaluation.noListing]),
      (``exactRequests, [``singletonTest, ``tooMany]),
      (``request, [``play]),
      (``padWords, [``PiNat.isTopologicalBasis_cylinders, ``request, ``dense_iff_inter_open]),
      (``prefixBase, [``PiNat.metricSpace, ``makeBase, ``padWords]),
      (``missing, [``congrFun]),
      (``supply, [``padWords, ``missing]),
      (``signalAnswer, [``exactRequests, ``supply, ``prefixBase])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
