import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Separation Set

variable {X : Type*} [TopologicalSpace X]

-- No T₁ assumption for either shrinking criterion. Test against the open sets themselves.
example (x : X) :
    (∀ F : Set X, IsClosed F → x ∉ F →
      ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ F ⊆ W ∧ Disjoint V W) ↔
    (∀ O : Set X, IsOpen O → x ∈ O →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ closure V ∧ closure V ⊆ O) :=
  pointCriterion x

example (A : Set X) :
    (∀ F : Set X, IsClosed F → Disjoint A F →
      ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ F ⊆ W ∧ Disjoint V W) ↔
    (∀ O : Set X, IsOpen O → A ⊆ O →
      ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ closure V ∧ closure V ⊆ O) :=
  regionCriterion A

example (ho : BothWays X) [Finite X] : T2Space X := finiteRescue ho

example : (letI : TopologicalSpace Bool := oneWay
           (∀ U : Set Bool, IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ) ∧
             OneWay Bool ∧ ¬ BothWays Bool) := twoReadings

example : (letI : TopologicalSpace ℕ := .cofinite
           BothWays ℕ ∧ ¬ T2Space ℕ) := cofiniteFailure

example [T2Space X] : BothWays X := silence X
example (h : BothWays X) : OneWay X := forget h
example (h : BothWays X) (x : X) : IsClosed ({x} : Set X) := closedPoint h x

example (h : BothWays X) (n : ∀ A : Set X, IsClosed A → Protect A) :
    ∀ x : X, Protect {x} := normalToRegular h n

example (h : BothWays X) (r : ∀ x : X, Protect {x}) : T2Space X :=
  regularToT2 h r

variable {K L : Set X}

example [T2Space X] (x : X) (hc : IsCompact K) (out : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ Disjoint U V :=
  pointCompact hc out

example [T2Space X] (hc : IsCompact K) : IsClosed K := closedCompact hc

example [T2Space X] (hc : IsCompact K) (hl : IsCompact L) (avoid : Disjoint K L) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ Disjoint U V :=
  twoTeams hc hl avoid

example (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X] (A : Set X)
    (h : IsClosed A) : Protect A ∧ Shrink A := zones A h

example [WeaklyLocallyCompactSpace X] [T2Space X] {O : Set X} (ho : IsOpen O)
    {x : X} (hx : x ∈ O) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ closure V ∧
        IsCompact (closure V) ∧ closure V ⊆ O :=
  sensor ho hx

example [WeaklyLocallyCompactSpace X] [T2Space X] (x : X) : Protect {x} :=
  sensorProtection x

-- Retain both concrete operands even when there are no forbidden readings.
example {ι : Type*} (U V : ι → Set X) :
    (⋂ i ∈ (∅ : Finset ι), U i) = univ ∧ (⋃ i ∈ (∅ : Finset ι), V i) = ∅ :=
  noRows U V

-- A closedness conclusion alone cannot deliver the two open sets.
example [T2Space X] (hc : IsCompact K) (x : X) (hx : x ∉ K) : Apart {x} K := by
  fail_if_success exact closedCompact hc
  obtain ⟨U, V, hu, hv, here, sub, d⟩ := pointCompact hc hx
  exact ⟨U, V, hu, hv, singleton_subset_iff.mpr here, sub, d⟩

-- The overlap obstruction is uniform over all nonempty opens.
example : (letI : TopologicalSpace ℕ := .cofinite
           ∀ U V : Set ℕ, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
             ∃ n, n ∈ U ∧ n ∈ V) := fun _ _ => overlap

open Lean in
run_cmd do
  for (decl, steps) in [
      (``Arche.Separation.container, [``closure_minimal]),
      (``Arche.Separation.recover, [``Arche.Separation.container]),
      (``Arche.Separation.pay, [``isClosed_closure]),
      (``Arche.Separation.regionCriterion, [``Arche.Separation.recover, ``Arche.Separation.pay]),
      (``Arche.Separation.pointCriterion, [``Arche.Separation.regionCriterion]),
      (``Arche.Separation.silence, [``t2_separation]),
      (``Arche.Separation.forget, []),
      (``Arche.Separation.readings, []),
      (``Arche.Separation.twoReadings, [``Arche.Separation.readings]),
      (``Arche.Separation.missOne, []),
      (``Arche.Separation.overlap, [``Set.Finite.union, ``Set.Finite.exists_notMem]),
      (``Arche.Separation.cofiniteFailure, [``Arche.Separation.missOne, ``Arche.Separation.overlap]),
      (``Arche.Separation.closedPoint, [``isOpen_iff_forall_mem_open]),
      (``Arche.Separation.keep, [``isOpen_iInter_of_finite, ``Arche.Separation.closedPoint]),
      (``Arche.Separation.finiteRescue, [``Arche.Separation.keep]),
      (``Arche.Separation.normalToRegular, [``Arche.Separation.closedPoint]),
      (``Arche.Separation.regularToT2, [``Arche.Separation.closedPoint]),
      (``Arche.Separation.combine, [``isOpen_biInter_finset, ``isOpen_biUnion, ``mem_iUnion₂, ``mem_iInter₂]),
      (``Arche.Separation.noRows, []),
      (``Arche.Separation.cutDown, [``IsCompact.elim_finite_subcover, ``Arche.Separation.combine]),
      (``Arche.Separation.pointCompact, [``t2_separation, ``Arche.Separation.cutDown]),
      (``Arche.Separation.closedCompact, [``Arche.Separation.pointCompact, ``isOpen_iff_forall_mem_open]),
      (``Arche.Separation.twoTeams, [``Arche.Separation.pointCompact, ``Arche.Separation.cutDown]),
      (``Arche.Separation.zones, [``Arche.Separation.twoTeams, ``Arche.Separation.regionCriterion, ``IsClosed.isCompact]),
      (``Arche.Separation.sensor, [``exists_compact_mem_nhds, ``IsCompact.diff, ``Arche.Separation.pointCompact, ``Arche.Separation.closedCompact, ``closure_minimal, ``IsCompact.of_isClosed_subset]),
      (``Arche.Separation.sensorProtection, [``Arche.Separation.sensor, ``Arche.Separation.pay])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
