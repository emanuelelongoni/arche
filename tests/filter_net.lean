import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.FilterNet Set

variable {X I : Type*} [Preorder I] {F : Set (Set X)}

-- Quantify over all proper filters, with no topology, countability or inhabitant of X.
example (h : Proper F) :
    (Nonempty (Mark F) ∧ ∀ i j : Mark F, ∃ k, i ≤ k ∧ j ≤ k) ∧
    {U | ∃ i : Mark F, ∀ j ≥ i, j.point ∈ U} = F :=
  ⟨index h, recover h⟩

example (i j : Mark F) : i ≤ j ↔ j.patch ⊆ i.patch := Iff.rfl

example (h : Proper F) (U : Set X) (hu : U ∈ F) :
    ∃ i : Mark F, ∀ j ≥ i, j.point ∈ U := fromMember h hu

example (h : Proper F) (U : Set X) (hu : ∃ i : Mark F, ∀ j ≥ i, j.point ∈ U) :
    U ∈ F := fromTail h.1 hu

example [TopologicalSpace X] (h : Proper F) (x : X) :
    (∀ U, IsOpen U → x ∈ U → ∃ i : Mark F, ∀ j ≥ i, j.point ∈ U) ↔
    (∀ U, IsOpen U → x ∈ U → U ∈ F) :=
  convergence h x

example (η : ℕ → X) (φ : ℕ → ℕ) (h : StrictMono φ) :
    Stages ℕ ∧ Monotone φ ∧ (∀ i, ∃ j, i ≤ φ j) ∧ Subnet η (η ∘ φ) :=
  subsequence η h

example (n : ℕ) :
    (∃ q : ℚ, (q : ℝ) = peak n) ∧ 0 < peak n ∧ peak n < 1 := peakFacts n

example (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tooth n t ∈ Icc (0 : ℝ) 1 ∧ (tooth n t = 1 ↔ t = peak n) :=
  toothTest n ht

example : (∀ n, tooth n 0 = 0 ∧ tooth n 1 = 0) ∧
    Function.Injective frame ∧ Subnet frame (fun j => frame (j / 2)) ∧
      ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (fun j => frame (j / 2)) = frame ∘ φ :=
  replay

example : Proper F ↔ (F.Nonempty ∧ (∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B) ∧
    (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F)) ∧ ∃ A, A ∉ F := bookProper F

example (η : I → X) (h : Stages I) : Proper (record η) := recordProper h η

example [IsEmpty I] (η : I → X) : (∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) ∧
    univ ∉ record η := emptyIndex η

example (η : I → X) : record η ≠ univ := impossible η

example : Proper ({univ} : Set (Set Bool)) ∧
    (∃ i j : Mark ({univ} : Set (Set Bool)), i ≤ j ∧ j ≤ i ∧ i ≠ j) ∧
    record (readPoint ({univ} : Set (Set Bool))) = {univ} ∧
    {false} ∈ record (fun _ : Unit => false) ∧
    {false} ∉ ({univ} : Set (Set Bool)) ∧
    Laws (univ : Set (Set Bool)) ∧ ¬ Stages (Mark (univ : Set (Set Bool))) :=
  switchTest

example : Stages (Mark ({univ} : Set (Set (ℕ → Bool)))) ∧
    record (readPoint ({univ} : Set (Set (ℕ → Bool)))) = {univ} ∧
    ∀ η : ℕ → ℕ → Bool, record η ≠ {univ} := archive

example (_h : Laws F) : True := by
  fail_if_success have _ := index _h
  trivial

example (a : X) : Proper ({univ} : Set (Set X)) := wholeProper a

example {A : Set X} (h : A ∈ F) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    ∃ i j : Mark F, i ≤ j ∧ j ≤ i ∧ i ≠ j := ties h hx hy hne

-- Both playback positions must return exactly the requested index.
example (k : ℕ) : (2 * k) / 2 = k ∧ (2 * k + 1) / 2 = k := copies k

example (η : ℕ → X) : Subnet η (fun j => η (j / 2)) := doubleTime η

example : peak 0 = 1 / 2 ∧ peak 1 = 1 / 3 := firstFrames

example (h : Proper F) : Stages (Mark F) ∧ record (readPoint F) = F ∧
    ∀ (_ : TopologicalSpace X) (x : X), reaches (record (readPoint F)) x ↔ reaches F x :=
  construction h

open Lean in
run_cmd do
  for (decl, steps) in [
      (``bookLaws, [``Laws.meet, ``Laws.enlarge]),
      (``bookProper, [``bookLaws, ``Laws.enlarge]),
      (``neverEmpty, [``le_rfl]),
      (``recordProper, [``neverEmpty]),
      (``emptyIndex, [``isEmptyElim]),
      (``Arche.FilterNet.impossible, [``neverEmpty]),
      (``pointExists, [``Set.not_nonempty_iff_eq_empty]),
      (``start, [``Laws.enlarge, ``pointExists]),
      (``common, [``Laws.meet, ``pointExists, ``inter_subset_left, ``inter_subset_right]),
      (``index, [``start, ``common]),
      (``fromMember, [``pointExists, ``Mark.inside]),
      (``fromTail, [``Laws.enlarge, ``Mark.mk]),
      (``recover, [``fromMember, ``fromTail]),
      (``convergence, [``fromTail, ``fromMember]),
      (``construction, [``index, ``recover, ``convergence]),
      (``days, [``le_max_left, ``le_max_right]),
      (``pace, [``Nat.recAux]),
      (``subsequence, [``days, ``pace, ``StrictMono.monotone]),
      (``peakFacts, [``div_lt_iff₀]),
      (``toothTest, [``peakFacts, ``div_eq_one_iff_eq]),
      (``ends, [``peakFacts]),
      (``dated, [``toothTest, ``congrFun]),
      (``copies, []),
      (``doubleTime, [``days, ``Nat.div_le_div_right, ``copies]),
      (``noReplay, [``congrFun, ``copies]),
      (``replay, [``ends, ``dated, ``doubleTime, ``noReplay]),
      (``ties, [``congrArg]),
      (``disjointMarks, [``Bool.false_ne_true]),
      (``switchTest, [``wholeProper, ``ties, ``fullRecord, ``allSubsets, ``disjointMarks]),
      (``fullStages, [``alwaysLater, ``markAll]),
      (``fullRecord, [``alwaysLater, ``markAll]),
      (``extra, [``mem_range_self, ``countable_range, ``Arche.CountableBase.tooMany]),
      (``archive, [``extra, ``fullStages, ``fullRecord])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected theorem {decl}"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
