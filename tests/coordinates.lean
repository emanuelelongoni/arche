import Arche

open Arche.Coordinates

example (x y : ℚ) :
    (∃! p, old p = (x, y)) ∧ (∃! p, midSide p = (x, y)) ∧
    old (x, y) = (x, y) ∧ midSide ((x+y)/2, (x-y)/2) = (x, y) :=
  recover x y

example :
    (3 : ℚ) • D = (3, -3) ∧ old (8, 2) = (8, 2) ∧ midSide (5, 3) = (8, 2) ∧
    (∀ p, old p = 0 ↔ p = 0) ∧ (∀ p, midSide p = 0 ↔ p = 0) :=
  recording

example : L ≠ M ∧ L ≠ D ∧ M ≠ D ∧ L ≠ 0 ∧ M ≠ 0 ∧ D ≠ 0 ∧
    (∀ v, ∃ p, spare p = v) ∧ M + D = (2, 0) ∧ M + D = (2 : ℚ) • L ∧
    spare (2, -1, -1) = 0 ∧ spare (0, 0, 0) = 0 ∧
    (¬ ∀ p, spare p = 0 → p = 0) ∧ ¬ Function.Injective spare :=
  spareWitness

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

example (b : I → V) :
    (Submodule.span K (Set.range b) = ⊤ ∧ LinearIndependent K b) ↔
      ∀ v, ∃! c : I →₀ K, Finsupp.linearCombination K b c = v :=
  settings K b

example (J A : Set V) (hj : LinearIndepOn K id J) (hja : J ⊆ A)
    (ha : Submodule.span K A = ⊤) :
    ∃ B, J ⊆ B ∧ B ⊆ A ∧ LinearIndepOn K id B ∧ Submodule.span K B = ⊤ :=
  between J A hj hja ha

example : midSide (5,3) = (8,2) ∧ ¬ Function.Injective spare := by
  obtain ⟨_, ⟨_, _, eq, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, fail⟩⟩ := mix
  exact ⟨eq, fail⟩

example : LinearIndependent ℚ pulse ∧
    (∀ v : ℕ → ℚ, v ∈ Submodule.span ℚ (Set.range pulse) ↔ (Function.support v).Finite) ∧
    (fun _ : ℕ => (1 : ℚ)) ∉ Submodule.span ℚ (Set.range pulse) :=
  track

example : old (5, 3) = (5, 3) ∧ midSide (5, 3) = (8, 2) ∧
    old (5, 3) ≠ midSide (5, 3) := labelsMatter

#print axioms Arche.Coordinates.mix
#print axioms Arche.Coordinates.settings
#print axioms Arche.Coordinates.between
#print axioms Arche.Coordinates.track
#print axioms Arche.Coordinates.labelsMatter

-- Test the selected proof route as well as the exposed statements above.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``separate, [``channels]),
      (``recover, [``readOld, ``separate, ``channels]),
      (``recording, [``readOld, ``channels, ``separate]),
      (``spareWitness, [``recover, ``smul_add]),
      (``mix, [``recover, ``recording, ``spareWitness]),
      (``labelsMatter, [``readOld, ``recording]),
      (``Arche.Coordinates.subtract, [``Finsupp.sum_of_support_subset, ``Finsupp.support_sub,
        ``Finset.sum_sub_distrib]),
      (``settings, [``Arche.Coordinates.subtract, ``linearIndependent_iff, ``ExistsUnique.unique]),
      (``pairSum, [``Fintype.sum_bool]),
      (``pairTest, [``settings, ``pairSum, ``Finsupp.equivFunOnFinite]),
      (``bothBases, [``pairTest, ``recover]),
      (``emptyDesk, [``settings, ``map_zero]),
      (``gather, [``linearIndepOn_of_finite,
        ``DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion]),
      (``between, [``gather, ``zorn_subset_nonempty, ``LinearIndepOn.id_insert, ``Submodule.span_le]),
      (``solo, [``Finset.sum_eq_single, ``Finsupp.notMem_support_iff]),
      (``independent, [``solo, ``linearIndependent_iff]),
      (``tracks, [``solo, ``Finsupp.ofSupportFinite]),
      (``missed, [``solo, ``Infinite.exists_notMem_finset]),
      (``track, [``independent, ``tracks, ``missed])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

example :
    (Submodule.span ℚ (Set.range (sliderPair L R)) = ⊤ ∧ LinearIndependent ℚ (sliderPair L R)) ∧
    (Submodule.span ℚ (Set.range (sliderPair M D)) = ⊤ ∧ LinearIndependent ℚ (sliderPair M D)) :=
  bothBases

example (v : Empty → V) [Subsingleton V] :
    Submodule.span K (Set.range v) = ⊤ ∧ LinearIndependent K v :=
  emptyDesk K v
