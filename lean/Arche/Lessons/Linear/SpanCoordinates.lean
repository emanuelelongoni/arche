import Arche.Lessons.Linear.Coordinates

namespace Arche.Lessons.Linear.SpanCoordinates
open Finsupp Submodule Set

/-- lin.coords.test.proof, On the span. Apply the settings test inside the span. -/
theorem span_settings (K : Type*) [Field K] {V I : Type*} [AddCommGroup V] [Module K V]
    (b : I → V) :
    LinearIndependent K b ↔
      ∀ v ∈ span K (range b), ∃! c : I →₀ K, linearCombination K b c = v := by
  let S := span K (range b)
  have mem (i : I) : b i ∈ S := subset_span (mem_range_self i)
  let a : I → S := fun i => ⟨b i, mem i⟩
  have spans : span K (range a) = ⊤ :=
    (span_range_subtype_eq_top_iff S mem).mpr rfl
  have value (c : I →₀ K) : S.subtype (linearCombination K a c) = linearCombination K b c :=
    apply_linearCombination K S.subtype a c
  have test (c : I →₀ K) (x : S) :
      linearCombination K a c = x ↔ linearCombination K b c = x.val := by
    rw [← value]
    exact S.subtype_injective.eq_iff.symm
  have zeroTest (c : I →₀ K) :
      linearCombination K a c = 0 ↔ linearCombination K b c = 0 := test c 0
  have indep : LinearIndependent K b ↔ LinearIndependent K a := by
    simp only [linearIndependent_iff, zeroTest]
  rw [indep, ← (and_iff_right spans : (_ ∧ LinearIndependent K a) ↔ LinearIndependent K a), Arche.Coordinates.settings]
  simp only [test]
  exact ⟨fun h v hv => h ⟨v, hv⟩, fun h x => h x.val x.property⟩

end Arche.Lessons.Linear.SpanCoordinates
