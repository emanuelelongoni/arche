import Arche.Lessons.CompactSpaces.Cantor
import Arche.Lessons.CompactSpaces.PeanoCurve
import Arche.Lessons.CoveringDimension.Lebesgue
import Arche.Lessons.CoveringDimension.Zero

/-!
# Continuous images can have a larger dimension

The witness `top.dimension.false-continuous.witness`: Peano's curve, and maps from the space of
sequences of zeros and ones.
-/

namespace Arche.Lessons.CoveringDimension.FalseContinuous
open Set Basic Lebesgue

/-- The interval has dimension `1`. -/
theorem interval : CovLE unitInterval 2 ∧ ¬ CovLE unitInterval 1 := by
  let e : Cube 1 ≃ₜ unitInterval := Homeomorph.funUnique (Fin 1) unitInterval
  exact ⟨(upper 1).homeomorph e, fun h => lower 1 (h.homeomorph e.symm)⟩

/-- The square has dimension `2`. -/
theorem square : CovLE (unitInterval × unitInterval) 3 ∧
    ¬ CovLE (unitInterval × unitInterval) 2 := by
  let e : Cube 2 ≃ₜ unitInterval × unitInterval := Homeomorph.finTwoArrow
  exact ⟨(upper 2).homeomorph e, fun h => lower 2 (h.homeomorph e.symm)⟩

/-- From dimension `1` to dimension `2`. -/
theorem one_to_two : ∃ f : unitInterval → unitInterval × unitInterval,
    Continuous f ∧ Function.Surjective f :=
  CompactSpaces.PeanoCurve.curve

/-- The space of sequences of zeros and ones has dimension `0`. -/
theorem sequences : CovLE (ℕ → Bool) 1 ∧ ¬ CovLE (ℕ → Bool) 0 :=
  ⟨Zero.covLE_of_base Zero.cantor_base, fun h => (covLE_zero_iff.mp h).elim fun _ => false⟩

/-- From dimension `0` to any dimension. -/
theorem zero_to_any (n : ℕ) : ∃ f : (ℕ → Bool) → Cube n, Continuous f ∧ Function.Surjective f :=
  CompactSpaces.Cantor.onto (Cube n)

/-- What remains true: an injective map is a homeomorphism, and the dimensions are equal. -/
theorem injective {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] {f : X → Y}
    (hf : Continuous f) (hs : Function.Surjective f) (hi : Function.Injective f) :
    IsHomeomorph f ∧ ∀ m, CovLE X m ↔ CovLE Y m := by
  have h : IsHomeomorph f := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hf, hf.isClosedMap, hi, hs⟩
  exact ⟨h, fun m => covLE_congr h.homeomorph⟩

/-- top.dimension.false-continuous.witness. The claim is false for Peano's curve, and there is no
bound at all for the dimension of the image: a space of dimension `0` can be mapped onto every
cube. -/
theorem false_continuous :
    (¬ ∀ (X Y : Type) [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
      (f : X → Y), Continuous f → Function.Surjective f → ∀ m, CovLE X m → CovLE Y m) ∧
    (∃ f : unitInterval → unitInterval × unitInterval, Continuous f ∧ Function.Surjective f) ∧
    (CovLE unitInterval 2 ∧ ¬ CovLE unitInterval 1) ∧
    (CovLE (unitInterval × unitInterval) 3 ∧ ¬ CovLE (unitInterval × unitInterval) 2) ∧
    CompactSpace (ℕ → Bool) ∧ (CovLE (ℕ → Bool) 1 ∧ ¬ CovLE (ℕ → Bool) 0) ∧
    (∀ n, (∃ f : (ℕ → Bool) → Cube n, Continuous f ∧ Function.Surjective f) ∧
      CovLE (Cube n) (n + 1) ∧ ¬ CovLE (Cube n) n) ∧
    ∀ (X Y : Type) [MetricSpace X] [CompactSpace X] [MetricSpace Y] (f : X → Y), Continuous f →
      Function.Surjective f → Function.Injective f →
        IsHomeomorph f ∧ ∀ m, CovLE X m ↔ CovLE Y m := by
  refine ⟨fun h => ?_, one_to_two, interval, square, inferInstance, sequences,
    fun n => ⟨zero_to_any n, lebesgue n⟩, fun _ _ _ _ _ _ hf hs hi => injective hf hs hi⟩
  obtain ⟨f, hf, hs⟩ := one_to_two
  exact square.2 (h _ _ f hf hs 2 interval.1)

end Arche.Lessons.CoveringDimension.FalseContinuous
