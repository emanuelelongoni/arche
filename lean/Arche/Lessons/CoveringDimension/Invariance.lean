import Arche.Lessons.CompactSpaces.PeanoCurve
import Arche.Lessons.CoveringDimension.Subspace
import Arche.Lessons.CoveringDimension.Sum

/-!
# The number of coordinates is a topological invariant

The proof of `top.dimension.invariance.proof`: a compact cube keeps its dimension under a
continuous injective map.
-/

namespace Arche.Lessons.CoveringDimension.Invariance
open Set Basic

variable {n m : ℕ}

/-- A nonempty open set contains a closed cube with inner points. -/
lemma exists_cube {O : Set (Fin n → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ Icc a b ⊆ O := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hO x hx
  refine ⟨fun i => x i - ε / 2, fun i => x i + ε / 2, fun i => by linarith, fun y hy => hb ?_⟩
  refine (dist_pi_lt_iff hε).mpr fun i => ?_
  have h1 : x i - ε / 2 ≤ y i := hy.1 i
  have h2 : y i ≤ x i + ε / 2 := hy.2 i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Step 1 -/
theorem inner_point {Y O : Set (Fin n → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) (hY : O ⊆ Y) :
    CovLE Y (n + 1) ∧ ¬ CovLE Y n := by
  obtain ⟨a, b, hab, hQ⟩ := exists_cube hO hne
  exact ⟨Subspace.subset Y (Sum.coordinates_le n),
    fun h => (Lebesgue.box hab).2 (Subspace.subset_of_subset (hQ.trans hY) h)⟩

/-- Step 2 -/
theorem injective_le {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {f : U → (Fin m → ℝ)} (hf : Continuous f) (hi : Function.Injective f) : n ≤ m := by
  obtain ⟨a, b, hab, hQ⟩ := exists_cube hU hne
  -- the map on the cube is a homeomorphism onto its image, because the cube is compact
  let g : Icc a b → (Fin m → ℝ) := fun x => f (inclusion hQ x)
  have gc : Continuous g := hf.comp (continuous_inclusion hQ)
  have gi : Function.Injective g := hi.comp (inclusion_injective hQ)
  have emb := (gc.isClosedEmbedding gi).isEmbedding
  have h : CovLE (range g) (m + 1) := Subspace.subset _ (Sum.coordinates_le m)
  have h' : CovLE (Icc a b) (m + 1) := h.homeomorph emb.toHomeomorph.symm
  by_contra! hlt
  exact (Lebesgue.box hab).2 (h'.mono hlt)

/-- Step 3 -/
theorem homeomorph_eq (e : (Fin n → ℝ) ≃ₜ (Fin m → ℝ)) : n = m := by
  have key {n m : ℕ} (e : (Fin n → ℝ) ≃ₜ (Fin m → ℝ)) : n ≤ m :=
    injective_le (U := univ) isOpen_univ univ_nonempty (f := fun x => e x)
      (e.continuous.comp continuous_subtypeVal) (e.injective.comp Subtype.val_injective)
  exact le_antisymm (key e) (key e.symm)

/-- top.dimension.invariance.proof. The last part says that "injective" cannot be left out in (b);
the map is the first coordinate of the plane. -/
theorem invariance :
    (∀ (n : ℕ) (Y O : Set (Fin n → ℝ)), IsOpen O → O.Nonempty → O ⊆ Y →
      CovLE Y (n + 1) ∧ ¬ CovLE Y n) ∧
    (∀ (n m : ℕ) (U : Set (Fin n → ℝ)) (f : U → (Fin m → ℝ)), IsOpen U → U.Nonempty →
      Continuous f → Function.Injective f → n ≤ m) ∧
    (∀ n m : ℕ, Nonempty ((Fin n → ℝ) ≃ₜ (Fin m → ℝ)) → n = m) ∧
    (∃ f : unitInterval → unitInterval × unitInterval, Continuous f ∧ Function.Surjective f) ∧
    ¬ ∀ (n m : ℕ) (U : Set (Fin n → ℝ)) (f : U → (Fin m → ℝ)), IsOpen U → U.Nonempty →
      Continuous f → n ≤ m := by
  refine ⟨fun n Y O hO hne hY => inner_point hO hne hY,
    fun n m U f hU hne hf hi => injective_le hU hne hf hi, fun n m ⟨e⟩ => homeomorph_eq e,
    CompactSpaces.PeanoCurve.curve, fun h => ?_⟩
  have := h 2 1 univ (fun x _ => x.1 0) isOpen_univ univ_nonempty
    (continuous_pi fun _ => (continuous_apply 0).comp continuous_subtypeVal)
  omega

end Arche.Lessons.CoveringDimension.Invariance
