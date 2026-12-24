import Arche.Lessons.First.G1Affine.Determined
import Arche.Lessons.First.G1Motions.Bisector
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

set_option autoImplicit false

/-!
Two lists of points with the same distances (`geo.motions.congruence.proof`).

Euclidean spaces and the reflection `reflect n M` are those of `Bisector.lean`. Affine maps, the
dimension and independent points are those of the certificates of `geo.affine.determined`. An
isometry is Mathlib's `Isometry`, a map that keeps distances. That such a map is affine
(`geo.motions.isometry`) is taken from Mathlib.
-/

namespace Arche.Lessons.First.G1Motions.Congruence

open Bisector
open Arche.Lessons.First.G1Affine.Frames (IsAffine HasLinearPart HasDim Independent)

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- `s` is a reflection: the map `reflect n M` for a vector `n ≠ 0` and a point `M`. -/
def IsReflection (s : X → X) : Prop := ∃ (n : V) (M : X), n ≠ 0 ∧ s = reflect n M

/-- The composite `s₁ ∘ s₂ ∘ ... ∘ s_k` of a list of maps. For the empty list it is the identity. -/
def comp (l : List (X → X)) : X → X := l.foldr (fun s g => s ∘ g) id

/-- `f` is a composite of at most `k` reflections. -/
def IsProduct (k : ℕ) (f : X → X) : Prop :=
  ∃ l : List (X → X), l.length ≤ k ∧ (∀ s ∈ l, IsReflection s) ∧ f = comp l

theorem IsProduct.isometry {k : ℕ} {f : X → X} (h : IsProduct k f) : Isometry f := by
  obtain ⟨l, -, hl, rfl⟩ := h
  induction l with
  | nil => exact isometry_id
  | cons s l ih =>
    obtain ⟨n, M, hn, rfl⟩ := hl s (by simp)
    exact (isometry_reflect hn M).comp (ih fun t ht => hl t (by simp [ht]))

/-- Step 1. If the isometry `g` sends `P_i` to `Q_i` for all `i < k`, then `g`, or `s ∘ g` with the
reflection `s` in the perpendicular bisector of `g(P_k)` and `Q_k`, sends `P_i` to `Q_i` for all
`i ≤ k`. -/
theorem one_more {m : ℕ} {P Q : Fin m → X} (h : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j))
    {g : X → X} (hg : Isometry g) (k : Fin m) (hk : ∀ i < k, g (P i) = Q i) :
    (∀ i ≤ k, g (P i) = Q i) ∨
      ∃ s : X → X, IsReflection s ∧ ∀ i ≤ k, (s ∘ g) (P i) = Q i := by
  by_cases hgk : g (P k) = Q k
  · exact Or.inl fun i hi => hi.lt_or_eq.elim (hk i) fun e => e ▸ hgk
  · obtain ⟨-, hH, -, -, -, hfix, hs⟩ := bisector.1 _ _ hgk
    refine Or.inr ⟨reflect (Q k -ᵥ g (P k)) (midpoint ℝ (g (P k)) (Q k)),
      ⟨_, _, vsub_ne_zero.2 (Ne.symm hgk), rfl⟩, fun i hi => ?_⟩
    rcases hi.lt_or_eq with hi | rfl
    · have hd : dist (Q i) (g (P k)) = dist (Q i) (Q k) := by
        rw [← h i k, ← hg.dist_eq (P i) (P k), hk i hi]
      rw [Function.comp_apply, hk i hi]
      exact (hfix (Q i)).2 (hH.subset hd)
    · exact hs

/-- Step 2: start with the identity and use Step 1 for one point after another. -/
theorem exists_product {m : ℕ} {P Q : Fin m → X}
    (h : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) :
    ∃ f : X → X, IsProduct m f ∧ ∀ i, f (P i) = Q i := by
  have main : ∀ k ≤ m, ∃ f : X → X, IsProduct k f ∧ ∀ i : Fin m, i.1 < k → f (P i) = Q i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨id, ⟨[], by simp, by simp, rfl⟩, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, hg, hgP⟩ := ih (by omega)
      have hiso := hg.isometry
      obtain ⟨l, hl, hr, rfl⟩ := hg
      rcases one_more h hiso ⟨k, hk⟩ fun i hi => hgP i hi with h1 | ⟨s, hs, h1⟩
      · exact ⟨_, ⟨l, by omega, hr, rfl⟩, fun i hi => h1 i (Fin.le_def.2 (by simpa using by omega))⟩
      · refine ⟨_, ⟨s :: l, by simpa using hl, ?_, rfl⟩,
          fun i hi => h1 i (Fin.le_def.2 (by simpa using by omega))⟩
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        exacts [hs, hr t ht]
  obtain ⟨f, hf, hfP⟩ := main m le_rfl
  exact ⟨f, hf, fun i => hfP i i.2⟩

/-- Isometries are affine (geo.motions.isometry), from Mathlib. -/
theorem isAffine_of_isometry {f : X → X} (hf : Isometry f) : IsAffine ℝ f :=
  ⟨hf.affineIsometryOfStrictConvexSpace.linear, fun P v =>
    hf.affineIsometryOfStrictConvexSpace.toAffineMap.map_vadd P v⟩

/-- Step 3: isometries that agree at the points of a frame are equal. -/
theorem eq_of_frame {n : ℕ} (hd : HasDim ℝ V n) {F : Fin (n + 1) → X} (hF : Independent ℝ F)
    {f g : X → X} (hf : Isometry f) (hg : Isometry g) (h : ∀ i, f (F i) = g (F i)) : f = g :=
  G1Affine.Determined.unique hd hF (Q := fun i => g (F i)) (isAffine_of_isometry hf) h
    (isAffine_of_isometry hg) fun _ => rfl

/-- Every space of finite dimension `n` has a frame: a point `P₀` and the points `P₀ + v_i` for a
basis `v_1, ..., v_n`. -/
theorem exists_frame {n : ℕ} (hd : HasDim ℝ V n) : ∃ F : Fin (n + 1) → X, Independent ℝ F := by
  obtain ⟨O⟩ : Nonempty X := inferInstance
  have := hd.1
  let b := Module.finBasisOfFinrankEq ℝ V hd.2
  refine ⟨Fin.cons O fun i => b i +ᵥ O, ?_⟩
  simpa [Independent] using b.linearIndependent

/-- **geo.motions.congruence.proof.** -/
theorem congruence :
    (∀ (m : ℕ) (P Q : Fin m → X), 1 ≤ m → (∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) →
      -- (a) a composite of at most `m` reflections is an isometry that sends each `P_i` to `Q_i`
      (∃ f : X → X, Isometry f ∧ (∀ i, f (P i) = Q i) ∧
        ∃ l : List (X → X), l.length ≤ m ∧ (∀ s ∈ l, IsReflection s) ∧ f = comp l) ∧
      -- (b) if `X` has the finite dimension `n` and some of the `P_i` form a frame, there is only
      -- one such isometry
      ∀ n : ℕ, HasDim ℝ V n → (∃ e : Fin (n + 1) → Fin m, Independent ℝ fun i => P (e i)) →
        ∃! f : X → X, Isometry f ∧ ∀ i, f (P i) = Q i) ∧
    -- (c) in dimension `n` every isometry is a composite of at most `n + 1` reflections
    ∀ n : ℕ, HasDim ℝ V n → ∀ f : X → X, Isometry f →
      ∃ l : List (X → X), l.length ≤ n + 1 ∧ (∀ s ∈ l, IsReflection s) ∧ f = comp l := by
  refine ⟨fun m P Q _ h => ?_, fun n hd f hf => ?_⟩
  · obtain ⟨f, hf, hfP⟩ := exists_product h
    refine ⟨⟨f, hf.isometry, hfP, hf⟩, fun n hd ⟨e, he⟩ => ⟨f, ⟨hf.isometry, hfP⟩, ?_⟩⟩
    rintro g ⟨hg, hgP⟩
    exact eq_of_frame hd he hg hf.isometry fun i => by rw [hgP, hfP]
  · -- Step 4
    obtain ⟨F, hF⟩ := exists_frame (X := X) hd
    obtain ⟨g, hg, hgF⟩ := exists_product (P := F) (Q := fun i => f (F i))
      fun i j => (hf.dist_eq _ _).symm
    have : f = g := eq_of_frame hd hF hf hg.isometry fun i => (hgF i).symm
    exact this ▸ hg

end Arche.Lessons.First.G1Motions.Congruence
