import Arche.Lessons.First.G1Affine.Group
import Arche.Lessons.First.G1Affine.Fixed
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThreePoints

/-!
Certificates for the drills of `library/drills/dev.geo.affine.determined.three-points.yaml`.

`IsAffine K f` says that `f` has a linear part `L`, so that `f (P + v) = f P + L v`
(`HasLinearPart f L`). The maps with this property are the maps that respect averages
(`Arche.Lessons.First.G1Affine.Averages`). `Aff K X` is the group of the affine maps of `X` to itself
that have an inverse. Mathlib writes `v +ᵥ P` for `P + v` and `Q -ᵥ P` for the shift from `P` to `Q`.
Three points are an ordered triangle if they are not `Collinear`, that is, not on one line.
-/

open Arche.Lessons.First.G1Affine.Frames Arche.Lessons.First.G1Affine.Determined
  Arche.Lessons.First.G1Affine.Group

section Tools

variable {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Y]

/-- The affine maps are Mathlib's affine maps. -/
theorem isAffine_iff_exists {f : X → Y} : IsAffine K f ↔ ∃ F : X →ᵃ[K] Y, ⇑F = f :=
  ⟨fun ⟨L, h⟩ => ⟨⟨f, L, h⟩, rfl⟩, by rintro ⟨F, rfl⟩; exact ⟨F.linear, F.map_vadd⟩⟩

/-- A map of the plane of pairs is affine exactly when it is given by two equations of degree at
most one. -/
theorem isAffine_iff_eq {f : K × K → K × K} :
    IsAffine K f ↔ ∃ a b c d p q : K, ∀ x y, f (x, y) = (p + a * x + b * y, q + c * x + d * y) := by
  constructor
  · rintro ⟨L, h⟩
    refine ⟨(L (1, 0)).1, (L (0, 1)).1, (L (1, 0)).2, (L (0, 1)).2, (f 0).1, (f 0).2,
      fun x y => ?_⟩
    have h1 := h 0 (x, y)
    have h2 : ((x, y) : K × K) = x • (1, 0) + y • (0, 1) := by simp
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
    rw [h1, h2, map_add, map_smul, map_smul]
    ext <;> simp <;> ring
  · rintro ⟨a, b, c, d, p, q, h⟩
    refine ⟨⟨⟨fun v => (a * v.1 + b * v.2, c * v.1 + d * v.2), fun v w => ?_⟩, fun r v => ?_⟩,
      fun P v => ?_⟩
    · ext <;> simp <;> ring
    · ext <;> simp <;> ring
    · obtain ⟨x, y⟩ := P
      obtain ⟨v, w⟩ := v
      ext <;> simp [h] <;> ring

/-- Three points on no line are independent points, and conversely. -/
theorem independent_iff {P : Fin (2 + 1) → X} :
    Independent K P ↔ ¬ Collinear K {P 0, P 1, P 2} := by
  have e : P = ![P 0, P 1, P 2] := by ext i; fin_cases i <;> rfl
  rw [← affineIndependent_iff_not_collinear_set, ← e,
    affineIndependent_iff_linearIndependent_vsub K P 0, ← linearIndependent_equiv (finSuccAboveEquiv 
      (0 : Fin (2 + 1)))]
  rfl

/-- Three images decide: there is exactly one affine map of a plane that sends three given points on
no line to three given points. It has an inverse exactly when the images are on no line. -/
theorem three_images (hd : HasDim K V 2) {A B C : X} (h : ¬ Collinear K {A, B, C}) (A' B' C' : Y) :
    (∃! f : X → Y, IsAffine K f ∧ f A = A' ∧ f B = B' ∧ f C = C') ∧
    ∀ f : X → Y, IsAffine K f → f A = A' → f B = B' → f C = C' →
      (Function.Bijective f ↔ ¬ Collinear K {A', B', C'} ∧ HasDim K W 2) := by
  have hP : Independent K ![A, B, C] := independent_iff.2 h
  obtain ⟨h1, h2⟩ := determined hd hP ![A', B', C']
  constructor
  · simpa [Fin.forall_fin_succ] using h1
  · intro f hf ha hb hc
    have := (h2 f hf (by simp [Fin.forall_fin_succ, ha, hb, hc])).2.2
    rwa [independent_iff] at this

/-- The same for the group: exactly one element sends an ordered triangle to another. -/
theorem existsUnique_aff (hd : HasDim K V 2) {A B C A' B' C' : X} (h : ¬ Collinear K {A, B, C})
    (h' : ¬ Collinear K {A', B', C'}) :
    ∃! g : Aff K X, g.1 A = A' ∧ g.1 B = B' ∧ g.1 C = C' := by
  obtain ⟨⟨f, ⟨hf, ha, hb, hc⟩, hu⟩, hbij⟩ := three_images hd h A' B' C'
  refine ⟨⟨Equiv.ofBijective f ((hbij f hf ha hb hc).2 ⟨h', hd⟩), hf⟩, ⟨ha, hb, hc⟩, fun g hg => ?_⟩
  exact Subtype.ext (DFunLike.coe_injective (hu g.1 ⟨g.2, hg⟩))

/-- The line through `A` and `B` consists of the points `A + r (B - A)`. -/
theorem mem_line {A B C : X} : C ∈ line[K, A, B] ↔ ∃ r : K, AffineMap.lineMap A B r = C := by
  have h := vadd_left_mem_affineSpan_pair (k := K) (p₁ := A) (p₂ := B) (v := C -ᵥ A)
  rw [vsub_vadd] at h
  rw [h]
  exact exists_congr fun r => by
    rw [AffineMap.lineMap_apply, eq_comm, ← eq_vadd_iff_vsub_eq, eq_comm]

/-- The plane of the pairs has the dimension `2`. -/
theorem hasDim_pairs : HasDim K (K × K) 2 := ⟨inferInstance, by simp⟩

/-- In the plane of pairs three points are on one line exactly when a determinant is `0`. -/
theorem collinear_iff_det {A B C : K × K} : Collinear K {A, B, C} ↔
    (B.1 - A.1) * (C.2 - A.2) = (C.1 - A.1) * (B.2 - A.2) := by
  by_cases hAB : A = B
  · subst hAB
    simp [collinear_pair]
  rw [collinear_iff_of_mem (p₀ := A) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨s, hs⟩ := hv C (by simp)
    rw [hr, hs]
    simp
    ring
  · intro h
    refine ⟨B - A, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
    by_cases h1 : B.1 - A.1 = 0
    · have h2 : B.2 - A.2 ≠ 0 := fun h2 =>
        hAB (Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm)
      refine ⟨(C.2 - A.2) / (B.2 - A.2), ?_⟩
      rw [h1, zero_mul, eq_comm, mul_eq_zero, or_iff_left h2] at h
      ext
      · simp [h1, sub_eq_zero.1 h]
      · simp [div_mul_cancel₀ _ h2]
    · refine ⟨(C.1 - A.1) / (B.1 - A.1), ?_⟩
      ext
      · simp [div_mul_cancel₀ _ h1]
      · have : (C.1 - A.1) / (B.1 - A.1) * (B.2 - A.2) = C.2 - A.2 := by
          rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ h1]
        simp [this]

end Tools

/-! ### From the plan to the picture and back -/

/-- `lamp-and-door`: an affine map with the three given values sends exactly the point `(4, 1)` to the
lamp `(4, 5)`, and it sends the door `(0, 2)` to `(3, 6)`. There is such a map. The lamp has in the
photograph the weights `1/4, 1/2, 1/4` and no others, and the door is the midpoint of the first and
the third corner, in both pictures. -/
theorem lamp_and_door :
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f → f (0, 0) = (1, 2) → f (8, 0) = (5, 4) →
      f (0, 4) = (5, 10) → (∀ p, f p = (4, 5) ↔ p = (4, 1)) ∧ f (0, 2) = (3, 6)) ∧
    (∃ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ f (0, 0) = (1, 2) ∧ f (8, 0) = (5, 4) ∧
      f (0, 4) = (5, 10)) ∧
    ((4, 5) - (1, 2) : ℝ × ℝ) = (3, 3) ∧
    ((5, 4) - (1, 2) : ℝ × ℝ) = (4, 2) ∧ ((5, 10) - (1, 2) : ℝ × ℝ) = (4, 8) ∧
    ((3, 3) : ℝ × ℝ) = (1 / 2 : ℝ) • (4, 2) + (1 / 4 : ℝ) • (4, 8) ∧
    (∀ a b c : ℝ, a + b + c = 1 ∧
      ((4, 5) : ℝ × ℝ) = a • (1, 2) + b • (5, 4) + c • (5, 10) ↔ a = 1 / 4 ∧ b = 1 / 2 ∧ c = 1 / 4) ∧
    (1 / 2 : ℝ) • ((8, 0) : ℝ × ℝ) + (1 / 4 : ℝ) • (0, 4) = (4, 1) ∧
    ((0, 2) : ℝ × ℝ) = midpoint ℝ (0, 0) (0, 4) ∧ ((3, 6) : ℝ × ℝ) = midpoint ℝ (1, 2) (5, 10) := by
  refine ⟨fun f hf h0 h1 h2 => ?_, ⟨fun p => (1 + 1 / 2 * p.1 + 1 * p.2, 2 + 1 / 4 * p.1 + 2 * p.2),
    isAffine_iff_eq.2 ⟨_, _, _, _, _, _, fun x y => rfl⟩, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, fun a b c => ?_, by norm_num, ?_, ?_⟩
  · obtain ⟨a, b, c, d, p, q, h⟩ := isAffine_iff_eq.1 hf
    rw [h, Prod.mk.injEq] at h0 h1 h2
    obtain ⟨h0, h0'⟩ := h0
    obtain ⟨h1, h1'⟩ := h1
    obtain ⟨h2, h2'⟩ := h2
    obtain rfl : p = 1 := by linarith
    obtain rfl : q = 2 := by linarith
    obtain rfl : a = 1 / 2 := by linarith
    obtain rfl : b = 1 := by linarith
    obtain rfl : c = 1 / 4 := by linarith
    obtain rfl : d = 2 := by linarith
    refine ⟨fun ⟨x, y⟩ => ?_, by rw [h]; norm_num⟩
    rw [h, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h3, h4⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num
  · rw [midpoint_eq_smul_add]; norm_num
  · rw [midpoint_eq_smul_add]; norm_num

/-! ### Which images are possible? -/

/-- `how-many-maps`: for any two different points `A`, `B` of the real plane and any points `A'`, `B'`,
the same or not, infinitely many affine maps send `A` to `A'` and `B` to `B'`. So there is never none,
and never exactly one or two. There is a third point `C` that is not on the line through `A` and `B`.
For each such `C` and each `C'` exactly one of these maps sends `C` to `C'`, so there are as many maps
as points. A constant map is affine. On a line two points are enough. -/
theorem how_many_maps :
    (∀ A B A' B' : ℝ × ℝ, A ≠ B →
      {f : ℝ × ℝ → ℝ × ℝ | IsAffine ℝ f ∧ f A = A' ∧ f B = B'}.Infinite ∧
      (∃ C, ¬ Collinear ℝ {A, B, C}) ∧
      ∀ C, ¬ Collinear ℝ {A, B, C} →
        (∀ C', ∃! f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ f A = A' ∧ f B = B' ∧ f C = C') ∧
        Set.BijOn (fun f => f C) {f : ℝ × ℝ → ℝ × ℝ | IsAffine ℝ f ∧ f A = A' ∧ f B = B'}
          Set.univ) ∧
    (∀ P : ℝ × ℝ, IsAffine ℝ fun _ : ℝ × ℝ => P) ∧
    (∀ A B A' B' : ℝ, A ≠ B → ∃! f : ℝ → ℝ, IsAffine ℝ f ∧ f A = A' ∧ f B = B') := by
  refine ⟨fun A B A' B' hAB => ?_, fun P => isAffine_iff_exists.2 ⟨AffineMap.const ℝ _ P, rfl⟩,
    fun A B A' B' hAB => ?_⟩
  · have key : ∀ C, ¬ Collinear ℝ {A, B, C} →
        (∀ C', ∃! f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ f A = A' ∧ f B = B' ∧ f C = C') ∧
        Set.BijOn (fun f => f C) {f : ℝ × ℝ → ℝ × ℝ | IsAffine ℝ f ∧ f A = A' ∧ f B = B'}
          Set.univ := by
      intro C hC
      have h1 := fun C' => (three_images hasDim_pairs hC A' B' C').1
      refine ⟨h1, fun _ _ => trivial, fun f hf g hg e => ?_, fun C' _ => ?_⟩
      · exact (h1 (f C)).unique ⟨hf.1, hf.2.1, hf.2.2, rfl⟩ ⟨hg.1, hg.2.1, hg.2.2, Eq.symm e⟩
      · obtain ⟨f, hf, -⟩ := h1 C'
        exact ⟨f, ⟨hf.1, hf.2.1, hf.2.2.1⟩, hf.2.2.2⟩
    have hex : ∃ C, ¬ Collinear ℝ {A, B, C} := by
      -- turn the shift from `A` to `B` by a quarter
      refine ⟨(A.1 - (B.2 - A.2), A.2 + (B.1 - A.1)), fun h => hAB ?_⟩
      rw [collinear_iff_det] at h
      simp only at h
      ext <;> nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
    refine ⟨?_, hex, key⟩
    obtain ⟨C, hC⟩ := hex
    intro hfin
    have := hfin.image fun f => f C
    rw [(key C hC).2.image_eq] at this
    exact Set.infinite_univ this
  · have hP : Independent ℝ (![A, B] : Fin (1 + 1) → ℝ) := by
      refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      have h : g 0 = 0 ∨ B - A = 0 := by simpa using hg
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h.resolve_right (sub_ne_zero.2 hAB.symm)
    simpa [Fin.forall_fin_succ] using
      (determined (W := ℝ) ⟨inferInstance, Module.finrank_self ℝ⟩ hP ![A', B']).1

/-- `square-to`: an affine map can send the four points to `A`, `B`, `C`, `D` in this order exactly
when `D = B + C - A`. This holds for the first, the third and the fourth list. In the second list
`B + C - A` is `(2, 2)`, and in the last one `(2, 1)`. The last list has the four corners of the square
in another order. -/
theorem square_to :
    let can (A B C D : ℝ × ℝ) : Prop := ∃ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧
      f (0, 0) = A ∧ f (1, 0) = B ∧ f (0, 1) = C ∧ f (1, 1) = D
    (can (0, 0) (2, 1) (1, 3) (3, 4) ∧ ¬ can (0, 0) (2, 0) (0, 2) (3, 3) ∧
      can (5, 5) (5, 5) (5, 5) (5, 5) ∧ can (0, 0) (1, 1) (2, 2) (3, 3) ∧
      ¬ can (0, 0) (1, 1) (1, 0) (0, 1)) ∧
    ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) - (0, 0) ∧
    (∀ A B C D, can A B C D ↔ D = B + C - A) ∧
    ((2, 0) + (0, 2) - (0, 0) : ℝ × ℝ) = (2, 2) ∧ ((1, 1) + (1, 0) - (0, 0) : ℝ × ℝ) = (2, 1) ∧
    ({(0, 0), (1, 1), (1, 0), (0, 1)} : Set (ℝ × ℝ)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  intro can
  have key : ∀ A B C D, can A B C D ↔ D = B + C - A := by
    intro A B C D
    constructor
    · rintro ⟨f, hf, rfl, rfl, rfl, rfl⟩
      obtain ⟨a, b, c, d, p, q, h⟩ := isAffine_iff_eq.1 hf
      ext <;> simp [h] <;> ring
    · rintro rfl
      refine ⟨fun x => (A.1 + (B.1 - A.1) * x.1 + (C.1 - A.1) * x.2,
        A.2 + (B.2 - A.2) * x.1 + (C.2 - A.2) * x.2),
        isAffine_iff_eq.2 ⟨_, _, _, _, _, _, fun x y => rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
        ext <;> simp <;> ring
  refine ⟨?_, by norm_num, key, by norm_num, by norm_num, ?_⟩
  · simp only [key]
    norm_num
  · ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- `write-it-down`: an affine map with the three given values has `f (0, 1) = (4, 0)` and
`f (2, 3) = (10, 2)`; it is `(x, y) ↦ (2 + x + 2y, 1 + 2x - y)`, and its linear part sends `(1, 0)` to
`(1, 2)` and `(0, 1)` to `(2, -1)`. There is such a map. -/
theorem write_it_down :
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f → f (0, 0) = (2, 1) → f (1, 0) = (3, 3) →
      f (1, 1) = (5, 2) →
      (f (0, 1) = (4, 0) ∧ f (2, 3) = (10, 2)) ∧
      f (0, 1) = f (0, 0) + f (1, 1) - f (1, 0) ∧
      (∀ x y, f (x, y) = (2 + x + 2 * y, 1 + 2 * x - y)) ∧
      ∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, HasLinearPart f L → L (1, 0) = (1, 2) ∧ L (0, 1) = (2, -1)) ∧
    (∃ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ f (0, 0) = (2, 1) ∧ f (1, 0) = (3, 3) ∧
      f (1, 1) = (5, 2)) ∧
    ((0, 1) : ℝ × ℝ) = (0, 0) + (1, 1) - (1, 0) ∧
    ((2, 1) + (5, 2) - (3, 3) : ℝ × ℝ) = (4, 0) := by
  refine ⟨fun f hf h0 h1 h2 => ?_, ⟨fun p => (2 + 1 * p.1 + 2 * p.2, 1 + 2 * p.1 + -1 * p.2),
    isAffine_iff_eq.2 ⟨_, _, _, _, _, _, fun x y => rfl⟩, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩
  have h : ∀ x y, f (x, y) = (2 + x + 2 * y, 1 + 2 * x - y) := by
    obtain ⟨a, b, c, d, p, q, h⟩ := isAffine_iff_eq.1 hf
    rw [h, Prod.mk.injEq] at h0 h1 h2
    obtain ⟨h0, h0'⟩ := h0
    obtain ⟨h1, h1'⟩ := h1
    obtain ⟨h2, h2'⟩ := h2
    obtain rfl : p = 2 := by linarith
    obtain rfl : q = 1 := by linarith
    obtain rfl : a = 1 := by linarith
    obtain rfl : b = 2 := by linarith
    obtain rfl : c = 2 := by linarith
    obtain rfl : d = -1 := by linarith
    intro x y
    rw [h]
    ext <;> simp; ring
  refine ⟨⟨by rw [h]; norm_num, by rw [h]; norm_num⟩, by simp only [h]; norm_num, h,
    fun L hL => ?_⟩
  have e : ∀ v, L v = f v - f 0 := fun v => by
    have := hL 0 v
    simp only [vadd_eq_add, add_zero] at this
    rw [this, add_sub_cancel_right]
  rw [e, e, show (0 : ℝ × ℝ) = (0, 0) from rfl, h, h, h]
  norm_num

/-! ### From one triangle to all -/

section Euclid

open EuclideanGeometry
open scoped Affine

/-- The real plane with its lengths and angles. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

theorem hasDim_E : HasDim ℝ E 2 := ⟨inferInstance, finrank_euclideanSpace_fin⟩

/-- `ABC` is a triangle: the three points are not on one line. -/
def Tri (A B C : E) : Prop := ¬ Collinear ℝ {A, B, C}

/-- The three sides are equal. -/
def EqualSides (A B C : E) : Prop := dist A B = dist B C ∧ dist B C = dist C A

/-- `S` lies on the three lines from the corners to the midpoints of the opposite sides. -/
def OnMedians (A B C S : E) : Prop :=
  S ∈ line[ℝ, A, midpoint ℝ B C] ∧ S ∈ line[ℝ, B, midpoint ℝ C A] ∧ S ∈ line[ℝ, C, midpoint ℝ A B]

/-- `H` lies on the three altitudes: the shift from each corner to `H` is orthogonal to the opposite
side. -/
def OnAltitudes (A B C H : E) : Prop :=
  inner ℝ (H - A) (C - B) = 0 ∧ inner ℝ (H - B) (A - C) = 0 ∧ inner ℝ (H - C) (B - A) = 0

/-- Statement 0: the three lines from the corners to the midpoints have a common point. -/
def MediansMeet (A B C : E) : Prop := ∃ S, OnMedians A B C S

/-- Statement 1: a common point of these lines divides each of them, between corner and midpoint, in
the ratio `2 : 1`. -/
def TwoToOne (A B C : E) : Prop :=
  ∀ S, OnMedians A B C S → S - A = (2 : ℝ) • (midpoint ℝ B C - S) ∧
    S - B = (2 : ℝ) • (midpoint ℝ C A - S) ∧ S - C = (2 : ℝ) • (midpoint ℝ A B - S)

/-- Statement 2: the three altitudes have a common point. -/
def AltitudesMeet (A B C : E) : Prop := ∃ H, OnAltitudes A B C H

/-- Statement 3: the line through the midpoints of two sides is parallel to the third side. -/
def MidlinesParallel (A B C : E) : Prop :=
  line[ℝ, midpoint ℝ A B, midpoint ℝ A C] ∥ line[ℝ, B, C] ∧
  line[ℝ, midpoint ℝ B C, midpoint ℝ B A] ∥ line[ℝ, C, A] ∧
  line[ℝ, midpoint ℝ C A, midpoint ℝ C B] ∥ line[ℝ, A, B]

/-- Statement 4: the three angles are equal. -/
def EqualAngles (A B C : E) : Prop := ∠ C A B = ∠ A B C ∧ ∠ A B C = ∠ B C A

/-- The statement `Q` about a triangle is kept by all affine maps that have an inverse. -/
def Kept (Q : E → E → E → Prop) : Prop :=
  ∀ (g : Aff ℝ E) (A B C : E), Tri A B C → Q A B C → Q (g.1 A) (g.1 B) (g.1 C)

/-- Three points are a triangle exactly when a determinant is not `0`. -/
theorem tri_iff_det {A B C : E} :
    Tri A B C ↔ (B 0 - A 0) * (C 1 - A 1) ≠ (C 0 - A 0) * (B 1 - A 1) := by
  have h : Collinear ℝ {A, B, C} ↔
      Collinear ℝ {((A 0, A 1) : ℝ × ℝ), (B 0, B 1), (C 0, C 1)} := by
    rw [collinear_iff_of_mem (p₀ := A) (by simp),
      collinear_iff_of_mem (p₀ := ((A 0, A 1) : ℝ × ℝ)) (by simp)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨v, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
      refine ⟨(v 0, v 1), ⟨0, by simp⟩, ⟨s, ?_⟩, ⟨t, ?_⟩⟩
      · conv_lhs => rw [hs]
        simp
      · conv_lhs => rw [ht]
        simp
    · rintro ⟨v, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
      simp only [vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at hs ht
      refine ⟨!₂[v.1, v.2], ⟨0, by simp⟩, ⟨s, ?_⟩, ⟨t, ?_⟩⟩
      · ext i; fin_cases i
        exacts [by simpa using hs.1, by simpa using hs.2]
      · ext i; fin_cases i
        exacts [by simpa using ht.1, by simpa using ht.2]
  rw [Tri, h, collinear_iff_det]

/-- An equilateral triangle. -/
theorem equal_sides_example : Tri !₂[(0 : ℝ), 0] !₂[(2 : ℝ), 0] !₂[(1 : ℝ), √3] ∧
    EqualSides !₂[(0 : ℝ), 0] !₂[(2 : ℝ), 0] !₂[(1 : ℝ), √3] := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨tri_iff_det.2 (by simp), ?_⟩
  simp only [EqualSides, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  constructor <;> congr 1 <;> simp <;> norm_num [h3]

/-- What all affine maps keep has to be proved only for triangles with three equal sides. -/
theorem carry {Q : E → E → E → Prop} (hQ : Kept Q)
    (h : ∀ A B C, Tri A B C → EqualSides A B C → Q A B C) (A B C : E) (hT : Tri A B C) :
    Q A B C := by
  obtain ⟨ht, he⟩ := equal_sides_example
  obtain ⟨g, ⟨rfl, rfl, rfl⟩, -⟩ := existsUnique_aff hasDim_E ht hT
  exact hQ g _ _ _ ht (h _ _ _ ht he)

theorem mem_line_image (F : E →ᵃ[ℝ] E) {P Q S : E} (h : S ∈ line[ℝ, P, Q]) :
    F S ∈ line[ℝ, F P, F Q] := by
  obtain ⟨r, rfl⟩ := mem_line.1 h
  exact mem_line.2 ⟨r, (F.apply_lineMap P Q r).symm⟩

theorem onMedians_image (g : Aff ℝ E) {A B C S : E} (h : OnMedians A B C S) :
    OnMedians (g.1 A) (g.1 B) (g.1 C) (g.1 S) := by
  obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
  simp only [← hF, OnMedians, ← F.map_midpoint]
  exact ⟨mem_line_image F h.1, mem_line_image F h.2.1, mem_line_image F h.2.2⟩

theorem mediansMeet_kept : Kept MediansMeet := fun g _ _ _ _ ⟨S, hS⟩ => ⟨g.1 S, onMedians_image g hS⟩

theorem twoToOne_kept : Kept TwoToOne := by
  intro g A B C _ h S hS
  obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
  obtain ⟨S, rfl⟩ := g.1.surjective S
  have h1 := onMedians_image g⁻¹ hS
  have e : ∀ P, (g⁻¹ : Aff ℝ E).1 (g.1 P) = P := g.1.symm_apply_apply
  rw [e, e, e, e] at h1
  obtain ⟨a, b, c⟩ := h S h1
  have sub : ∀ P Q : E, F P - F Q = F.linear (P - Q) := fun P Q => (F.linear_apply_vsub P Q).symm
  simp only [← hF, ← F.map_midpoint, sub, a, b, c, map_smul, and_self]

theorem parallel_image (F : E →ᵃ[ℝ] E) {P Q R S : E} (h : line[ℝ, P, Q] ∥ line[ℝ, R, S]) :
    line[ℝ, F P, F Q] ∥ line[ℝ, F R, F S] := by
  have e : ∀ P Q : E, line[ℝ, F P, F Q] = line[ℝ, P, Q].map F := fun P Q => by
    rw [AffineSubspace.map_span, Set.image_pair]
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq] at h ⊢
  rw [← direction_affineSpan, ← direction_affineSpan] at h ⊢
  rw [e, e, AffineSubspace.map_direction, AffineSubspace.map_direction, h]

theorem midlinesParallel_kept : Kept MidlinesParallel := by
  intro g A B C _ h
  obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
  simp only [← hF, MidlinesParallel, ← F.map_midpoint]
  exact ⟨parallel_image F h.1, parallel_image F h.2.1, parallel_image F h.2.2⟩

theorem inner_E (v w : E) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The three altitudes of every triangle have a common point. -/
theorem altitudesMeet (A B C : E) (h : Tri A B C) : AltitudesMeet A B C := by
  have hD := sub_ne_zero.2 (tri_iff_det.1 h)
  set D := (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) with hDef
  -- the solution of two of the equations, by Cramer's rule
  let p := (A 0 * (C 0 - B 0) + A 1 * (C 1 - B 1))
  let q := (B 0 * (A 0 - C 0) + B 1 * (A 1 - C 1))
  have h1 : (p * (A 1 - C 1) - q * (C 1 - B 1)) / D * (C 0 - B 0) +
      (q * (C 0 - B 0) - p * (A 0 - C 0)) / D * (C 1 - B 1) = p := by
    field_simp
    simp only [hDef]
    ring
  have h2 : (p * (A 1 - C 1) - q * (C 1 - B 1)) / D * (A 0 - C 0) +
      (q * (C 0 - B 0) - p * (A 0 - C 0)) / D * (A 1 - C 1) = q := by
    field_simp
    simp only [hDef]
    ring
  refine ⟨!₂[(p * (A 1 - C 1) - q * (C 1 - B 1)) / D, (q * (C 0 - B 0) - p * (A 0 - C 0)) / D], ?_⟩
  simp only [OnAltitudes, inner_E, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination -h1 - h2

/-- The angles of a triangle are equal exactly when its sides are. -/
theorem equalAngles_iff {A B C : E} (h : Tri A B C) : EqualAngles A B C ↔ EqualSides A B C := by
  have hne : ∀ {P Q R : E}, Tri P Q R → ∠ Q P R ≠ Real.pi := fun {P Q R} h' e =>
    h' (by have := collinear_of_angle_eq_pi e; rwa [Set.insert_comm] at this)
  have hC : Tri C A B := by
    have e : ({C, A, B} : Set E) = {A, B, C} := by ext; simp; tauto
    rwa [Tri, e]
  constructor
  · rintro ⟨h1, h2⟩
    have a : dist C A = dist C B := dist_eq_of_angle_eq_angle_of_angle_ne_pi
      (by rw [h1, angle_comm]) (hne hC)
    have b : dist A B = dist A C := dist_eq_of_angle_eq_angle_of_angle_ne_pi
      (by rw [h2, angle_comm]) (by rw [angle_comm]; exact fun e => hne h (by rwa [angle_comm]))
    exact ⟨by rw [b, dist_comm A C, a, dist_comm], by rw [a, dist_comm]⟩
  · rintro ⟨h1, h2⟩
    constructor
    · rw [angle_comm A B C]
      exact angle_eq_angle_of_dist_eq (by rw [← h2, dist_comm])
    · rw [angle_comm B C A]
      exact angle_eq_angle_of_dist_eq (by rw [h1, h2, dist_comm])

/-- Statement 0 holds: the common point is the average of the corners with equal weights. -/
theorem mediansMeet (A B C : E) : MediansMeet A B C := by
  refine ⟨(1 / 3 : ℝ) • (A + B + C), mem_line.2 ⟨2 / 3, ?_⟩, mem_line.2 ⟨2 / 3, ?_⟩,
    mem_line.2 ⟨2 / 3, ?_⟩⟩ <;>
  · rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, invOf_eq_inv, vsub_eq_sub, vadd_eq_add]
    module

/-- Statement 1 holds for every triangle. -/
theorem twoToOne (A B C : E) (h : Tri A B C) : TwoToOne A B C := by
  rintro S ⟨h1, h2, -⟩
  obtain ⟨r, hr⟩ := mem_line.1 h1
  obtain ⟨s, hs⟩ := mem_line.1 h2
  rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, invOf_eq_inv, vsub_eq_sub, vadd_eq_add]
    at hr hs
  have hP : Independent ℝ ![A, B, C] := independent_iff.2 h
  have hz := Fintype.linearIndependent_iff.1 hP ![r / 2 - 1 + s, r / 2 - s / 2] (by
    simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub]
    linear_combination (norm := module) hr - hs)
  have e0 : r / 2 - 1 + s = 0 := hz 0
  have e1 : r / 2 - s / 2 = 0 := hz 1
  obtain rfl : r = 2 / 3 := by linarith
  subst hr
  simp only [midpoint_eq_smul_add, invOf_eq_inv]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- Statement 3 holds. -/
theorem midlinesParallel (A B C : E) : MidlinesParallel A B C := by
  have key : ∀ P Q R : E, line[ℝ, midpoint ℝ P Q, midpoint ℝ P R] ∥ line[ℝ, Q, R] := by
    intro P Q R
    refine AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.2
      ⟨Units.mk0 (2 : ℝ) two_ne_zero, ?_⟩
    rw [Units.smul_mk0, midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, vsub_eq_sub,
      vsub_eq_sub]
    module
  exact ⟨key A B C, key B C A, key C A B⟩

/-- `which-carry-over`: a statement that all affine maps with an inverse keep holds for every triangle
if it holds for the triangles with three equal sides. Statements 0, 1 and 3 are kept, so they follow.
Statement 2 is about altitudes, and these are not kept: for some triangle with equal sides and some
affine map the common point of the altitudes does not go to a common point of the altitudes of the
image, and an altitude does not go to an altitude. The statement is true for every triangle all the
same. (Statements 0, 1 and 3 are also proved outright.) Statement 4 holds only for triangles with
three equal sides, and so not for all. Affine maps do not keep right angles, and they can make
either of two sides of a triangle the longer one. -/
theorem which_carry_over :
    (∀ Q, Kept Q → (∀ A B C, Tri A B C → EqualSides A B C → Q A B C) →
      ∀ A B C, Tri A B C → Q A B C) ∧
    (Kept MediansMeet ∧ Kept TwoToOne ∧ Kept MidlinesParallel) ∧
    (∀ A B C, Tri A B C → MediansMeet A B C ∧ TwoToOne A B C ∧ MidlinesParallel A B C) ∧
    ((∃ (A B C H : E) (g : Aff ℝ E), Tri A B C ∧ EqualSides A B C ∧ OnAltitudes A B C H ∧
        ¬ OnAltitudes (g.1 A) (g.1 B) (g.1 C) (g.1 H) ∧
        inner ℝ (H - B) (A - C) = 0 ∧ inner ℝ (g.1 H - g.1 B) (g.1 A - g.1 C) ≠ 0) ∧
      ∀ A B C, Tri A B C → AltitudesMeet A B C) ∧
    ((∀ A B C, Tri A B C → EqualSides A B C → EqualAngles A B C) ∧
      (∀ A B C, Tri A B C → EqualAngles A B C → EqualSides A B C) ∧
      ¬ ∀ A B C, Tri A B C → EqualAngles A B C) ∧
    (∀ A B C, Tri A B C → ∃ g h : Aff ℝ E, dist (g.1 A) (g.1 B) < dist (g.1 A) (g.1 C) ∧
      dist (h.1 A) (h.1 C) < dist (h.1 A) (h.1 B)) := by
  -- a triangle with a right angle and sides of the lengths `1` and `2`
  have t1 : Tri !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 2] := tri_iff_det.2 (by simp)
  have t2 : Tri !₂[(0 : ℝ), 0] !₂[(0 : ℝ), 2] !₂[(1 : ℝ), 0] := tri_iff_det.2 (by simp)
  have d1 : dist (!₂[(0 : ℝ), 0] : E) !₂[(1 : ℝ), 0] = 1 := by simp [EuclideanSpace.dist_eq]
  have d2 : dist (!₂[(0 : ℝ), 0] : E) !₂[(0 : ℝ), 2] = 2 := by simp [EuclideanSpace.dist_eq]
  refine ⟨fun Q => carry, ⟨mediansMeet_kept, twoToOne_kept, midlinesParallel_kept⟩,
    fun A B C h => ⟨mediansMeet A B C, twoToOne A B C h, midlinesParallel A B C⟩,
    ⟨?_, altitudesMeet⟩, ⟨fun A B C h => (equalAngles_iff h).2, fun A B C h => (equalAngles_iff h).1,
    fun h => ?_⟩, fun A B C h => ?_⟩
  · obtain ⟨ht, he⟩ := equal_sides_example
    obtain ⟨g, ⟨gA, gB, gC⟩, -⟩ := existsUnique_aff hasDim_E ht t1
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    -- the centre `H` of the triangle, and its image
    have hH : (!₂[(1 : ℝ), √3 / 3] : E) =
        ((1 / 3 : ℝ) • (!₂[(2 : ℝ), 0] - !₂[(0 : ℝ), 0]) +
          (1 / 3 : ℝ) • (!₂[(1 : ℝ), √3] - !₂[(0 : ℝ), 0])) +ᵥ !₂[(0 : ℝ), 0] := by
      ext i; fin_cases i <;> simp <;> ring
    have gH : g.1 !₂[(1 : ℝ), √3 / 3] = !₂[(1 / 3 : ℝ), 2 / 3] := by
      obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
      rw [← hF] at gA gB gC ⊢
      have sub : ∀ P Q : E, F.linear (P - Q) = F P - F Q := F.linear_apply_vsub
      rw [hH, F.map_vadd, map_add, map_smul, map_smul, sub, sub, gA, gB, gC]
      ext i; fin_cases i
      · simp
      · simp; ring
    have hB : inner ℝ (!₂[(1 : ℝ), √3 / 3] - !₂[(2 : ℝ), 0] : E)
        (!₂[(0 : ℝ), 0] - !₂[(1 : ℝ), √3]) = 0 := by
      rw [inner_E]; simp; linear_combination (-1 / 3 : ℝ) * h3
    have hB' : inner ℝ (g.1 !₂[(1 : ℝ), √3 / 3] - g.1 !₂[(2 : ℝ), 0])
        (g.1 !₂[(0 : ℝ), 0] - g.1 !₂[(1 : ℝ), √3]) ≠ 0 := by
      rw [gH, gA, gB, gC, inner_E]; norm_num
    refine ⟨_, _, _, !₂[(1 : ℝ), √3 / 3], g, ht, he, ⟨?_, hB, ?_⟩, fun h => hB' h.2.1, hB, hB'⟩
    · rw [inner_E]; simp; linear_combination (1 / 3 : ℝ) * h3
    · rw [inner_E]; simp
  · obtain ⟨h1, h2⟩ := (equalAngles_iff t1).1 (h _ _ _ t1)
    have h3 := h1.trans h2
    rw [dist_comm !₂[(0 : ℝ), 2], d1, d2] at h3
    norm_num at h3
  · obtain ⟨g, ⟨gA, gB, gC⟩, -⟩ := existsUnique_aff hasDim_E h t1
    obtain ⟨k, ⟨kA, kB, kC⟩, -⟩ := existsUnique_aff hasDim_E h t2
    refine ⟨g, k, ?_, ?_⟩
    · rw [gA, gB, gC, d1, d2]; norm_num
    · rw [kA, kB, kC, d1, d2]; norm_num

end Euclid

instance prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `count-the-maps`: the plane has `25` points, and each is the first corner of an ordered triangle.
After the first corner `A` the `24` points other than `A` can be the second, and after `A` and `B` the
`20` points outside the line through them, which has `5` points, can be the third. For a fixed
ordered triangle, sending each affine map with an inverse to the image of this triangle is a bijection
onto the ordered triangles. So there are `25 · 24 · 20 = 12000` of both. -/
theorem count_the_maps :
    let Triangle (A B C : ZMod 5 × ZMod 5) : Prop := ¬ Collinear (ZMod 5) {A, B, C}
    let maps : Set (ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5) :=
      {f | IsAffine (ZMod 5) f ∧ Function.Bijective f}
    (Nat.card (ZMod 5 × ZMod 5) = 25 ∧ {A | ∃ B C, Triangle A B C}.ncard = 25) ∧
    (∀ A, {B | ∃ C, Triangle A B C} = {B | B ≠ A} ∧ {B | ∃ C, Triangle A B C}.ncard = 24) ∧
    (∀ A B, B ≠ A → (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5)).ncard = 5 ∧
      {C | Triangle A B C} = (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5))ᶜ ∧
      {C | Triangle A B C}.ncard = 20) ∧
    maps.ncard = 12000 ∧
    (∀ A B C, Triangle A B C →
      Set.BijOn (fun f => (f A, f B, f C)) maps {T | Triangle T.1 T.2.1 T.2.2}) ∧
    {T : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) |
      Triangle T.1 T.2.1 T.2.2}.ncard = 12000 ∧
    25 * 24 * 20 = 12000 := by
  intro Triangle maps
  have h25 : Nat.card (ZMod 5 × ZMod 5) = 25 := by simp
  have ne_of : ∀ {A B C}, Triangle A B C → B ≠ A := by
    rintro A B C h rfl
    exact h (by simpa using collinear_pair (ZMod 5) B C)
  have third : ∀ A B, B ≠ A → (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5)).ncard = 5 ∧
      {C | Triangle A B C} = (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5))ᶜ ∧
      {C | Triangle A B C}.ncard = 20 := by
    intro A B hAB
    have h5 : (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5)).ncard = 5 := by
      have : (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5)) =
          Set.range (AffineMap.lineMap (k := ZMod 5) A B) := by
        ext C; exact mem_line
      rw [this, Set.ncard_range_of_injective (AffineMap.lineMap_injective _ hAB.symm),
        Nat.card_zmod]
    have hc : {C | Triangle A B C} = (line[ZMod 5, A, B] : Set (ZMod 5 × ZMod 5))ᶜ := by
      ext C
      refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB.symm
      · have := collinear_insert_of_mem_affineSpan_pair h
        rwa [Set.insert_comm, Set.pair_comm C B] at this
    refine ⟨h5, hc, ?_⟩
    rw [hc, Set.ncard_compl, h5, h25]
  have exThird : ∀ A B, B ≠ A → ∃ C, Triangle A B C := fun A B h =>
    Set.nonempty_of_ncard_ne_zero (s := {C | Triangle A B C}) (by rw [(third A B h).2.2]; norm_num)
  have second : ∀ A, {B | ∃ C, Triangle A B C} = {B | B ≠ A} ∧
      {B | ∃ C, Triangle A B C}.ncard = 24 := by
    intro A
    have e : {B | ∃ C, Triangle A B C} = {B | B ≠ A} :=
      Set.ext fun B => ⟨fun ⟨C, h⟩ => ne_of h, exThird A B⟩
    refine ⟨e, ?_⟩
    rw [e, show {B | B ≠ A} = {A}ᶜ from rfl, Set.ncard_compl, Set.ncard_singleton, h25]
  have count : {T : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) |
      Triangle T.1 T.2.1 T.2.2}.ncard = 12000 := by
    let e : {T : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) |
        Triangle T.1 T.2.1 T.2.2} ≃ Σ A, Σ B : {B // B ≠ A}, {C | Triangle A B.1 C} :=
      { toFun := fun T => ⟨T.1.1, ⟨T.1.2.1, ne_of T.2⟩, T.1.2.2, T.2⟩
        invFun := fun S => ⟨(S.1, S.2.1.1, S.2.2.1), S.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
    have inner : ∀ A : ZMod 5 × ZMod 5,
        Nat.card (Σ B : {B // B ≠ A}, {C | Triangle A B.1 C}) = 24 * 20 := by
      intro A
      rw [Nat.card_sigma, Finset.sum_congr rfl fun B _ =>
        (Nat.card_coe_set_eq _).trans (third A B.1 B.2).2.2, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul]
      congr 1
      exact (Nat.card_coe_set_eq {B | B ≠ A}).trans ((second A).1 ▸ (second A).2)
    rw [Finset.sum_congr rfl fun A _ => inner A, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, h25]
    norm_num
  have bij : ∀ A B C, Triangle A B C →
      Set.BijOn (fun f => (f A, f B, f C)) maps {T | Triangle T.1 T.2.1 T.2.2} := by
    intro A B C h
    refine ⟨fun f hf => ?_, fun f hf g hg e => ?_, fun T hT => ?_⟩
    · exact ((three_images hasDim_pairs h _ _ _).2 f hf.1 rfl rfl rfl).1 hf.2 |>.1
    · simp only [Prod.mk.injEq] at e
      exact (three_images hasDim_pairs h (g A) (g B) (g C)).1.unique ⟨hf.1, e⟩ ⟨hg.1, rfl, rfl, rfl⟩
    · obtain ⟨⟨f, ⟨hf, a, b, c⟩, -⟩, h2⟩ := three_images hasDim_pairs h T.1 T.2.1 T.2.2
      exact ⟨f, ⟨hf, (h2 f hf a b c).2 ⟨hT, hasDim_pairs⟩⟩, by simp only [a, b, c]⟩
  have first : {A | ∃ B C, Triangle A B C} = Set.univ := Set.eq_univ_of_forall fun A =>
    ⟨A + (1, 0), exThird A _ (by simp)⟩
  refine ⟨⟨h25, by rw [first, Set.ncard_univ, h25]⟩, second, third, ?_, bij, count, by norm_num⟩
  obtain ⟨B, C, h⟩ : (0 : ZMod 5 × ZMod 5) ∈ {A | ∃ B C, Triangle A B C} := first ▸ trivial
  have hb := bij _ _ _ h
  rw [← count, ← hb.image_eq, hb.injOn.ncard_image]

section Six

/-- Three points as the values of a list. -/
theorem range_three {X : Type*} (Q : Fin (2 + 1) → X) : ({Q 0, Q 1, Q 2} : Set X) = Set.range Q := by
  ext x
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The sign of a permutation of three things, as a determinant of two rows. -/
theorem sign_det : ∀ σ : Equiv.Perm (Fin (2 + 1)),
    ((if σ (Fin.succ 0) = Fin.succ 0 then 1 else 0) - if σ 0 = Fin.succ 0 then 1 else 0 : ℤ) *
        ((if σ (Fin.succ 1) = Fin.succ 1 then 1 else 0) - if σ 0 = Fin.succ 1 then 1 else 0) -
      ((if σ (Fin.succ 1) = Fin.succ 0 then 1 else 0) - if σ 0 = Fin.succ 0 then 1 else 0) *
        ((if σ (Fin.succ 0) = Fin.succ 1 then 1 else 0) - if σ 0 = Fin.succ 1 then 1 else 0) =
      (Equiv.Perm.sign σ : ℤ) := by
  decide

/-- The elements of the affine group that keep a triangle are named by the orders of its corners:
`G σ` sends the corner `P i` to the corner `P (σ i)`. The determinant of the linear part of `G σ` is
the sign of `σ`. -/
theorem corners (hd : HasDim ℝ V 2) {P : Fin (2 + 1) → X} (hP : Independent ℝ P) :
    ∃ G : Equiv.Perm (Fin (2 + 1)) → Aff ℝ X, Function.Injective G ∧
      (∀ σ g, (∀ i, g.1 (P i) = P (σ i)) ↔ g = G σ) ∧
      {g : Aff ℝ X | g.1 '' Set.range P = Set.range P} = Set.range G ∧
      ∀ σ, LinearMap.det (lin ℝ X (G σ) : V →ₗ[ℝ] V) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have inj : Function.Injective P := by
    have : AffineIndependent ℝ P := by
      have e : P = ![P 0, P 1, P 2] := by ext i; fin_cases i <;> rfl
      rw [e]
      exact affineIndependent_iff_not_collinear_set.2 (independent_iff.1 hP)
    exact this.injective
  have key : ∀ σ : Equiv.Perm (Fin (2 + 1)), ∃! g : Aff ℝ X, ∀ i, g.1 (P i) = P (σ i) := by
    intro σ
    have hσ : Independent ℝ (P ∘ σ) := by
      rw [independent_iff] at hP ⊢
      have : ({(P ∘ σ) 0, (P ∘ σ) 1, (P ∘ σ) 2} : Set X) = {P 0, P 1, P 2} := by
        rw [range_three, range_three, σ.surjective.range_comp]
      rwa [this]
    obtain ⟨g, hg, hu⟩ := existsUnique_aff hd (independent_iff.1 hP) (independent_iff.1 hσ)
    refine ⟨g, fun i => ?_, fun k hk => hu k ⟨hk 0, hk 1, hk 2⟩⟩
    fin_cases i
    exacts [hg.1, hg.2.1, hg.2.2]
  choose G hG hu using key
  have iff : ∀ σ g, (∀ i, g.1 (P i) = P (σ i)) ↔ g = G σ :=
    fun σ g => ⟨hu σ g, by rintro rfl; exact hG σ⟩
  refine ⟨G, fun σ τ h => ?_, iff, ?_, fun σ => ?_⟩
  · ext i
    have : P (σ i) = P (τ i) := by rw [← hG σ, h, hG τ]
    rw [inj this]
  · ext g
    constructor
    · intro h
      have h : g.1 '' Set.range P = Set.range P := h
      have : ∀ i, ∃ j, P j = g.1 (P i) := fun i => by
        have : g.1 (P i) ∈ g.1 '' Set.range P := ⟨_, ⟨i, rfl⟩, rfl⟩
        rwa [h] at this
      choose s hs using this
      have hsi : Function.Injective s := fun i j e =>
        inj (g.1.injective (by rw [← hs, ← hs, e]))
      exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsi),
        ((iff _ g).1 fun i => (hs i).symm).symm⟩
    · rintro ⟨σ, rfl⟩
      change (G σ).1 '' Set.range P = Set.range P
      rw [← Set.range_comp, show (G σ).1 ∘ P = P ∘ σ from funext (hG σ), σ.surjective.range_comp]
  · let b := frameBasis hd hP
    have r : ∀ (i : Fin (2 + 1)) (j : Fin 2),
        b.repr (P i -ᵥ P 0) j = if i = j.succ then 1 else 0 := by
      intro i j
      refine Fin.cases (by simp [(Fin.succ_ne_zero j).symm]) (fun i => ?_) i
      rw [← frameBasis_apply hd hP i, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    have m : ∀ i j : Fin 2, LinearMap.toMatrix b b (lin ℝ X (G σ) : V →ₗ[ℝ] V) i j =
        (((if σ j.succ = i.succ then 1 else 0) - if σ 0 = i.succ then 1 else 0 : ℤ) : ℝ) := by
      intro i j
      have e : (lin ℝ X (G σ) : V →ₗ[ℝ] V) (P j.succ -ᵥ P 0) =
          (P (σ j.succ) -ᵥ P 0) - (P (σ 0) -ᵥ P 0) := by
        have := lin_spec (G σ) (P 0) (P j.succ -ᵥ P 0)
        rw [vsub_vadd, hG, hG, eq_vadd_iff_vsub_eq] at this
        rw [vsub_sub_vsub_cancel_right]
        exact this.symm
      rw [LinearMap.toMatrix_apply, frameBasis_apply hd hP, e, map_sub, sub_apply, r, r]
      push_cast
      rfl
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, m, m, m, m, ← sign_det σ]
    simp only [Int.cast_sub, Int.cast_mul]

/-- In a triangle with three equal sides, an affine map that keeps the set of the corners keeps all
distances. -/
theorem keeps_dist {P : Fin (2 + 1) → E} (hP : Independent ℝ P) {s : ℝ}
    (hs : ∀ i j, i ≠ j → dist (P i) (P j) = s) (g : Aff ℝ E) (σ : Equiv.Perm (Fin (2 + 1)))
    (hg : ∀ i, g.1 (P i) = P (σ i)) (Q R : E) : dist (g.1 Q) (g.1 R) = dist Q R := by
  -- three equal sides give the length of every combination of two of them
  have len : ∀ (τ : Equiv.Perm (Fin (2 + 1))) (x y : ℝ),
      ‖x • (P (τ 1) - P (τ 0)) + y • (P (τ 2) - P (τ 0))‖ ^ 2 = s ^ 2 * (x ^ 2 + x * y + y ^ 2) := by
    intro τ x y
    have a : ‖P (τ 1) - P (τ 0)‖ = s := by rw [← dist_eq_norm]; exact hs _ _ (by simp)
    have b : ‖P (τ 2) - P (τ 0)‖ = s := by rw [← dist_eq_norm]; exact hs _ _ (by simp)
    have c : ‖(P (τ 1) - P (τ 0)) - (P (τ 2) - P (τ 0))‖ = s := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hs _ _ (by simp)
    have d := norm_sub_sq_real (P (τ 1) - P (τ 0)) (P (τ 2) - P (τ 0))
    rw [a, b, c] at d
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, a, b, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination (x * y) * d
  let b := frameBasis hasDim_E hP
  have hw : Q - R = b.repr (Q - R) 0 • (P 1 - P 0) + b.repr (Q - R) 1 • (P 2 - P 0) := by
    conv_lhs => rw [← b.sum_repr (Q - R), Fin.sum_univ_two, frameBasis_apply, frameBasis_apply]
    rfl
  obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
  have sub : ∀ P Q : E, F.linear (P - Q) = F P - F Q := F.linear_apply_vsub
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hF, ← sub, hw,
    map_add, map_smul, map_smul, sub, sub, hF, hg, hg, hg, len σ]
  exact (len 1 _ _).symm

end Six

/-- `one-triangle-each`: in every real plane and for every ordered triangle `ABC`, only the identity
of the affine group sends each corner to itself, and exactly six elements send the set `{A, B, C}` to
itself, exactly one for each order of the corners. If the three sides are equal, these six keep all
distances. Three of them have a linear part of determinant `1` and give the identity if repeated three
times: these are the turns, by nothing, a third and two thirds. The other three have the determinant
`-1` and give the identity if repeated twice: these are the flips. -/
theorem one_triangle_each :
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X], HasDim ℝ V 2 →
      ∀ A B C : X, ¬ Collinear ℝ {A, B, C} →
        ({g : Aff ℝ X | g.1 A = A ∧ g.1 B = B ∧ g.1 C = C} = {1} ∧
          {g : Aff ℝ X | g.1 A = A ∧ g.1 B = B ∧ g.1 C = C}.ncard = 1) ∧
        {g : Aff ℝ X | g.1 '' {A, B, C} = {A, B, C}}.ncard = 6 ∧
        ∀ σ : Equiv.Perm (Fin 3), ∃! g : Aff ℝ X, ∀ i, g.1 (![A, B, C] i) = ![A, B, C] (σ i)) ∧
    ∀ A B C : E, Tri A B C → EqualSides A B C →
      let six : Set (Aff ℝ E) := {g | g.1 '' {A, B, C} = {A, B, C}}
      (∀ g ∈ six, ∀ P Q, dist (g.1 P) (g.1 Q) = dist P Q) ∧
      {g ∈ six | LinearMap.det (lin ℝ E g : E →ₗ[ℝ] E) = 1}.ncard = 3 ∧
      {g ∈ six | LinearMap.det (lin ℝ E g : E →ₗ[ℝ] E) = -1}.ncard = 3 ∧
      (∀ g ∈ six, LinearMap.det (lin ℝ E g : E →ₗ[ℝ] E) = 1 → g ^ 3 = 1) ∧
      ∀ g ∈ six, LinearMap.det (lin ℝ E g : E →ₗ[ℝ] E) = -1 → g ^ 2 = 1 := by
  constructor
  · intro V X _ _ _ hd A B C h
    have hP : Independent ℝ ![A, B, C] := independent_iff.2 h
    obtain ⟨G, inj, iff, hr, -⟩ := corners hd hP
    have one : {g : Aff ℝ X | g.1 A = A ∧ g.1 B = B ∧ g.1 C = C} = {1} := by
      ext g
      exact ⟨fun hg => (existsUnique_aff hd h h).unique hg ⟨rfl, rfl, rfl⟩,
        by rintro rfl; exact ⟨rfl, rfl, rfl⟩⟩
    refine ⟨⟨one, by rw [one, Set.ncard_singleton]⟩, ?_,
      fun σ => ⟨G σ, (iff σ _).2 rfl, fun g => (iff σ g).1⟩⟩
    rw [show ({A, B, C} : Set X) = Set.range ![A, B, C] from range_three ![A, B, C], hr,
      Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    rfl
  · intro A B C h he six
    have hP : Independent ℝ ![A, B, C] := independent_iff.2 h
    obtain ⟨G, inj, iff, hr, hdet⟩ := corners hasDim_E hP
    have hsix : six = Set.range G := by
      rw [← hr, ← range_three ![A, B, C]]; rfl
    have hs : ∀ i j : Fin (2 + 1), i ≠ j → dist (![A, B, C] i) (![A, B, C] j) = dist A B := by
      obtain ⟨h1, h2⟩ := he
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        simp [h1, h2, dist_comm]
    have one : G 1 = 1 := ((iff 1 1).1 fun _ => rfl).symm
    have mul : ∀ σ τ, G (σ * τ) = G σ * G τ := fun σ τ => ((iff _ _).1 fun i => by
      change (G σ).1 ((G τ).1 _) = _
      rw [(iff τ _).2 rfl, (iff σ _).2 rfl]; rfl).symm
    have cnt : ∀ e : ℤ, {g ∈ six | LinearMap.det (lin ℝ E g : E →ₗ[ℝ] E) = (e : ℝ)} =
        G '' {σ | (Equiv.Perm.sign σ : ℤ) = e} := by
      intro e
      rw [hsix]
      ext g
      constructor
      · rintro ⟨⟨σ, rfl⟩, h⟩
        rw [hdet] at h
        exact ⟨σ, by exact_mod_cast h, rfl⟩
      · rintro ⟨σ, h, rfl⟩
        exact ⟨⟨σ, rfl⟩, by rw [hdet]; exact_mod_cast h⟩
    refine ⟨fun g hg P Q => ?_, ?_, ?_, fun g hg h => ?_, fun g hg h => ?_⟩
    · obtain ⟨σ, rfl⟩ := hsix ▸ hg
      exact keeps_dist hP hs _ σ ((iff σ _).2 rfl) P Q
    · have := cnt 1
      rw [Int.cast_one] at this
      rw [this, Set.ncard_image_of_injective _ inj, Set.ncard_eq_toFinset_card']
      decide
    · have := cnt (-1)
      rw [Int.cast_neg, Int.cast_one] at this
      rw [this, Set.ncard_image_of_injective _ inj, Set.ncard_eq_toFinset_card']
      decide
    · obtain ⟨σ, rfl⟩ := hsix ▸ hg
      rw [hdet] at h
      have h : (Equiv.Perm.sign σ : ℤ) = 1 := by exact_mod_cast h
      have h3 := (by decide : ∀ σ : Equiv.Perm (Fin (2 + 1)),
        (Equiv.Perm.sign σ : ℤ) = 1 → σ * σ * σ = 1) σ h
      rw [pow_succ, pow_two, ← mul, ← mul, h3, one]
    · obtain ⟨σ, rfl⟩ := hsix ▸ hg
      rw [hdet] at h
      have h : (Equiv.Perm.sign σ : ℤ) = -1 := by exact_mod_cast h
      have h2 := (by decide : ∀ σ : Equiv.Perm (Fin (2 + 1)),
        (Equiv.Perm.sign σ : ℤ) = -1 → σ * σ = 1) σ h
      rw [pow_two, ← mul, h2, one]

/-! ### What stays? -/

/-- `which-stay`: the four maps are affine. The first has the only fixed point `(-1, 2)` and the
fourth, the half-turn about `(2, 1)`, only this one. The second has none, although it is not a shift,
and the fixed points of the third are the points `(x, x)`. The linear parts of the second and the
third keep the shifts `(1, 0)` and `(1, 1)`. -/
theorem which_stay :
    let f₀ (p : ℝ × ℝ) : ℝ × ℝ := (2 * p.1 + 1, 3 * p.2 - 4)
    let f₁ (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 1, 2 * p.2)
    let f₂ (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)
    let f₃ (p : ℝ × ℝ) : ℝ × ℝ := (4 - p.1, 2 - p.2)
    ((∃! p, f₀ p = p) ∧ (¬ ∃! p, f₁ p = p) ∧ (¬ ∃! p, f₂ p = p) ∧ ∃! p, f₃ p = p) ∧
    (IsAffine ℝ f₀ ∧ IsAffine ℝ f₁ ∧ IsAffine ℝ f₂ ∧ IsAffine ℝ f₃) ∧
    (∀ p, f₀ p = p ↔ p = (-1, 2)) ∧
    ((∀ x : ℝ, x ≠ x + 1) ∧ (∃ y : ℝ, y = 2 * y) ∧ (∀ p, f₁ p ≠ p) ∧ ¬ ∃ v, ∀ p, f₁ p = p + v) ∧
    ((∀ p, f₂ p = p ↔ ∃ x, p = (x, x)) ∧ f₂ (1, 1) = (1, 1) ∧ f₂ (2, 2) = (2, 2)) ∧
    ((∀ p, f₃ p = p ↔ p = (2, 1)) ∧ ∀ v, f₃ ((2, 1) + v) = (2, 1) - v) ∧
    (∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, HasLinearPart f₁ L → L ((1, 0) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ)) ∧
    (∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, HasLinearPart f₂ L → L ((1, 1) : ℝ × ℝ) = ((1, 1) : ℝ × ℝ)) := by
  intro f₀ f₁ f₂ f₃
  have h0 : ∀ p, f₀ p = p ↔ p = (-1, 2) := by
    rintro ⟨x, y⟩
    simp only [f₀, Prod.mk.injEq]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h1 : ∀ p, f₁ p ≠ p := by
    rintro ⟨x, y⟩ h
    have := congrArg Prod.fst h
    simp [f₁] at this
  have h2 : ∀ p, f₂ p = p ↔ ∃ x, p = (x, x) := by
    rintro ⟨x, y⟩
    simp only [f₂, Prod.mk.injEq]
    exact ⟨fun h => ⟨x, rfl, h.1⟩, by rintro ⟨z, rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  have h3 : ∀ p, f₃ p = p ↔ p = (2, 1) := by
    rintro ⟨x, y⟩
    simp only [f₃, Prod.mk.injEq]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have lin : ∀ {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ}, HasLinearPart f L →
      ∀ v, L v = f v - f 0 := fun {f L} hL v => by
    have := hL 0 v
    simp only [vadd_eq_add, add_zero] at this
    rw [this, add_sub_cancel_right]
  refine ⟨⟨⟨_, (h0 _).2 rfl, fun p => (h0 p).1⟩, fun ⟨p, hp, _⟩ => h1 p hp, ?_,
    ⟨_, (h3 _).2 rfl, fun p => (h3 p).1⟩⟩, ⟨?_, ?_, ?_, ?_⟩, h0,
    ⟨fun x => by simp, ⟨0, by simp⟩, h1, ?_⟩, ⟨h2, rfl, rfl⟩, ⟨h3, fun v => ?_⟩, fun L hL => ?_,
    fun L hL => ?_⟩
  · intro h
    simpa using h.unique ((h2 (1, 1)).2 ⟨1, rfl⟩) ((h2 (2, 2)).2 ⟨2, rfl⟩)
  · exact isAffine_iff_eq.2 ⟨2, 0, 0, 3, 1, -4, fun x y => by ext <;> simp [f₀] <;> ring⟩
  · exact isAffine_iff_eq.2 ⟨1, 0, 0, 2, 1, 0, fun x y => by ext <;> simp [f₁]; ring⟩
  · exact isAffine_iff_eq.2 ⟨0, 1, 1, 0, 0, 0, fun x y => by ext <;> simp [f₂]⟩
  · exact isAffine_iff_eq.2 ⟨-1, 0, 0, -1, 4, 2, fun x y => by ext <;> simp [f₃] <;> ring⟩
  · rintro ⟨v, hv⟩
    have a := congrArg Prod.snd (hv (0, 0))
    have b := congrArg Prod.snd (hv (0, 1))
    simp [f₁] at a b
    linarith
  · ext <;> simp [f₃] <;> ring
  · rw [lin hL]; norm_num [f₁]
  · rw [lin hL]; norm_num [f₂]

/-- `plan-on-the-floor`: the only point that lies on its own place is `(4, 2)`. The map is affine. Its
linear part turns every shift by a quarter and makes it half as long, and it keeps only the shift
`0`. -/
theorem plan_on_the_floor :
    let f (p : ℝ × ℝ) : ℝ × ℝ := (5 - p.2 / 2, p.1 / 2)
    (∀ p, f p = p ↔ p = (4, 2)) ∧
    (∀ x : ℝ, x = 5 - x / 4 ↔ x = 4) ∧
    IsAffine ℝ f ∧
    ∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, HasLinearPart f L →
      (∀ x y, L (x, y) = (1 / 2 : ℝ) • (-y, x)) ∧
      (∀ v, √((L v).1 ^ 2 + (L v).2 ^ 2) = √(v.1 ^ 2 + v.2 ^ 2) / 2) ∧
      ∀ v, L v = v ↔ v = 0 := by
  intro f
  refine ⟨?_, fun x => ⟨fun h => by linarith, fun h => by linarith⟩,
    isAffine_iff_eq.2 ⟨0, -1 / 2, 1 / 2, 0, 5, 0, fun x y => by ext <;> simp [f] <;> ring⟩,
    fun L hL => ?_⟩
  · rintro ⟨x, y⟩
    simp only [f, Prod.mk.injEq]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have e : ∀ x y, L (x, y) = (1 / 2 : ℝ) • (-y, x) := fun x y => by
    have := hL 0 (x, y)
    simp only [vadd_eq_add, add_zero] at this
    rw [← add_sub_cancel_right (L (x, y)) (f 0), ← this]
    ext <;> simp [f] <;> ring
  refine ⟨e, ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [e, show √((x, y).1 ^ 2 + (x, y).2 ^ 2) / 2 = √((x ^ 2 + y ^ 2) / 2 ^ 2) by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]]
    congr 1
    simp
    ring
  · rintro ⟨x, y⟩
    rw [e]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, Prod.mk_eq_zero]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- `a-one-in-front`: the lists with finitely many entries different from `0` are `ℕ →₀ ℝ`, and `a 0`
is the first entry. The map that moves every entry one place on and puts a `1` in front exists, it is
affine, its linear part keeps only the list `0`, and it has no fixed point: all entries of a fixed
point would be `1`. The space has infinite dimension, and `v ↦ v - L v` is a linear map that sends
only `0` to `0` and does not take every value. -/
theorem a_one_in_front :
    (∃ f : (ℕ →₀ ℝ) → (ℕ →₀ ℝ), ∀ a, f a 0 = 1 ∧ ∀ n, f a (n + 1) = a n) ∧
    (∀ f : (ℕ →₀ ℝ) → (ℕ →₀ ℝ), (∀ a, f a 0 = 1 ∧ ∀ n, f a (n + 1) = a n) →
      (¬ ∃ a, f a = a) ∧ IsAffine ℝ f ∧
      (∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = a n) → ∀ n, a n = 1) ∧
      ∀ L : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ), HasLinearPart f L →
        (∀ v, L v = v ↔ v = 0) ∧
        (∀ v, (LinearMap.id - L : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)) v = 0 ↔ v = 0) ∧
        ¬ Function.Surjective (LinearMap.id - L : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ))) ∧
    ¬ FiniteDimensional ℝ (ℕ →₀ ℝ) := by
  -- moving the entries one place on
  let S : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Nat.succ
  have S0 : ∀ a, S a 0 = 0 := fun a => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have S1 : ∀ a n, S a (n + 1) = a n := fun a n =>
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective _ _
  have const : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = a n) → ∀ n, a n = 1 := by
    intro a h0 h n
    induction n with
    | zero => exact h0
    | succ n ih => rw [h, ih]
  refine ⟨⟨fun a => S a + Finsupp.single 0 1, fun a => ⟨by simp [S0], fun n => by simp [S1]⟩⟩,
    fun f hf => ?_, fun h => ?_⟩
  · have nofix : ¬ ∃ a, f a = a := by
      rintro ⟨a, ha⟩
      have h1 : ∀ n, a n = 1 := const a (by rw [← (hf a).1, ha]) fun n => by
        conv_lhs => rw [← ha]
        exact (hf a).2 n
      obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset a.support
      rw [Finsupp.notMem_support_iff, h1] at hn
      exact one_ne_zero hn
    have hS : HasLinearPart f S := by
      intro P v
      ext n
      cases n with
      | zero => simp [(hf _).1, S0]
      | succ n => simp [(hf _).2, S1]
    refine ⟨nofix, ⟨S, hS⟩, const, fun L hL => ?_⟩
    rw [show L = S from linear_unique hL hS]
    have key : ∀ v, S v = v ↔ v = 0 := by
      refine fun v => ⟨fun h => ?_, by rintro rfl; exact map_zero _⟩
      ext n
      induction n with
      | zero => rw [← h, S0]; rfl
      | succ n ih => rw [← h, S1, ih]; rfl
    refine ⟨key, fun v => ?_, fun hs => ?_⟩
    · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, eq_comm, key]
    · obtain ⟨v, hv⟩ := hs (f 0)
      refine nofix ⟨v, ?_⟩
      have h1 := hS 0 v
      rw [vadd_eq_add, add_zero, vadd_eq_add, ← hv] at h1
      rw [h1]
      simp
  · have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ))
    exact not_finite ℕ

end Arche.Drills.Items.ThreePoints
