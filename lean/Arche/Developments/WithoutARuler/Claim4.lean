import Arche.Lessons.First.G1Affine.Trapezium

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.affine.thales.without-a-ruler`, stated in the section "Move
the stick".

`AffineMap.homothety O t` is the affine map `P ↦ O + t (P - O)`. Two lines are parallel if they have
the same direction, so that a line is parallel to itself.
-/

namespace Arche.Developments.WithoutARuler.Claim4

open AffineSubspace
open AffineMap (homothety homothety_apply homothety_apply_same homothety_linear)
open Lessons.First.G1Affine.Thales (IsLine isLine_line mem_line)
open Lessons.First.G1Affine.Trapezium (common_unique)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem homothety_vsub (O P Q : X) (t : K) :
    (homothety O t Q -ᵥ homothety O t P : V) = t • (Q -ᵥ P) := by
  rw [← AffineMap.linear_apply_vsub, homothety_linear]
  rfl

theorem homothety_injective (O : X) {t : K} (ht : t ≠ 0) :
    Function.Injective (homothety O t : X → X) := by
  intro P Q h
  have h1 := homothety_vsub O Q P t
  rw [h, vsub_self] at h1
  exact vsub_eq_zero_iff_eq.1 ((smul_eq_zero.1 h1.symm).resolve_left ht)

theorem homothety_surjective (O : X) {t : K} (ht : t ≠ 0) :
    Function.Surjective (homothety O t : X → X) := fun Q =>
  ⟨t⁻¹ • (Q -ᵥ O) +ᵥ O, by rw [homothety_apply, vadd_vsub, smul_inv_smul₀ ht, vsub_vadd]⟩

/-- A flat is sent to one with the same direction. -/
theorem direction_map (O : X) {t : K} (ht : t ≠ 0) (l : AffineSubspace K X) :
    (l.map (homothety O t)).direction = l.direction := by
  rw [map_direction, homothety_linear, Submodule.map_smul _ _ _ ht, Submodule.map_id]

theorem isLine_map (O : X) {t : K} (ht : t ≠ 0) {l : AffineSubspace K X} (hl : IsLine l) :
    IsLine (l.map (homothety O t)) :=
  ⟨hl.1.image _, by rw [direction_map O ht]; exact hl.2⟩

theorem map_eq_self {O : X} {t : K} (ht : t ≠ 0) {l : AffineSubspace K X} (hO : O ∈ l) :
    l.map (homothety O t) = l :=
  ext_of_direction_eq (direction_map O ht l) ⟨O, ⟨O, hO, homothety_apply_same O t⟩, hO⟩

/-- The map sends the line `AA'` to the parallel through `B` and the line `OA'` to itself, and so it
sends `A'` to the common point `B'` of the two images. -/
theorem image_top {O A A' B B' : X} {t : K} (ht : t ≠ 0) (h : ¬ Collinear K {O, A, A'})
    (hB : B = t • (A -ᵥ O) +ᵥ O) (hB' : B' ∈ line[K, O, A'])
    (hp : (line[K, B, B']).direction = (line[K, A, A']).direction) : B' = homothety O t A' := by
  have hA : A ∉ line[K, O, A'] := fun h0 => h (by
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair h0)
  have hOA' : O ≠ A' := by
    rintro rfl
    exact h (by simpa [Set.pair_comm] using collinear_pair K O A)
  have hAA' : A ≠ A' := by
    rintro rfl
    exact hA (right_mem_affineSpan_pair K O A)
  have hBh : homothety O t A = B := by rw [homothety_apply, hB]
  have m1 : B ∈ (line[K, A, A']).map (homothety O t) :=
    ⟨A, left_mem_affineSpan_pair K A A', hBh⟩
  have m2 : B' ∈ (line[K, A, A']).map (homothety O t) := by
    rw [← vsub_right_mem_direction_iff_mem m1, direction_map O ht, ← hp]
    exact vsub_mem_direction (right_mem_affineSpan_pair K B B') (left_mem_affineSpan_pair K B B')
  have m3 : homothety O t A' ∈ (line[K, A, A']).map (homothety O t) :=
    ⟨A', right_mem_affineSpan_pair K A A', rfl⟩
  have m4 : homothety O t A' ∈ line[K, O, A'] := by
    rw [← map_eq_self ht (left_mem_affineSpan_pair K O A')]
    exact ⟨A', right_mem_affineSpan_pair K O A', rfl⟩
  refine common_unique (isLine_map O ht (isLine_line hAA')) (isLine_line hOA') ?_ m2 hB' m3 m4
  -- otherwise the image of `A`, and so `A`, would be on the line `OA'`
  intro e
  have h1 : homothety O t A ∈ (line[K, O, A']).map (homothety O t) := by
    rw [map_eq_self ht (left_mem_affineSpan_pair K O A'), ← e, hBh]
    exact m1
  obtain ⟨P, hP, hPA⟩ := h1
  exact hA (homothety_injective O ht hPA ▸ hP)

end

/-- The claim `m4`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (O : X)
    (t : K) :
    -- the affine map `h(P) = O + t (P - O)`, with the linear part `v ↦ tv`
    (∀ P : X, homothety O t P = t • (P -ᵥ O) +ᵥ O) ∧
    (∀ (P : X) (v : V), homothety O t (v +ᵥ P) = t • v +ᵥ homothety O t P) ∧
    (t ≠ 0 →
      Function.Bijective (homothety O t : X → X) ∧
      -- every line goes to a parallel one, and a line through `O` to itself
      (∀ l : AffineSubspace K X, IsLine l → IsLine (l.map (homothety O t)) ∧
        (l.map (homothety O t)).direction = l.direction ∧
        (O ∈ l → l.map (homothety O t) = l)) ∧
      ∀ A A' B B' : X, ¬ Collinear K {O, A, A'} → B = t • (A -ᵥ O) +ᵥ O →
        -- the top of the stick goes to the top of the tree
        (B' ∈ line[K, O, A'] → (line[K, B, B']).direction = (line[K, A, A']).direction →
          B' = homothety O t A' ∧ B' -ᵥ B = t • (A' -ᵥ A : V)) ∧
        -- the converse
        (B' = homothety O t A' → B ≠ B' ∧
          (line[K, B, B']).direction = (line[K, A, A']).direction)) := by
  refine ⟨homothety_apply O t, fun P v => ?_, fun ht =>
    ⟨⟨homothety_injective O ht, homothety_surjective O ht⟩,
      fun l hl => ⟨isLine_map O ht hl, direction_map O ht l, map_eq_self ht⟩, ?_⟩⟩
  · rw [AffineMap.map_vadd, homothety_linear]
    rfl
  · intro A A' B B' h hB
    have hBh : B = homothety O t A := by rw [homothety_apply, hB]
    refine ⟨fun h1 h2 => ?_, ?_⟩
    · have h3 := image_top ht h hB h1 h2
      exact ⟨h3, by rw [h3, hBh, homothety_vsub]⟩
    · rintro rfl
      refine ⟨fun e => ?_, ?_⟩
      · rw [hBh] at e
        have e1 : A = A' := homothety_injective O ht e
        exact h (by simpa [e1] using collinear_pair K O A')
      · rw [← direction_map O ht (line[K, A, A']), map_span, Set.image_pair, ← hBh]

end Arche.Developments.WithoutARuler.Claim4
