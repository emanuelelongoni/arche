import Arche.Lessons.First.G1Infinity.Convex

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.between.hull.the-dog-is-home`, the last paragraph of
"Between many": photographs of segments.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`. With its points at
infinity it is `ℙ K (K × V)`, height first: `hat K O P` is the point `K (1, P - O)` that belongs to
the point `P` of `X`, for a chosen origin `O`, and `infinity K V` is the set of the points
`K (0, v)`.
`projMap T` is the projective map of the linear bijection `T`, and `height T O P` is the height `h'`
of `T (1, P - O)`. All this is from the certificate of `x.geo.infinity.convex`.
-/

namespace Arche.Developments.TheDogIsHome.Claim7

open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.Convex hiding segment

/-- The segment `[P, Q]` of the certificate of `x.geo.infinity.convex`: the points `P + t (Q - P)`
with `0 ≤ t ≤ 1`. -/
local notation "segment" => Arche.Lessons.First.G1Infinity.Convex.segment

section
variable {K V V' X Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V X] [AddCommGroup V'] [Module K V'] [AddTorsor V' Y]

/-- A segment is convex. -/
theorem isConvex_segment (P Q : X) : IsConvex K (segment K P Q) := by
  rintro _ ⟨a, ha0, ha1, rfl⟩ _ ⟨b, hb0, hb1, rfl⟩ _ ⟨t, ht0, ht1, rfl⟩
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht1
  refine ⟨(1 - t) * a + t * b, add_nonneg (mul_nonneg h1 ha0) (mul_nonneg ht0 hb0), ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ha1 h1, mul_le_mul_of_nonneg_left hb1 ht0]
  · rw [vadd_vsub_vadd_cancel_right, vadd_vadd]
    congr 1
    module

theorem left_mem (P Q : X) : P ∈ segment K P Q := ⟨0, le_rfl, zero_le_one, by simp⟩

theorem right_mem (P Q : X) : Q ∈ segment K P Q := ⟨1, zero_le_one, le_rfl, by simp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The height `h'` is an affine function of the point. -/
theorem height_affine (T : (K × V) ≃ₗ[K] (K × V')) (O : X) :
    ∃ f : X →ᵃ[K] K, ∀ P, f P = height T O P := by
  refine ⟨{ toFun := height T O
            linear := LinearMap.fst K K V' ∘ₗ T.toLinearMap ∘ₗ LinearMap.inr K K V
            map_vadd' := fun P v => ?_ }, fun _ => rfl⟩
  have h : lift K O (v +ᵥ P) = ((0 : K), v) + lift K O P := by
    ext <;> simp [lift, vadd_vsub_assoc]
  simp [height, h]

end

/-- On the line there is only one point at infinity, the image of 0 under `x ↦ 1 / x`. -/
theorem infinity_line (K : Type*) [Field K] :
    infinity K K = {projMap (swap K) (hat K (0 : K) (0 : K))} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨v, ?_⟩
    ext <;> simp [lift, swap]
  · rintro rfl
    exact swap_zero K

/-- The claim `m7`. The claim is about the real numbers; the first part is stated for every ordered
field `K`. -/
theorem certificate :
    (∀ (K V V' X Y : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [AddCommGroup V] [Module K V] [AddTorsor V X] [AddCommGroup V'] [Module K V']
      [AddTorsor V' Y] (T : (K × V) ≃ₗ[K] (K × V')) (O : X) (O' : Y),
      -- `h'` is an affine function, and its zeros are the points that are sent to infinity
      (∃ f : X →ᵃ[K] K, ∀ P, f P = height T O P) ∧
      (∀ P : X, projMap T (hat K O P) ∈ infinity K V' ↔ height T O P = 0) ∧
      ∀ P Q : X,
        -- if `h'` has no zero on `[P, Q]`, the images of `P` and `Q` are points `P'`, `Q'` of `Y`,
        -- and the image of `[P, Q]` is `[P', Q']`
        ((∀ R ∈ segment K P Q, height T O R ≠ 0) →
          ∃ P' Q' : Y, projMap T (hat K O P) = hat K O' P' ∧ projMap T (hat K O Q) = hat K O' Q' ∧
            projMap T '' (hat K O '' segment K P Q) = hat K O' '' segment K P' Q') ∧
        -- if it has a zero there, the image is not a segment of `Y`
        ((∃ R ∈ segment K P Q, height T O R = 0) →
          ∀ P' Q' : Y, projMap T '' (hat K O '' segment K P Q) ≠ hat K O' '' segment K P' Q')) ∧
    -- the example: a linear bijection of `ℝ × ℝ` whose map is `x ↦ 1 / x` for `x ≠ 0`, and which
    -- sends 0 to the one point `p` at infinity and `p` to 0
    ∃ (T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (p : ℙ ℝ (ℝ × ℝ)), infinity ℝ ℝ = {p} ∧
      (∀ x : ℝ, x ≠ 0 → projMap T (hat ℝ (0 : ℝ) x) = hat ℝ (0 : ℝ) (1 / x)) ∧
      projMap T (hat ℝ (0 : ℝ) (0 : ℝ)) = p ∧ projMap T p = hat ℝ (0 : ℝ) (0 : ℝ) ∧
      (∀ x : ℝ, x ∈ segment ℝ (-1 : ℝ) 1 ↔ -1 ≤ x ∧ x ≤ 1) ∧
      projMap T '' (hat ℝ (0 : ℝ) '' segment ℝ (-1 : ℝ) 1) =
        hat ℝ (0 : ℝ) '' {y : ℝ | 1 ≤ |y|} ∪ {p} := by
  refine ⟨?_, swap ℝ, projMap (swap ℝ) (hat ℝ (0 : ℝ) (0 : ℝ)), infinity_line ℝ,
    fun x hx => by rw [swap_point ℝ hx, one_div], rfl, ?_, mem_segment ℝ, ?_⟩
  · intro K V V' X Y _ _ _ _ _ _ _ _ _ T O O'
    refine ⟨height_affine T O, sent_to_infinity T O, fun P Q => ⟨fun h => ?_, ?_⟩⟩
    · have hinf : ∀ R ∈ segment K P Q, projMap T (hat K O R) ∉ infinity K V' := fun R hR h0 =>
        h R hR ((sent_to_infinity T O R).1 h0)
      have hP := image_point T O P O' (h P (left_mem P Q))
      have hQ := image_point T O Q O' (h Q (right_mem P Q))
      exact ⟨_, _, hP, hQ, image_segment T O O' (isConvex_segment P Q) hinf (left_mem P Q)
        (right_mem P Q) hP hQ⟩
    · rintro ⟨R, hR, h0⟩ P' Q' h
      have h1 : projMap T (hat K O R) ∈ hat K O' '' segment K P' Q' := h ▸ ⟨_, ⟨R, hR, rfl⟩, rfl⟩
      obtain ⟨S, -, hS⟩ := h1
      have h2 := (sent_to_infinity T O R).2 h0
      rw [← hS] at h2
      exact one_ne_zero (α := K) ((mk_mem_infinity (lift_ne_zero (K := K) O' S)).1 h2)
  · refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
    ext <;> simp [lift, swap]
  · obtain ⟨-, -, -, -, h⟩ := part_b ℝ
    have h0 : (0 : ℝ) ∈ segment ℝ (-1 : ℝ) 1 := (mem_segment ℝ 0).2 (by norm_num)
    have h1 : {y : ℝ | 1 ≤ |y|} = {y | y ≤ -1 ∨ 1 ≤ y} := by
      ext y
      simp [le_abs']
    rw [h1, ← h, ← Set.image_singleton (f := projMap (swap ℝ)),
      ← Set.image_singleton (f := hat ℝ (0 : ℝ)), ← Set.image_union, ← Set.image_union,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 h0)]

end Arche.Developments.TheDogIsHome.Claim7
