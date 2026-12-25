import Arche.Developments.TwoAltimeters.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
problem "As far as the road", 1 and 3.
-/

namespace Arche.Developments.TwoAltimeters.Claim6

open Set
open Arche.Lessons.First.W5Linearise.Growth (Connected)
open Arche.Developments.TwoAltimeters.Basic

/-- The claim `m6`. `Road 𝕜 U a b L` says that there is a road in `U` from `a` to `b`, made of finitely
many segments, with the length `L`. `Connected U` says that `U` is not made of two non-empty open sets
without a common point. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {U : Set V}
    (hU : IsOpen U) :
    -- the bound for a road
    (∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] (f : V → W) (D : V → V →L[𝕜] W) (M : ℝ),
      (∀ x ∈ U, HasFDerivAt f (D x) x) → (∀ x ∈ U, ‖D x‖ ≤ M) →
      ∀ (a b : V) (L : ℝ), Road 𝕜 U a b L → ‖f b - f a‖ ≤ M * L) ∧
    -- any two points of a connected open set are joined by a road
    (Connected U → ∀ a ∈ U, ∀ b ∈ U, ∃ L, Road 𝕜 U a b L) := by
  refine ⟨fun f D M hf hM a b L h => road_bound hf hM h, fun hc a ha => ?_⟩
  -- in a ball around `x` each point `y` is reached from `x` on one segment, and `x` from `y`
  have seg : ∀ (c x y : V) (r : ℝ), Metric.ball c r ⊆ U → x ∈ Metric.ball c r →
      y ∈ Metric.ball c r → ∀ t ∈ Icc (0 : ℝ) 1, x + (t : 𝕜) • (y - x) ∈ U := by
    intro c x y r hb hx hy t ht
    apply hb
    rw [mem_ball_iff_norm] at hx hy ⊢
    have e : x + (t : 𝕜) • (y - x) - c = ((1 - t : ℝ) : 𝕜) • (x - c) + (t : 𝕜) • (y - c) := by
      push_cast
      module
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ht.1,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    rcases ht.1.eq_or_lt with h | h
    · subst h; simpa using hx
    · nlinarith [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.2 ht.2), mul_lt_mul_of_pos_left hy h]
  let U₁ : Set V := {x ∈ U | ∃ L, Road 𝕜 U a x L}
  let U₂ : Set V := {x ∈ U | ¬ ∃ L, Road 𝕜 U a x L}
  have h₁ : IsOpen U₁ := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx.1
    obtain ⟨L, hL⟩ := hx.2
    exact ⟨r, hr, fun y hy => ⟨hb hy, _,
      Road.go x y L hL (seg x x y r hb (Metric.mem_ball_self hr) hy)⟩⟩
  have h₂ : IsOpen U₂ := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx.1
    exact ⟨r, hr, fun y hy => ⟨hb hy, fun ⟨L, hL⟩ => hx.2 ⟨_,
      Road.go y x L hL (seg x y x r hb hy (Metric.mem_ball_self hr))⟩⟩⟩
  have hd : Disjoint U₁ U₂ := disjoint_left.2 fun _ h h' => h'.2 h.2
  have hunion : U₁ ∪ U₂ = U := by
    ext x
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (em (∃ L, Road 𝕜 U a x L)).imp (And.intro hx) (And.intro hx)⟩
  intro b hb
  rcases hc U₁ U₂ h₁ h₂ hd hunion with h | h
  · exact absurd (show a ∈ U₁ from ⟨ha, 0, Road.stay ha⟩) (h ▸ notMem_empty a)
  · by_contra hn
    exact absurd (show b ∈ U₂ from ⟨hb, hn⟩) (h ▸ notMem_empty b)

end Arche.Developments.TwoAltimeters.Claim6
