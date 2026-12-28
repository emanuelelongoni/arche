import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Payments
noncomputable section

open Set

def line (S : ℝ → ℝ → ℝ) (q p : ℝ) := p * S q 1 + (1-p) * S q 0

def honest (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, p ≠ q → line S q p < line S p p

theorem tangents :
    (∀ G D : ℝ → ℝ, StrictConvexOn ℝ (Icc 0 1) G →
      (∀ q ∈ Icc (0:ℝ) 1, HasDerivWithinAt G (D q) (Icc 0 1) q) →
      honest (fun q x => G q + D q * (x-q))) ∧
    (∀ S, honest S → let G := fun p => line S p p
      ∀ q ∈ Icc (0:ℝ) 1, line S q q = G q ∧
        (∀ p, line S q p = (S q 1 - S q 0) * p + S q 0) ∧
        ∀ p ∈ Icc (0:ℝ) 1, p ≠ q → line S q p < G p) := by
  constructor
  · intro G D convex hd p hp q hq hne
    unfold line
    rcases lt_or_gt_of_ne hne with lt | gt
    · have h := convex.slope_lt_of_hasDerivWithinAt hp hq lt (hd q hq)
      rw [slope_def_field] at h
      linarith only [(div_lt_iff₀ (sub_pos.mpr lt)).mp h]
    · have h := convex.lt_slope_of_hasDerivWithinAt hq hp gt (hd q hq)
      rw [slope_def_field] at h
      linarith only [(lt_div_iff₀ (sub_pos.mpr gt)).mp h]
  · intro S h G q hq
    exact ⟨rfl, fun p => by unfold line; ring, fun p hp => h p hp q hq⟩

theorem umbrella (q x : ℝ) (_hq : q ∈ Icc (0:ℝ) 1) (hx : x = 0 ∨ x = 1) :
    (∫ c in (0:ℝ)..q, c) + (1-q)*x = 1/2*(x-q)^2 + 1/2*x := by
  rw [integral_id]
  rcases hx with rfl | rfl <;> ring

open Finset

theorem murphy {n : ℕ} (q x : Fin n → ℝ) (_hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    let B := fun a => univ.filter (fun i => q i = a)
    let N := fun a => ((B a).card : ℝ)
    let r := fun a => (∑ i ∈ B a, x i) / N a
    ∑ i, (x i - q i)^2 = (∑ a ∈ univ.image q, N a * (a - r a)^2) +
      ∑ a ∈ univ.image q, N a * r a * (1-r a) := by
  intro B N r
  rw [← sum_fiberwise_of_maps_to (fun i => mem_image_of_mem q) (fun i => (x i - q i)^2),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨j,hj,hja⟩ := mem_image.mp ha
  have hn : N a ≠ 0 := by
    have h : 0 < (B a).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj,hja⟩⟩
    unfold N
    positivity
  calc
    _ = ∑ i ∈ B a, (x i * (1 - 2*a) + a^2) := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
      rcases hx i with h|h <;> rw [h] <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      change (∑ i ∈ B a, x i) * _ + N a * _ = _
      unfold r
      field_simp
      ring

end
end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Payments
