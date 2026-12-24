import Arche.Lessons.Extremal.Corners

/-!
# Roth's theorem from corners

A set of numbers becomes a union of slanted lines in a square, and a corner in this union gives
three numbers in progression.
-/

open Finset

namespace Arche.Lessons.Extremal.RothCorners

/-- The set of all `(x, y) ∈ {1, …, 2N}²` with `x - y ∈ A`. -/
def plane (N : ℕ) (A : Finset ℕ) : Finset (ℤ × ℤ) :=
  {q ∈ Icc (1 : ℤ) (2 * N : ℕ) ×ˢ Icc (1 : ℤ) (2 * N : ℕ) | ∃ a ∈ A, (a : ℤ) = q.1 - q.2}

/-- For each `a ∈ A` there are at least `N` pairs with `x - y = a`. -/
lemma card_plane {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) : #A * N ≤ #(plane N A) := by
  have h : #(A ×ˢ Icc 1 N) = #A * N := by simp
  rw [← h]
  refine card_le_card_of_injOn (fun q => ((q.1 : ℤ) + q.2, (q.2 : ℤ))) ?_ ?_
  · rintro ⟨a, t⟩ hq
    obtain ⟨ha, ht⟩ := mem_product.mp (mem_coe.mp hq)
    have h1 := mem_Icc.mp (hA ha)
    have h2 := mem_Icc.mp ht
    simp only at h1 h2 ha
    simp only [plane, coe_filter, mem_product, mem_Icc]
    exact ⟨by push_cast; omega, a, ha, by ring⟩
  · rintro ⟨a, t⟩ _ ⟨a', t'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega

/-- Step 1: `|B| ≥ (δ/4) (2N)²`. -/
lemma step_one {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) {δ : ℝ} (h : δ * N ≤ #A) :
    δ / 4 * ((2 * N : ℕ) : ℝ) ^ 2 ≤ #(plane N A) := by
  have hc : (#A : ℝ) * N ≤ #(plane N A) := by exact_mod_cast card_plane hA
  calc δ / 4 * ((2 * N : ℕ) : ℝ) ^ 2 = δ * N * N := by push_cast; ring
    _ ≤ #A * N := by gcongr
    _ ≤ _ := hc

/-- Certifies `nt.additive.roth.proof-by-corners`: for each `δ > 0` and all large `N` every subset
of `{1, …, N}` with at least `δ N` elements contains `x`, `x + d`, `x + 2d` with `d ≥ 1`. -/
theorem roth (δ : ℝ) (hδ : 0 < δ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    δ * N ≤ #A → ∃ x d : ℕ, 1 ≤ d ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2 * d ∈ A := by
  obtain ⟨N₀, h⟩ := Corners.corners (δ / 4) (by positivity)
  refine ⟨N₀, fun N hN A hA hd => ?_⟩
  -- Step 2: a corner gives `a - h`, `a`, `a + h`
  obtain ⟨x, y, k, hk, h1, h2, h3⟩ := h (2 * N) (by omega) (plane N A)
    (filter_subset _ _) (step_one hA hd)
  obtain ⟨a, ha, ea⟩ := (mem_filter.mp h1).2
  obtain ⟨b, hb, eb⟩ := (mem_filter.mp h2).2
  obtain ⟨c, hc, ec⟩ := (mem_filter.mp h3).2
  simp only at ea eb ec
  rcases lt_or_gt_of_ne hk with h | h
  · refine ⟨b, k.natAbs, by omega, hb, ?_, ?_⟩
    · rwa [show b + k.natAbs = a by omega]
    · rwa [show b + 2 * k.natAbs = c by omega]
  · refine ⟨c, k.natAbs, by omega, hc, ?_, ?_⟩
    · rwa [show c + k.natAbs = a by omega]
    · rwa [show c + 2 * k.natAbs = b by omega]

end Arche.Lessons.Extremal.RothCorners
