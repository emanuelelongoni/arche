import Arche.Lessons.Extremal.Removal
import Arche.Lessons.Extremal.Shared
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval

/-!
# Corners in dense sets

The horizontal, vertical and slanted lines of a square grid are the vertices of a graph. Each point
of the set gives a triangle, and without a corner there are no other triangles.
-/

open Finset

namespace Arche.Lessons.Extremal.Corners

/-- The set contains `(x, y)`, `(x + h, y)` and `(x, y + h)` for an integer `h ≠ 0`. -/
def HasCorner (A : Finset (ℤ × ℤ)) : Prop :=
  ∃ x y h : ℤ, h ≠ 0 ∧ (x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A

/-- The vertical lines `X = x`, the horizontal lines `Y = y` and the slanted lines
`X + Y = z`. -/
abbrev Line (N : ℕ) : Type :=
  Icc (1 : ℤ) N ⊕ Icc (1 : ℤ) N ⊕ Icc (2 : ℤ) (2 * N)

variable {N : ℕ} (A : Finset (ℤ × ℤ))

/-- The point of intersection of two lines of different kinds belongs to `A`. -/
def meet : Line N → Line N → Prop
  | .inl x, .inr (.inl y) => ((x : ℤ), (y : ℤ)) ∈ A
  | .inl x, .inr (.inr z) => ((x : ℤ), (z : ℤ) - x) ∈ A
  | .inr (.inl y), .inr (.inr z) => ((z : ℤ) - y, (y : ℤ)) ∈ A
  | _, _ => False

/-- The graph of the lines. -/
def lineGraph (N : ℕ) : SimpleGraph (Line N) := SimpleGraph.fromRel (meet A)

lemma card_line (hN : 1 ≤ N) : Fintype.card (Line N) = 4 * N - 1 := by
  simp only [Fintype.card_sum, Fintype.card_coe, Int.card_Icc]
  omega

/-- The three lines through a point of the square. -/
def through (hA : A ⊆ Icc (1 : ℤ) N ×ˢ Icc (1 : ℤ) N) (p : A) : Finset (Line N) :=
  have h := mem_product.mp (hA p.2)
  {.inl ⟨p.1.1, h.1⟩, .inr (.inl ⟨p.1.2, h.2⟩), .inr (.inr ⟨p.1.1 + p.1.2, by
    have h1 := mem_Icc.mp h.1
    have h2 := mem_Icc.mp h.2
    rw [mem_Icc]; omega⟩)}

variable {A}

lemma through_isNClique (hA : A ⊆ Icc (1 : ℤ) N ×ˢ Icc (1 : ℤ) N) (p : A) :
    (lineGraph A N).IsNClique 3 (through A hA p) := by
  rw [through, SimpleGraph.is3Clique_triple_iff]
  simp [lineGraph, SimpleGraph.fromRel_adj, meet]

/-- Two lines of different kinds determine the point. -/
lemma through_disjoint (hA : A ⊆ Icc (1 : ℤ) N ×ˢ Icc (1 : ℤ) N) (p q : A) (a b : Line N)
    (hab : a ≠ b) (ha : a ∈ through A hA p) (hb : b ∈ through A hA p) (ha' : a ∈ through A hA q)
    (hb' : b ∈ through A hA q) : p = q := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨x', y'⟩, hq⟩ := q
  simp only [through, mem_insert, mem_singleton] at ha hb ha' hb'
  suffices x = x' ∧ y = y' by simp [this.1, this.2]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp at hab ha' hb' ⊢ <;> omega

/-- Step 1: without a corner every triangle consists of the three lines through a point of `A`. -/
lemma triangle_through (hA : A ⊆ Icc (1 : ℤ) N ×ˢ Icc (1 : ℤ) N) (hc : ¬ HasCorner A)
    {t : Finset (Line N)} (ht : (lineGraph A N).IsNClique 3 t) : ∃ p : A, through A hA p = t := by
  have key : ∀ x y z, meet A (.inl x : Line N) (.inr (.inl y)) →
      meet A (.inl x : Line N) (.inr (.inr z)) → meet A (.inr (.inl y) : Line N) (.inr (.inr z)) →
      ∃ p : A, through A hA p = {.inl x, .inr (.inl y), .inr (.inr z)} := by
    intro x y z h1 h2 h3
    simp only [meet] at h1 h2 h3
    have h0 : (z : ℤ) - x - y = 0 := by
      by_contra h
      refine hc ⟨x, y, z - x - y, h, h1, ?_, ?_⟩
      · convert h3 using 2; ring
      · convert h2 using 2; ring
    refine ⟨⟨(x, y), h1⟩, ?_⟩
    have hz : z = ⟨x + y, by have := z.2; rwa [show (x : ℤ) + y = z by omega]⟩ :=
      Subtype.ext (by simp only; omega)
    rw [hz]
    rfl
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  simp only [lineGraph, SimpleGraph.fromRel_adj] at hab hac hbc
  replace hab := hab.2
  replace hac := hac.2
  replace hbc := hbc.2
  rcases a with x | y | z <;> rcases b with x' | y' | z' <;> rcases c with x'' | y'' | z'' <;>
    simp only [meet, or_false, false_or, or_self] at hab hac hbc
  · exact key _ _ _ hab hac hbc
  · obtain ⟨p, hp⟩ := key _ _ _ hac hab hbc
    exact ⟨p, by rw [hp]; ext; simp; tauto⟩
  · obtain ⟨p, hp⟩ := key _ _ _ hab hbc hac
    exact ⟨p, by rw [hp]; ext; simp; tauto⟩
  · obtain ⟨p, hp⟩ := key _ _ _ hac hbc hab
    exact ⟨p, by rw [hp]; ext; simp; tauto⟩
  · obtain ⟨p, hp⟩ := key _ _ _ hbc hab hac
    exact ⟨p, by rw [hp]; ext; simp; tauto⟩
  · obtain ⟨p, hp⟩ := key _ _ _ hbc hac hab
    exact ⟨p, by rw [hp]; ext; simp; tauto⟩

/-- Certifies `comb.extremal.corners.proof`: for each `δ > 0` and all large `N` every subset of
`{1, …, N}²` with at least `δ N²` elements contains a corner. -/
theorem corners (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset (ℤ × ℤ),
    A ⊆ Icc (1 : ℤ) N ×ˢ Icc (1 : ℤ) N → δ * (N : ℝ) ^ 2 ≤ #A →
      ∃ x y h : ℤ, h ≠ 0 ∧ (x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A := by
  classical
  obtain ⟨δ', hδ', hrem⟩ := Removal.removal.{0} (δ / 32) (by positivity)
  refine ⟨max 1 ⌈1 / δ'⌉₊, fun N hN A hA hd => ?_⟩
  by_contra hc
  change ¬ HasCorner A at hc
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 1 / δ' ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn : (Fintype.card (Line N) : ℝ) = 4 * N - 1 := by
    rw [card_line hN1, Nat.cast_sub (by omega)]; push_cast; ring
  -- Step 2: the graph has at most `N²` triangles
  have hT : #((lineGraph A N).cliqueFinset 3) ≤ #A := by
    calc _ ≤ #((univ : Finset A).image (through A hA)) := card_le_card fun t ht => by
          obtain ⟨p, hp⟩ := triangle_through hA hc (SimpleGraph.mem_cliqueFinset_iff.mp ht)
          exact mem_image.mpr ⟨p, mem_univ _, hp⟩
      _ ≤ _ := card_image_le.trans (by simp)
  have hAN : #A ≤ N ^ 2 := by
    have := card_le_card hA
    simpa [sq] using this
  have hfew : (#((lineGraph A N).cliqueFinset 3) : ℝ) ≤
      δ' * (Fintype.card (Line N) : ℝ) ^ 3 := by
    have h1 : (#((lineGraph A N).cliqueFinset 3) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast hT.trans hAN
    have h2 : 1 ≤ δ' * N := by rwa [div_le_iff₀' hδ'] at hN2
    calc _ ≤ (N : ℝ) ^ 2 := h1
      _ ≤ (δ' * N) * (N : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) h2
      _ = δ' * (N : ℝ) ^ 3 := by ring
      _ ≤ _ := by
        rw [hn]
        gcongr
        linarith
  obtain ⟨S, _, hS, hfree⟩ := hrem (Line N) (lineGraph A N) hfew
  -- the triangles through the points of `A` have no common edges
  have hAS : #A ≤ #S := by
    have := Shared.card_le_of_edge_disjoint S hfree (univ : Finset A) (through A hA)
      (fun p _ => through_isNClique hA p)
      (fun p _ q _ a b hab h1 h2 h3 h4 => through_disjoint hA p q a b hab h1 h2 h3 h4)
    simpa using this
  have hAS' : (#A : ℝ) ≤ #S := by exact_mod_cast hAS
  have hlt : δ / 32 * (Fintype.card (Line N) : ℝ) ^ 2 < δ / 2 * (N : ℝ) ^ 2 := by
    rw [hn]
    have : (4 * (N : ℝ) - 1) ^ 2 < 16 * (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have : 0 < δ * (N : ℝ) ^ 2 := by positivity
  linarith

end Arche.Lessons.Extremal.Corners
