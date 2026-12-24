import Arche.Lessons.DiscreteGeometry.Shared
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace Arche.Lessons.DiscreteGeometry.Colourful
open Finset Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The segment from `z` to `y` contains points nearer to `0` than `z` if `⟨y, z⟩ < |z|²`. -/
lemma nearer {z y : E} (h : ⟪y, z⟫ < ‖z‖ ^ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖z + t • (y - z)‖ < ‖z‖ := by
  set a := ‖z‖ ^ 2 - ⟪y, z⟫ with ha
  have ha0 : 0 < a := by linarith
  set b := ‖y - z‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have ht : 0 < min 1 (a / (b + 1)) := lt_min one_pos (by positivity)
  refine ⟨min 1 (a / (b + 1)), ht.le, min_le_left _ _, ?_⟩
  set t := min 1 (a / (b + 1))
  have hexp : ‖z + t • (y - z)‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * a + t ^ 2 * b := by
    rw [norm_add_sq_real, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm, ha]
    ring
  have htb : t * (b + 1) ≤ a := by
    have := min_le_right 1 (a / (b + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) ?_
  rw [hexp]
  nlinarith [mul_pos ht ha0]

/-- Step 1: the nearest point `z ≠ 0` of a hull of `d + 1` points lies in the hull of the points
with one index left out. -/
lemma exists_unneeded [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E + 1) (x : ι → E) {z : E}
    (hz : z ∈ convexHull ℝ (x '' Set.univ)) (hz0 : z ≠ 0)
    (hmin : ∀ c ∈ convexHull ℝ (x '' Set.univ), ‖z‖ ≤ ‖c‖) :
    ∃ i, z ∈ convexHull ℝ (x '' {j | j ≠ i}) := by
  classical
  have hge : ∀ c ∈ convexHull ℝ (x '' Set.univ), ‖z‖ ^ 2 ≤ ⟪c, z⟫ := by
    intro c hc
    by_contra hlt
    obtain ⟨t, h0, h1, hn⟩ := nearer (not_le.1 hlt)
    exact absurd (hmin _ ((convex_convexHull ℝ _).add_smul_sub_mem hz hc ⟨h0, h1⟩))
      (not_le.2 hn)
  obtain ⟨w, h0, -, h1, hw⟩ := Shared.exists_weights hz
  have hx : ∀ i, x i ∈ convexHull ℝ (x '' Set.univ) := fun i =>
    subset_convexHull ℝ _ ⟨i, trivial, rfl⟩
  -- only points of the hyperplane `⟨·, z⟩ = |z|²` occur in the combination
  have hplane : ∀ i, w i ≠ 0 → ⟪x i, z⟫ = ‖z‖ ^ 2 := by
    have hsum : ∑ i, w i * (⟪x i, z⟫ - ‖z‖ ^ 2) = 0 := by
      have : ∑ i, w i * ⟪x i, z⟫ = ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_rhs => rw [← hw, sum_inner]
        rw [hw]
        exact sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
      simp only [mul_sub, sum_sub_distrib, this, ← sum_mul, h1, one_mul, sub_self]
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (h0 i) (sub_nonneg.2 (hge _ (hx i)))).1 hsum i (mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hi
    · linarith
  have hzT : z ∈ convexHull ℝ (x '' {i | w i ≠ 0}) := by
    rw [← hw]; exact Shared.mem_hull w h0 (fun i hi => not_not.1 hi) h1
  -- Carathéodory's theorem in this hyperplane
  rw [convexHull_eq_union] at hzT
  simp only [Set.mem_iUnion, exists_prop] at hzT
  obtain ⟨t, hts, hind, hzt⟩ := hzT
  have hcard : #t ≤ finrank ℝ E := by
    have htne : t.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨z, hzt⟩
    have : Nonempty t := htne.to_subtype
    have hdim := hind.finrank_vectorSpan_add_one
    have hle : vectorSpan ℝ (Set.range ((↑) : t → E)) ≤ (ℝ ∙ z)ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      obtain ⟨i, hi, ea⟩ := hts a.2
      obtain ⟨j, hj, eb⟩ := hts b.2
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      change ⟪(a : E) - b, z⟫ = 0
      rw [← ea, ← eb, inner_sub_left, hplane i hi, hplane j hj, sub_self]
    have h2 := Submodule.finrank_mono hle
    have h3 := (ℝ ∙ z).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hz0] at h3
    rw [Fintype.card_coe] at hdim
    omega
  -- an index which is not needed
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  choose! j hj hj' using fun p (hp : p ∈ t) => hts hp
  obtain ⟨i, hi⟩ : ∃ i, i ∉ t.image j := by
    by_contra hno
    push Not at hno
    have := card_le_card (fun i _ => hno i : (univ : Finset ι) ⊆ t.image j)
    have := card_image_le (s := t) (f := j)
    rw [card_univ, hι] at *
    omega
  refine ⟨i, convexHull_mono (fun p hp => ?_) hzt⟩
  exact ⟨j p, fun e => hi (e ▸ mem_image_of_mem j hp), hj' p hp⟩

/-- The coloured theorem in a Euclidean space of any finite dimension, for colours `ι`. -/
theorem colourful [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E + 1) (S : ι → Finset E)
    (hS : ∀ i, (0 : E) ∈ convexHull ℝ (S i : Set E)) :
    ∃ x : ι → E, (∀ i, x i ∈ S i) ∧ (0 : E) ∈ convexHull ℝ (Set.range x) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hSne : ∀ i, (S i).Nonempty := fun i => by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨0, hS i⟩
  -- the nearest point of each hull
  have near : ∀ x : ι → E, ∃ z ∈ convexHull ℝ (x '' Set.univ),
      ∀ c ∈ convexHull ℝ (x '' Set.univ), ‖z‖ ≤ ‖c‖ := fun x =>
    ((Set.finite_univ.image x).isCompact_convexHull (𝕜 := ℝ)).exists_isMinOn
      ((Set.univ_nonempty.image x).convexHull) continuous_norm.continuousOn
  choose m hm hmin using near
  obtain ⟨x, hx, hbest⟩ := exists_min_image (Fintype.piFinset S) (fun x => ‖m x‖)
    (Fintype.piFinset_nonempty.2 hSne)
  rw [Fintype.mem_piFinset] at hx
  refine ⟨x, hx, ?_⟩
  rw [← Set.image_univ]
  by_cases hz0 : m x = 0
  · rw [← hz0]; exact hm x
  exfalso
  obtain ⟨i, hi⟩ := exists_unneeded hι x (hm x) hz0 (hmin x)
  -- Step 2: a better choice
  obtain ⟨y, hy, hyz⟩ : ∃ y ∈ S i, ⟪y, m x⟫ ≤ 0 := by
    by_contra hno
    push Not at hno
    have hconv : Convex ℝ {y : E | 0 < ⟪y, m x⟫} := by
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
      rcases hs.eq_or_lt with rfl | hs
      · have : t = 1 := by linarith
        subst this; simpa using hb
      · have := mul_pos hs ha
        have := mul_nonneg ht hb.le
        linarith
    have := convexHull_min (fun y hy => hno y hy) hconv (hS i)
    simp at this
  have hzpos : 0 < ‖m x‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
  obtain ⟨t, h0, h1, hn⟩ := nearer (z := m x) (y := y) (by linarith)
  have hy' : Function.update x i y ∈ Fintype.piFinset S := by
    rw [Fintype.mem_piFinset]
    intro j
    by_cases e : j = i
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact hx j
  have hzin : m x ∈ convexHull ℝ (Function.update x i y '' Set.univ) := by
    refine convexHull_mono ?_ hi
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, trivial, Function.update_of_ne hj _ _⟩
  have hyin : y ∈ convexHull ℝ (Function.update x i y '' Set.univ) :=
    subset_convexHull ℝ _ ⟨i, trivial, Function.update_self _ _ _⟩
  have := hmin _ _ ((convex_convexHull ℝ _).add_smul_sub_mem hzin hyin ⟨h0, h1⟩)
  exact absurd (hbest _ hy') (not_le.2 (this.trans_lt hn))

/-- `geo.discrete.colourful-caratheodory.proof`. If `0` lies in the hull of each of the finite sets
`S₁, …, S_{d+1}` in `ℝᵈ`, it lies in the hull of a choice of one point from each. -/
theorem colourful_caratheodory (d : ℕ) (S : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (hS : ∀ i, 0 ∈ convexHull ℝ (S i : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ x : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, x i ∈ S i) ∧ 0 ∈ convexHull ℝ (Set.range x) :=
  colourful (by simp) S hS

end Arche.Lessons.DiscreteGeometry.Colourful
