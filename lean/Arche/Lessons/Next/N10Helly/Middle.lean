import Arche.Lessons.Convex.Helly

/-! Certificate for `geo.helly.middle.proof`: a point such that every closed half-space around it
contains many points of a cloud. A closed half-space is `{v | b ≤ ⟪u, v⟫}` with `u ≠ 0`. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N10Helly.Middle
open Finset Module
open scoped RealInnerProductSpace Classical
open Arche.Lessons.Convex.Helly (Meet byRadon)

noncomputable section

section General
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- The number of the indices `i` for which `x i` is in the closed half-space `b ≤ ⟪u, v⟫`. -/
def count (x : ι → E) (u : E) (b : ℝ) : ℕ := #{i | b ≤ ⟪u, x i⟫}

/-- The hull of a group `Y` of indices. -/
def hull (x : ι → E) (Y : Finset ι) : Set E := convexHull ℝ (x '' Y)

/-- The groups with more than `d n / (d + 1)` members. -/
def large (d : ℕ) : Finset (Finset ι) := {Y | d * Fintype.card ι < (d + 1) * #Y}

/-- At most `d + 1` large groups miss less than `n` indices together, so some index is in all. -/
lemma common_index [Nonempty ι] {d : ℕ} {T : Finset (Finset ι)} (hT : T ⊆ large d)
    (card : #T ≤ d + 1) : ∃ i, ∀ Y ∈ T, i ∈ Y := by
  have n0 : 0 < Fintype.card ι := Fintype.card_pos
  -- each group misses less than `n / (d + 1)` of the indices
  have miss (Y : Finset ι) (hY : Y ∈ T) : (d + 1) * #Yᶜ + 1 ≤ Fintype.card ι := by
    have h : d * Fintype.card ι < (d + 1) * #Y := (mem_filter.1 (hT hY)).2
    have := card_add_card_compl Y
    nlinarith
  have total : #(T.biUnion fun Y => Yᶜ) < Fintype.card ι := by
    have h1 : #(T.biUnion fun Y => Yᶜ) ≤ ∑ Y ∈ T, #Yᶜ := card_biUnion_le
    have h2 : ∑ Y ∈ T, ((d + 1) * #Yᶜ + 1) ≤ #T * Fintype.card ι := by
      simpa using sum_le_card_nsmul T _ _ miss
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at h2
    have h3 : #T * Fintype.card ι ≤ (d + 1) * Fintype.card ι := Nat.mul_le_mul_right _ card
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using n0
    · have := hne.card_pos
      by_contra k
      have := Nat.mul_le_mul_left (d + 1) ((not_lt.1 k).trans h1)
      omega
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := T.biUnion fun Y => Yᶜ) (t := univ)
    (by simpa using total)
  refine ⟨i, fun Y hY => ?_⟩
  by_contra h
  exact hi (mem_biUnion.2 ⟨Y, hY, mem_compl.2 h⟩)

/-- Step 1. The hulls of all large groups have a common point. -/
lemma step1 [Nonempty ι] (x : ι → E) : ∃ c, ∀ Y ∈ large (ι := ι) (finrank ℝ E), c ∈ hull x Y := by
  have few (T : Finset (Finset ι)) (hT : T ⊆ large (finrank ℝ E)) (card : #T ≤ finrank ℝ E + 1) :
      Meet (hull x) T := by
    obtain ⟨i, hi⟩ := common_index hT card
    exact ⟨x i, fun Y hY => subset_convexHull ℝ _ ⟨i, hi Y hY, rfl⟩⟩
  rcases le_total #(large (ι := ι) (finrank ℝ E)) (finrank ℝ E + 1) with h | h
  · exact few _ Subset.rfl h
  · exact byRadon (hull x) _ h (fun Y _ => convex_convexHull ℝ _) fun T hT card => few T hT card.le

omit [FiniteDimensional ℝ E] in
/-- Step 2. This point is a middle. -/
lemma step2 {x : ι → E} {c : E} (hc : ∀ Y ∈ large (ι := ι) (finrank ℝ E), c ∈ hull x Y)
    {u : E} {b : ℝ} (hb : b ≤ ⟪u, c⟫) :
    (Fintype.card ι : ℝ) / (finrank ℝ E + 1) ≤ count x u b := by
  by_contra h
  rw [not_le, lt_div_iff₀ (by positivity)] at h
  have h : count x u b * (finrank ℝ E + 1) < Fintype.card ι := by exact_mod_cast h
  -- the other indices are a large group
  let Y : Finset ι := {i | ¬ b ≤ ⟪u, x i⟫}
  have sum : count x u b + #Y = Fintype.card ι := card_filter_add_card_filter_not _
  have hY : Y ∈ large (finrank ℝ E) := mem_filter.2 ⟨mem_univ _, by nlinarith⟩
  -- the complement of the half-space is convex, so the hull of `Y` is in it
  have sub : hull x Y ⊆ {v | ⟪u, v⟫ < b} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₛₗ ℝ u).isLinear b)
    rintro _ ⟨i, hi, rfl⟩
    exact not_le.1 (mem_filter.1 hi).2
  exact absurd (sub (hc Y hY)) (not_lt.2 hb)

/-- An affine function that is not constant is the product with a vector `u ≠ 0`, and a number. -/
lemma affine_eq (f : E →ᵃ[ℝ] ℝ) (hf : ∃ p q, f p ≠ f q) :
    ∃ u : E, u ≠ 0 ∧ ∃ r, ∀ v, f v = ⟪u, v⟫ + r := by
  let u := (InnerProductSpace.toDual ℝ E).symm f.linear.toContinuousLinearMap
  have h (v : E) : f v = ⟪u, v⟫ + f 0 := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact congrFun f.decomp v
  refine ⟨u, fun h0 => ?_, _, h⟩
  obtain ⟨p, q, hpq⟩ := hf
  exact hpq (by rw [h p, h q, h0, inner_zero_left, inner_zero_left])

/-- For a simplex `e 0, …, e d` with `d ≥ 1` and any point `c` some affine coordinate of `c` is
positive. So a closed half-space contains `c` and exactly one corner. (The bound for the coordinate
is `min (λ i) 1`: for `λ i > 1` the half-space with the bound `λ i` contains no corner.) -/
lemma one_corner {d : ℕ} (hd : 1 ≤ d) (e : AffineBasis (Fin (d + 1)) ℝ E) (c : E) :
    ∃ i, ∃ u : E, u ≠ 0 ∧ ∃ b, b ≤ ⟪u, c⟫ ∧ ∀ j, b ≤ ⟪u, e j⟫ ↔ j = i := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < e.coord i c := by
    refine exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
    simp [e.sum_coord_apply_eq_one c]
  have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨u, hu, r, h⟩ := affine_eq (e.coord i) ⟨e i, e j, by
    rw [e.coord_apply_eq, e.coord_apply_ne hj.symm]; exact one_ne_zero⟩
  refine ⟨i, u, hu, min (e.coord i c) 1 - r, ?_, fun k => ?_⟩
  · linarith [h c, min_le_left (e.coord i c) 1]
  · rw [sub_le_iff_le_add, ← h]
    constructor
    · intro k'
      by_contra hk
      rw [e.coord_apply_ne (Ne.symm hk)] at k'
      exact absurd k' (not_le.2 (lt_min hi one_pos))
    · rintro rfl
      rw [e.coord_apply_eq]
      exact min_le_right _ _

/-- Step 3. If each corner of a simplex is taken `m` times, every point `c` is in a closed half-space
that contains exactly `m` of the points. -/
lemma step3 {d : ℕ} (hd : 1 ≤ d) (e : AffineBasis (Fin (d + 1)) ℝ E) (m : ℕ) (c : E) :
    ∃ u : E, u ≠ 0 ∧ ∃ b, b ≤ ⟪u, c⟫ ∧ count (fun p : Fin (d + 1) × Fin m => e p.1) u b = m := by
  obtain ⟨i, u, hu, b, hb, h⟩ := one_corner hd e c
  refine ⟨u, hu, b, hb, ?_⟩
  have : ({p : Fin (d + 1) × Fin m | b ≤ ⟪u, e p.1⟫} : Finset _) = {i} ×ˢ univ := by
    ext p
    rw [mem_filter, mem_product, mem_singleton, h]
    simp
  rw [count, this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]

end General

/-- The first part of `geo.helly.middle`, for points with the indices in any finite set. -/
theorem exists_middle {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ c, ∀ u, u ≠ 0 → ∀ b, b ≤ ⟪u, c⟫ → (Fintype.card ι : ℝ) / (d + 1) ≤ count x u b := by
  obtain ⟨c, hc⟩ := step1 x
  exact ⟨c, fun u _ b hb => by simpa using step2 hc hb⟩

/-- `geo.helly.middle.proof`. For `n ≥ 1` points in `ℝᵈ`, `d ≥ 1`, which may be repeated, there is a
point `c` such that every closed half-space with `c` contains `x i` for at least `n / (d + 1)`
indices `i`. No number `r > 1 / (d + 1)` has this property for all `n`, and more exactly: if each
corner of a simplex is taken `m` times, every point is in a closed half-space with exactly
`m = n / (d + 1)` of the points. -/
theorem middle {d : ℕ} (hd : 1 ≤ d) :
    (∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ c, ∀ u, u ≠ 0 → ∀ b, b ≤ ⟪u, c⟫ → (n : ℝ) / (d + 1) ≤ #{i | b ≤ ⟪u, x i⟫}) ∧
    (∀ r : ℝ, 1 / ((d : ℝ) + 1) < r → ¬ ∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ c, ∀ u, u ≠ 0 → ∀ b, b ≤ ⟪u, c⟫ → r * n ≤ #{i | b ≤ ⟪u, x i⟫}) ∧
    (∀ e : Fin (d + 1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ e → ∀ (m : ℕ) c,
      ∃ u, u ≠ 0 ∧ ∃ b, b ≤ ⟪u, c⟫ ∧ #{p : Fin (d + 1) × Fin m | b ≤ ⟪u, e p.1⟫} = m) := by
  refine ⟨fun n hn x => ?_, fun r hr h => ?_, fun e he m c => ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa [count] using exists_middle x
  · -- the corners of a simplex, each taken once
    obtain ⟨e⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (d + 1)) (k := ℝ)
      (P := EuclideanSpace ℝ (Fin d)) (by simp)
    obtain ⟨c, hc⟩ := h (d + 1) (by omega) e
    obtain ⟨i, u, hu, b, hb, hi⟩ := one_corner hd e c
    have := hc u hu b hb
    simp only [hi, filter_eq', mem_univ, ite_true, card_singleton] at this
    rw [div_lt_iff₀ (by positivity)] at hr
    push_cast at this
    linarith
  · exact step3 hd ⟨e, he, he.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩ m c

end

end Arche.Lessons.Next.N10Helly.Middle
