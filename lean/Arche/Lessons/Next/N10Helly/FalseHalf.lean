import Arche.Lessons.Next.N10Helly.Middle
import Arche.Lessons.Next.N10Helly.SharedB

/-! Certificate for `geo.helly.false-half.witness`: the corners of a triangle, and the medians of the
two coordinates. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N10Helly.FalseHalf
open Finset
open scoped RealInnerProductSpace Classical
open SharedB

/-- `m` is a median of the numbers `x i`: at least half of them are `≤ m`, and at least half are
`≥ m`. -/
def IsMedian {ι : Type*} [Fintype ι] (x : ι → ℝ) (m : ℝ) : Prop :=
  Fintype.card ι ≤ 2 * #{i | x i ≤ m} ∧ Fintype.card ι ≤ 2 * #{i | m ≤ x i}

/-- Each finite family of numbers has a median. -/
lemma exists_median {ι : Type*} [Fintype ι] (x : ι → ℝ) : ∃ m, IsMedian x m := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp [IsMedian]⟩
  -- the greatest value `x i` with at least half of the numbers above it or equal to it
  let S : Finset ι := {i | Fintype.card ι ≤ 2 * #{j | x i ≤ x j}}
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Finite.exists_min x
    refine ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [filter_true_of_mem fun j _ => hi j, card_univ]; omega
  obtain ⟨i, hi, max⟩ := S.exists_max_image x hS
  refine ⟨x i, ?_, (mem_filter.1 hi).2⟩
  have sum : #{j | x j ≤ x i} + #{j | ¬ x j ≤ x i} = Fintype.card ι :=
    card_filter_add_card_filter_not _
  rcases (univ.filter fun j => ¬ x j ≤ x i).eq_empty_or_nonempty with h | h
  · rw [h, card_empty] at sum; omega
  · obtain ⟨k, hk, least⟩ := exists_min_image _ x h
    have hk' : k ∉ S := fun hS => (mem_filter.1 hk).2 (max k hS)
    have few : 2 * #{j | x k ≤ x j} < Fintype.card ι := by
      by_contra q
      exact hk' (mem_filter.2 ⟨mem_univ _, not_lt.1 q⟩)
    have : #{j | ¬ x j ≤ x i} ≤ #{j | x k ≤ x j} :=
      card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, least j hj⟩
    omega

/-- The indices of the second example: `50`, `50` and one point. -/
abbrev Index := Fin 50 ⊕ Fin 50 ⊕ Unit

/-- In the second example the points are close to `(-1, 2)`, close to `(2, -1)`, and `(0, 0)`. -/
structure Example (x : Index → Plane) : Prop where
  first (i : Fin 50) : |x (.inl i) 0 + 1| < 1 / 4 ∧ |x (.inl i) 1 - 2| < 1 / 4
  second (i : Fin 50) : |x (.inr (.inl i)) 0 - 2| < 1 / 4 ∧ |x (.inr (.inl i)) 1 + 1| < 1 / 4
  third : x (.inr (.inr ())) = 0

/-- If `50` numbers are negative, `50` positive and one is `0`, the only median is `0`. -/
lemma median_zero {x : Index → ℝ} {m : ℝ} (h : IsMedian x m)
    (sg : ((∀ i, x (.inl i) < 0) ∧ ∀ i, 0 < x (.inr (.inl i))) ∨
      ((∀ i, 0 < x (.inl i)) ∧ ∀ i, x (.inr (.inl i)) < 0)) (h0 : x (.inr (.inr ())) = 0) :
    m = 0 := by
  have card : Fintype.card Index = 101 := by simp [Index]
  obtain ⟨a, b⟩ := h
  rw [card] at a b
  have c1 : #(univ.image (Sum.inl : Fin 50 → Index)) ≤ 50 := card_image_le.trans (by simp)
  have c2 : #(univ.image (Sum.inr ∘ Sum.inl : Fin 50 → Index)) ≤ 50 := card_image_le.trans (by simp)
  have bad {s t : Finset Index} (hs : 101 ≤ 2 * #s) (hst : s ⊆ t) (ht : #t ≤ 50) : False := by
    have := card_le_card hst
    omega
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exfalso
    rcases sg with ⟨p, q⟩ | ⟨p, q⟩
    · refine bad a (fun i hi => ?_) c1
      have hi := (mem_filter.1 hi).2
      rcases i with i | i | i
      · simp
      · linarith [q i]
      · linarith
    · refine bad a (fun i hi => ?_) c2
      have hi := (mem_filter.1 hi).2
      rcases i with i | i | i
      · linarith [p i]
      · simp
      · linarith
  · exact hm
  · exfalso
    rcases sg with ⟨p, q⟩ | ⟨p, q⟩
    · refine bad b (fun i hi => ?_) c2
      have hi := (mem_filter.1 hi).2
      rcases i with i | i | i
      · linarith [p i]
      · simp
      · linarith
    · refine bad b (fun i hi => ?_) c1
      have hi := (mem_filter.1 hi).2
      rcases i with i | i | i
      · simp
      · linarith [q i]
      · linarith

/-- The triangle with the corners `(0, 0)`, `(1, 0)`, `(0, 1)`, or any other: every point `c` is in a
closed half-plane that contains only one corner. -/
lemma triangle {t : Fin 3 → Plane} (ht : AffineIndependent ℝ t) (c : Plane) :
    ∃ u, u ≠ 0 ∧ ∃ b, b ≤ ⟪u, c⟫ ∧ ∃ i, ∀ j, b ≤ ⟪u, t j⟫ ↔ j = i := by
  obtain ⟨i, u, hu, b, hb, h⟩ := Middle.one_corner (d := 2) (by norm_num)
    ⟨t, ht, ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩ c
  exact ⟨u, hu, b, hb, i, h⟩

/-- `geo.helly.false-half.witness`. For the set `X` of the corners of any triangle, every point `c`
is in a closed half-plane that contains exactly one of them, less than half of three. So the claim is
false. For the half-planes with vertical and horizontal boundaries, medians of the coordinates exist
and give a point as in the claim. In the second example `(0, 0)` is the only point whose coordinates
are medians, and the half-plane `x + y ≤ 0` contains it and only one of the `101` points. -/
theorem false_half :
    (∀ t : Fin 3 → Plane, AffineIndependent ℝ t → #(univ.image t) = 3 ∧
      ∀ c, ∃ u, u ≠ 0 ∧ ∃ b, b ≤ ⟪u, c⟫ ∧ #{v ∈ univ.image t | b ≤ ⟪u, v⟫} = 1) ∧
    (¬ ∀ X : Finset Plane, ∃ c, ∀ u, u ≠ 0 → ∀ b, b ≤ ⟪u, c⟫ → #X ≤ 2 * #{v ∈ X | b ≤ ⟪u, v⟫}) ∧
    (∀ (ι : Type) [Fintype ι] (x : ι → Plane),
      (∃ c : Plane, ∀ k, IsMedian (fun i => x i k) (c k)) ∧
      ∀ c : Plane, (∀ k, IsMedian (fun i => x i k) (c k)) → ∀ k b,
        (b ≤ c k → Fintype.card ι ≤ 2 * #{i | b ≤ x i k}) ∧
        (c k ≤ b → Fintype.card ι ≤ 2 * #{i | x i k ≤ b})) ∧
    (∀ x : Index → Plane, Example x → Fintype.card Index = 101 ∧
      (∀ c : Plane, (∀ k, IsMedian (fun i => x i k) (c k)) → c = 0) ∧
      (0 : Plane) 0 + (0 : Plane) 1 ≤ 0 ∧ #{i | x i 0 + x i 1 ≤ 0} = 1) := by
  have tri : ∀ t : Fin 3 → Plane, AffineIndependent ℝ t → #(univ.image t) = 3 ∧
      ∀ c, ∃ u, u ≠ 0 ∧ ∃ b, b ≤ ⟪u, c⟫ ∧ #{v ∈ univ.image t | b ≤ ⟪u, v⟫} = 1 := by
    intro t ht
    refine ⟨by rw [card_image_of_injective _ ht.injective]; simp, fun c => ?_⟩
    obtain ⟨u, hu, b, hb, i, h⟩ := triangle ht c
    refine ⟨u, hu, b, hb, card_eq_one.2 ⟨t i, ?_⟩⟩
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      rw [(h j).1 hj]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, (h i).2 rfl⟩
  refine ⟨tri, fun claim => ?_, fun ι _ x => ⟨?_, fun c hc k b => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun x hx => ⟨by simp [Index], fun c hc => ?_, by simp, ?_⟩⟩
  · obtain ⟨e⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin 3) (k := ℝ)
      (P := Plane) (by simp)
    obtain ⟨three, h⟩ := tri e e.ind
    obtain ⟨c, hc⟩ := claim (univ.image e)
    obtain ⟨u, hu, b, hb, one⟩ := h c
    have := hc u hu b hb
    rw [one, three] at this
    omega
  · choose m hm using fun k => exists_median fun i => x i k
    exact ⟨WithLp.toLp 2 m, hm⟩
  · refine (hc k).2.trans (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_))
    exact mem_filter.2 ⟨mem_univ _, h.trans (mem_filter.1 hi).2⟩
  · refine (hc k).1.trans (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_))
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans h⟩
  · have f (i : Fin 50) := (hx.first i).imp abs_lt.1 abs_lt.1
    have s (i : Fin 50) := (hx.second i).imp abs_lt.1 abs_lt.1
    refine plane_ext ?_ ?_
    · exact median_zero (hc 0) (.inl ⟨fun i => by linarith [(f i).1.2],
        fun i => by linarith [(s i).1.1]⟩) (by simp [hx.third])
    · exact median_zero (hc 1) (.inr ⟨fun i => by linarith [(f i).2.1],
        fun i => by linarith [(s i).2.2]⟩) (by simp [hx.third])
  · have f (i : Fin 50) := (hx.first i).imp abs_lt.1 abs_lt.1
    have s (i : Fin 50) := (hx.second i).imp abs_lt.1 abs_lt.1
    refine card_eq_one.2 ⟨.inr (.inr ()), ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rcases i with i | i | i
    · simp only [reduceCtorEq, iff_false, not_le]
      linarith [(f i).1.1, (f i).2.1]
    · simp only [Sum.inr.injEq, reduceCtorEq, iff_false, not_le]
      linarith [(s i).1.1, (s i).2.1]
    · simp [hx.third]

end Arche.Lessons.Next.N10Helly.FalseHalf
