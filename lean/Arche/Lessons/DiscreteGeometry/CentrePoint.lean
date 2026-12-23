import Arche.Lessons.DiscreteGeometry.Tverberg

namespace Arche.Lessons.DiscreteGeometry.CentrePoint
open Finset
open scoped RealInnerProductSpace

/-- Step 1: a set with more than `(r-1)(d+1)` points is divided into `r` nonempty groups whose
hulls have a common point; the points that the theorem does not need go into the first group. -/
lemma divide_set {d r : ℕ} (hr : 1 ≤ r) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (r - 1) * (d + 1) + 1 ≤ #X) :
    ∃ (I : Fin r → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      (∀ j, (I j).Nonempty) ∧ (∀ j j', j ≠ j' → Disjoint (I j) (I j')) ∧ univ.biUnion I = X ∧
      ∀ j, c ∈ convexHull ℝ (I j : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq hX
  let e := Y.equivFinOfCardEq hY
  let y : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d) := fun i => (e.symm i).1
  have hy : y.Injective := Subtype.val_injective.comp e.symm.injective
  have hyY : univ.image y = Y := by
    ext p
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun hp => ⟨e ⟨p, hp⟩, by simp [y]⟩⟩
  obtain ⟨I, hne, hdis, hcov, c, hc⟩ := Tverberg.divide d r hr y
  rw [Set.mem_iInter] at hc
  let z : Fin r := ⟨0, hr⟩
  have hsub : ∀ j, (I j).image y ⊆ Y := fun j => hyY ▸ image_subset_image (subset_univ _)
  refine ⟨fun j => (I j).image y ∪ if j = z then X \ Y else ∅, c, fun j => ?_, fun j j' h => ?_,
    ?_, fun j => ?_⟩
  · exact ((hne j).image y).mono subset_union_left
  · rw [disjoint_left]
    intro p hp hp'
    simp only [mem_union] at hp hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact disjoint_left.1 ((disjoint_image hy).2 (hdis j j' h)) hp hp'
    · split_ifs at hp' with h1
      · exact (mem_sdiff.1 hp').2 (hsub j hp)
      · simp at hp'
    · split_ifs at hp with h1
      · exact (mem_sdiff.1 hp).2 (hsub j' hp')
      · simp at hp
    · split_ifs at hp hp' with h1 h2 h2
      · exact h (h1.trans h2.symm)
      all_goals simp at hp hp'
  · ext p
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨j, hj | hj⟩
      · exact hYX (hsub j hj)
      · split_ifs at hj
        · exact (mem_sdiff.1 hj).1
        · simp at hj
    · intro hp
      by_cases h : p ∈ Y
      · rw [← hyY] at h
        obtain ⟨i, -, rfl⟩ := mem_image.1 h
        have : i ∈ univ.biUnion I := by rw [hcov]; exact mem_univ i
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 this
        exact ⟨j, Or.inl (mem_image_of_mem y hj)⟩
      · exact ⟨z, Or.inr (by rw [ite_eq_left rfl]; exact mem_sdiff.2 ⟨hp, h⟩)⟩
  · refine convexHull_mono ?_ (hc j)
    rw [← coe_image]; exact coe_subset.2 subset_union_left

/-- Step 2: a closed half-space with `c` contains a point of each group. -/
lemma halfspace {d r : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (I : Fin r → Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (hdis : ∀ j j', j ≠ j' → Disjoint (I j) (I j')) (hcov : univ.biUnion I = X)
    (hc : ∀ j, c ∈ convexHull ℝ (I j : Set (EuclideanSpace ℝ (Fin d))))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (hb : b ≤ ⟪u, c⟫) :
    r ≤ #{x ∈ X | b ≤ ⟪u, x⟫} := by
  have hmeet : ∀ j, ∃ x ∈ I j, b ≤ ⟪u, x⟫ := by
    intro j
    by_contra hno
    push Not at hno
    -- the complement of the half-space is convex
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ⟪u, x⟫ < b} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
      have hb' : b = s * b + t * b := by rw [← add_mul, hst, one_mul]
      rcases hs.eq_or_lt with rfl | hs
      · have : t = 1 := by linarith
        subst this; simpa using hy
      · have := mul_lt_mul_of_pos_left hx hs
        have := mul_le_mul_of_nonneg_left hy.le ht
        linarith
    exact absurd (convexHull_min (fun x hx => hno x hx) hconv (hc j)) (not_lt.2 hb)
  choose p hp hp' using hmeet
  have hinj : p.Injective := fun j j' e => by
    by_contra h
    exact disjoint_left.1 (hdis j j' h) (hp j) (e ▸ hp j')
  have := card_le_card_of_injOn (s := univ) (t := {x ∈ X | b ≤ ⟪u, x⟫}) p (fun j _ => by
    refine mem_coe.2 (mem_filter.2 ⟨?_, hp' j⟩)
    rw [← hcov]; exact mem_biUnion.2 ⟨j, mem_univ j, hp j⟩) hinj.injOn
  simpa using this

/-- For `d = 1` the property says that `c` is a median. -/
lemma median (X : Finset (EuclideanSpace ℝ (Fin 1))) (c : EuclideanSpace ℝ (Fin 1)) :
    (∀ u : EuclideanSpace ℝ (Fin 1), u ≠ 0 → ∀ b : ℝ, b ≤ ⟪u, c⟫ →
      (#X : ℝ) / 2 ≤ #{x ∈ X | b ≤ ⟪u, x⟫}) ↔
    (#X : ℝ) / 2 ≤ #{x ∈ X | x 0 ≤ c 0} ∧ (#X : ℝ) / 2 ≤ #{x ∈ X | c 0 ≤ x 0} := by
  have hin : ∀ u x : EuclideanSpace ℝ (Fin 1), ⟪u, x⟫ = u 0 * x 0 := fun u x => by
    simp [PiLp.inner_apply, mul_comm]
  simp only [hin]
  constructor
  · intro h
    have h1 := h (EuclideanSpace.single 0 (-1)) (by simp) (-c 0) (by simp)
    have h2 := h (EuclideanSpace.single 0 1) (by simp) (c 0) (by simp)
    have e : ∀ r : ℝ, (EuclideanSpace.single (0 : Fin 1) r) 0 = r := fun r => by simp
    simp only [e, neg_one_mul, neg_le_neg_iff, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ u hu b hb
    have hu0 : u 0 ≠ 0 := fun h => hu (by ext i; rw [Subsingleton.elim i 0]; simpa using h)
    rcases lt_or_gt_of_ne hu0 with h | h
    · refine h1.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hb.trans (mul_le_mul_of_nonpos_left hx.2 h.le)⟩
    · refine h2.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hb.trans (mul_le_mul_of_nonneg_left hx.2 h.le)⟩

/-- `x.geo.discrete.centre-point.solution`. For a set `X` of `n ≥ 1` points in `ℝᵈ` there is a
point `c` such that each closed half-space `{x : b ≤ ⟨u, x⟩}` with `c` contains at least `n/(d+1)`
points of `X`. For `d = 1` the points `c` with this property are the medians. -/
theorem centre_point :
    (∀ (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))), X.Nonempty →
      ∃ c : EuclideanSpace ℝ (Fin d), ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ b : ℝ,
        b ≤ ⟪u, c⟫ → (#X : ℝ) / (d + 1) ≤ #{x ∈ X | b ≤ ⟪u, x⟫}) ∧
    ∀ (X : Finset (EuclideanSpace ℝ (Fin 1))) (c : EuclideanSpace ℝ (Fin 1)),
      (∀ u : EuclideanSpace ℝ (Fin 1), u ≠ 0 → ∀ b : ℝ, b ≤ ⟪u, c⟫ →
        (#X : ℝ) / 2 ≤ #{x ∈ X | b ≤ ⟪u, x⟫}) ↔
      (#X : ℝ) / 2 ≤ #{x ∈ X | x 0 ≤ c 0} ∧ (#X : ℝ) / 2 ≤ #{x ∈ X | c 0 ≤ x 0} := by
  refine ⟨fun d X hX => ?_, median⟩
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hn : (0 : ℝ) < #X := by exact_mod_cast card_pos.2 hX
  -- the smallest integer `r ≥ n/(d+1)`
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈(#X : ℝ) / (d + 1)⌉₊ := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.ceil_pos.2 (by positivity)
  have hlt : ((r - 1 : ℕ) : ℝ) < (#X : ℝ) / (d + 1) := Nat.lt_ceil.1 (by omega)
  have hcard : (r - 1) * (d + 1) + 1 ≤ #X := by
    rw [lt_div_iff₀ hd] at hlt
    exact_mod_cast hlt
  obtain ⟨I, c, -, hdis, hcov, hc⟩ := divide_set hr1 X hcard
  refine ⟨c, fun u _ b hb => ?_⟩
  exact (Nat.le_ceil _).trans (by
    rw [← hr]; exact_mod_cast halfspace X I c hdis hcov hc u b hb)

end Arche.Lessons.DiscreteGeometry.CentrePoint
