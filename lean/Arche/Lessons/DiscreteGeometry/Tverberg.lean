import Arche.Lessons.DiscreteGeometry.Colourful

namespace Arche.Lessons.DiscreteGeometry.Tverberg
open Finset

/-- The vectors `v₁, …, v_{q+1}` in `ℝ^q`: the unit vectors and the negative of their sum. -/
def v {q : ℕ} (j : Fin (q + 1)) (b : Fin q) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (-1) (fun j => if j = b then 1 else 0) j

/-- A sum `∑ wⱼ vⱼ` has the coordinates `w_b - w_{q+1}`; so it is `0` only if all `wⱼ` agree. -/
lemma sum_v {q : ℕ} (w : Fin (q + 1) → ℝ) (b : Fin q) :
    ∑ j, w j * v j b = w b.castSucc - w (Fin.last q) := by
  rw [Fin.sum_univ_castSucc]
  simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  ring

variable {d q : ℕ}

/-- The point `(x, 1)`. -/
def lift (x : EuclideanSpace ℝ (Fin d)) (a : Option (Fin d)) : ℝ := a.elim 1 x

/-- The matrix `(x, 1) ⊗ vⱼ`. -/
noncomputable def tensor (x : EuclideanSpace ℝ (Fin d)) (j : Fin (q + 1)) :
    EuclideanSpace ℝ (Option (Fin d) × Fin q) :=
  WithLp.toLp 2 fun ab => lift x ab.1 * v j ab.2

/-- Step 1: the coloured theorem chooses one copy of each point. -/
lemma choose_copies (x : Fin (q * (d + 1) + 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ (j : Fin (q * (d + 1) + 1) → Fin (q + 1)) (l : Fin (q * (d + 1) + 1) → ℝ),
      (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • tensor (x i) (j i) = 0 := by
  classical
  obtain ⟨y, hy, h0⟩ := Colourful.colourful
    (E := EuclideanSpace ℝ (Option (Fin d) × Fin q)) (ι := Fin (q * (d + 1) + 1))
    (by simp [mul_comm]) (fun i => univ.image fun j => tensor (x i) j) (fun i => by
      -- the mean of the copies of one point is `0`
      have hmean : ∑ j : Fin (q + 1), ((q : ℝ) + 1)⁻¹ • tensor (q := q) (x i) j = 0 := by
        ext ⟨a, b⟩
        have := sum_v (fun _ : Fin (q + 1) => ((q : ℝ) + 1)⁻¹ * lift (x i) a) b
        rw [sub_self] at this
        simpa [tensor, mul_assoc] using this
      rw [← hmean]
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun j _ =>
        subset_convexHull ℝ _ (by simp)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity))
  choose j hj using fun i => mem_image.1 (hy i)
  rw [← Set.image_univ] at h0
  obtain ⟨l, h1, -, h2, h3⟩ := Shared.exists_weights h0
  refine ⟨j, l, h1, h2, ?_⟩
  rw [← h3]
  exact sum_congr rfl fun i _ => by rw [(hj i).2]

/-- Step 2: the groups `I_j = {i : j(i) = j}` have the property claimed. -/
lemma groups (x : Fin (q * (d + 1) + 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin (q * (d + 1) + 1) → Fin (q + 1)) (l : Fin (q * (d + 1) + 1) → ℝ)
    (h0 : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1) (hs : ∑ i, l i • tensor (x i) (j i) = 0) :
    (∀ g, ∃ i, j i = g) ∧ ∃ p, ∀ g, p ∈ convexHull ℝ (x '' {i | j i = g}) := by
  classical
  let w : Fin (q + 1) → Option (Fin d) → ℝ := fun g a => ∑ i with j i = g, l i * lift (x i) a
  -- in each row there is a linear relation between the `vⱼ`
  have hrel : ∀ a b, ∑ g, w g a * v g b = 0 := by
    intro a b
    have := congrArg (fun M : EuclideanSpace ℝ (Option (Fin d) × Fin q) => WithLp.ofLp M (a, b)) hs
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, tensor,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at this
    rw [← this, ← sum_fiberwise univ j]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2]; ring
  have heq : ∀ g a, w g a = w (Fin.last q) a := by
    intro g a
    refine Fin.lastCases rfl (fun b => ?_) g
    have := hrel a b
    rw [sum_v fun g => w g a] at this
    linarith
  -- the last coordinate
  have hr : (0 : ℝ) < q + 1 := by positivity
  have hlast : ∀ g, ∑ i with j i = g, l i = ((q : ℝ) + 1)⁻¹ := by
    have hw : ∀ g, w g none = ∑ i with j i = g, l i := fun g => by simp [w, lift]
    have : ∑ g, w g none = 1 := by
      simp only [hw]; rw [sum_fiberwise]; exact h1
    simp only [heq _ none, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    intro g
    rw [← hw, heq]; exact eq_inv_of_mul_eq_one_right this
  refine ⟨fun g => ?_, WithLp.toLp 2 fun a => ((q : ℝ) + 1) * w (Fin.last q) (some a), fun g => ?_⟩
  · by_contra hno
    push Not at hno
    have := hlast g
    rw [filter_eq_empty_iff.2 fun i _ => hno i, sum_empty] at this
    exact absurd this (by positivity)
  · have hp : (WithLp.toLp 2 fun a => ((q : ℝ) + 1) * w (Fin.last q) (some a) :
        EuclideanSpace ℝ (Fin d)) = ∑ i, (if j i = g then ((q : ℝ) + 1) * l i else 0) • x i := by
      ext a
      change ((q : ℝ) + 1) * w (Fin.last q) (some a) = _
      rw [← heq g]
      simp only [w, lift, Option.elim, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hp]
    refine Shared.mem_hull _ (fun i => ?_) (fun i hi => ite_eq_right hi) ?_
    · split_ifs
      · exact mul_nonneg hr.le (h0 i)
      · exact le_rfl
    · rw [← sum_filter, ← mul_sum, hlast, mul_inv_cancel₀ hr.ne']

/-- The theorem, also for `d = 0`. -/
theorem divide (d r : ℕ) (hr : 1 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ I : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ j, (I j).Nonempty) ∧
      (∀ j j', j ≠ j' → Disjoint (I j) (I j')) ∧ univ.biUnion I = univ ∧
      (⋂ j, convexHull ℝ (x '' (I j : Set (Fin ((r - 1) * (d + 1) + 1))))).Nonempty := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨j, l, h0, h1, hs⟩ := choose_copies (q := q) x
  obtain ⟨hne, p, hp⟩ := groups (q := q) x j l h0 h1 hs
  refine ⟨fun g => univ.filter fun i => j i = g, fun g => ?_, fun g g' hg => ?_, ?_, p, ?_⟩
  · obtain ⟨i, hi⟩ := hne g
    exact ⟨i, by simp [hi]⟩
  · rw [disjoint_filter]
    rintro i - rfl; exact hg
  · ext i; simp
  · simpa using hp

/-- `geo.discrete.tverberg.proof`. Any `(r-1)(d+1)+1` points in `ℝᵈ` can be divided into `r`
nonempty groups whose convex hulls have a common point. -/
theorem tverberg (d r : ℕ) (_hd : 1 ≤ d) (hr : 2 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ I : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ j, (I j).Nonempty) ∧
      (∀ j j', j ≠ j' → Disjoint (I j) (I j')) ∧ univ.biUnion I = univ ∧
      (⋂ j, convexHull ℝ (x '' (I j : Set (Fin ((r - 1) * (d + 1) + 1))))).Nonempty :=
  divide d r (by omega) x

end Arche.Lessons.DiscreteGeometry.Tverberg
