import Arche.Lessons.Next.N10Helly.Middle
import Arche.Lessons.Next.N10Helly.SharedB

/-! Certificate for `x.geo.helly.vote.solution`: votes between two places. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N10Helly.Vote
open Finset Module
open scoped RealInnerProductSpace Classical
open SharedB

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The number of the people who live nearer to `y` than to `z` and vote for `y`. -/
def votes (x : ι → E) (y z : E) : ℕ := #{i | dist (x i) y < dist (x i) z}

/-! ### Part (a) -/

/-- Let `L v = ⟪u, v⟫ + r`, and move `p` on the perpendicular to the line `L = 0`, to the point `q`
with `L q = s`. This is the change of the square of the distance from any point `v`. -/
lemma move {u : E} (hu : u ≠ 0) (r : ℝ) (p v : E) (s : ℝ) {q : E}
    (hq : q = p + ((s - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) • u) :
    ⟪u, q⟫ + r = s ∧ ‖u‖ ^ 2 * (dist v q ^ 2 - dist v p ^ 2) =
      (s - (⟪u, p⟫ + r)) * (s + (⟪u, p⟫ + r) - 2 * (⟪u, v⟫ + r)) := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  constructor
  · rw [hq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn]
    ring
  · have e : dist v q ^ 2 = dist v p ^ 2 - 2 * ((s - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) * (⟪u, v⟫ - ⟪u, p⟫) +
        ((s - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, hq, ← sub_sub, norm_sub_sq_real, inner_smul_right, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm u (v - p), inner_sub_right]
      ring
    rw [e]
    field_simp
    ring

/-- The step of the prose. If `p` is not on the line `L = 0` and `A` is on it, the foot `q` of the
perpendicular from `p` is nearer to `A` than `p`. -/
lemma foot {u : E} (hu : u ≠ 0) {r : ℝ} {p A q : E} (hp : ⟪u, p⟫ + r ≠ 0) (hA : ⟪u, A⟫ + r = 0)
    (hq : q = p + ((0 - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) • u) :
    ⟪u, q⟫ + r = 0 ∧ dist A q < dist A p := by
  obtain ⟨h, k⟩ := move hu r p A 0 hq
  refine ⟨h, ?_⟩
  have pos : 0 < ‖u‖ ^ 2 := by positivity
  rw [hA] at k
  rw [← pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, ← sub_neg]
  by_contra n
  nlinarith [mul_nonneg pos.le (not_lt.1 n), mul_self_pos.2 hp]

/-- The three side lines have no common point, so `p` is not on one of them, and the foot of the
perpendicular on this line is nearer to the two corners on it than `p`. -/
lemma side [FiniteDimensional ℝ E] (e : AffineBasis (Fin 3) ℝ E) (p : E) :
    ∃ i, p ∉ affineSpan ℝ (e '' {i}ᶜ) ∧ ∃ q ∈ affineSpan ℝ (e '' {i}ᶜ),
      (∀ v ∈ affineSpan ℝ (e '' {i}ᶜ), ⟪p - q, v - q⟫ = 0) ∧
      ∀ k, k ≠ i → dist (e k) q < dist (e k) p := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, e.coord i p ≠ 0 := by
    refine exists_ne_zero_of_sum_ne_zero ?_
    simp [e.sum_coord_apply_eq_one p]
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨u, hu, r, h⟩ := Middle.affine_eq (e.coord i) ⟨e i, e j, by
    rw [e.coord_apply_eq, e.coord_apply_ne hj.symm]; exact one_ne_zero⟩
  -- the side line is given by `e.coord i = 0`
  have line (v : E) : v ∈ affineSpan ℝ (e '' {i}ᶜ) ↔ e.coord i v = 0 := by
    constructor
    · intro hv
      have m : e.coord i v ∈ (affineSpan ℝ (e '' {i}ᶜ)).map (e.coord i) := ⟨v, hv, rfl⟩
      rw [AffineSubspace.map_span] at m
      have sub : e.coord i '' (e '' {i}ᶜ) ⊆ {0} := by
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        exact e.coord_apply_ne (Ne.symm hk)
      simpa using affineSpan_mono ℝ sub m
    · intro hv
      rw [← e.affineCombination_coord_eq_self v]
      refine affineCombination_mem_affineSpan_image (e.sum_coord_apply_eq_one v) ?_ _
      intro k _ hk
      obtain rfl : k = i := by simpa using hk
      exact hv
  have hp : ⟪u, p⟫ + r ≠ 0 := by rwa [← h]
  refine ⟨i, fun hp' => hi ((line p).1 hp'), _, (line _).2 ?_, fun v hv => ?_, fun k hk =>
    (foot hu hp (by rw [← h, e.coord_apply_ne hk.symm]) rfl).2⟩
  · rw [h]; exact (move hu r p p 0 rfl).1
  · have a := (move hu r p p 0 rfl).1
    have b : ⟪u, v⟫ + r = 0 := by rw [← h]; exact (line v).1 hv
    set q := p + ((0 - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) • u with hq
    have : p - q = (-((0 - (⟪u, p⟫ + r)) / ‖u‖ ^ 2)) • u := by rw [hq]; module
    rw [this, inner_smul_left, inner_sub_right, show ⟪u, v⟫ - ⟪u, q⟫ = 0 by linarith, mul_zero]

/-- One corner is counted: `L` is `0` at two corners and `1` at the third, and `L p > 0`. For
`L p ≤ 2` take the foot of the perpendicular, `L q = 0`. For `L p > 2` the foot would be nearer to
all three corners. Then reflect `p` in the parallel to the side through the third corner, so
`L q = 2 - L p`. -/
lemma two_votes [FiniteDimensional ℝ E] (e : AffineBasis (Fin 3) ℝ E) (p : E) :
    ∃ q, votes e q p = 2 ∧ votes e p q ≤ 1 := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < e.coord i p := by
    refine exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
    simp [e.sum_coord_apply_eq_one p]
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨u, hu, r, h⟩ := Middle.affine_eq (e.coord i) ⟨e i, e j, by
    rw [e.coord_apply_eq, e.coord_apply_ne hj.symm]; exact one_ne_zero⟩
  have pos : 0 < ‖u‖ ^ 2 := by positivity
  rw [h] at hi
  have zero (k : Fin 3) (hk : k ≠ i) : ⟪u, e k⟫ + r = 0 := by rw [← h, e.coord_apply_ne hk.symm]
  have one : ⟪u, e i⟫ + r = 1 := by rw [← h, e.coord_apply_eq]
  -- the new height `s`
  obtain ⟨s, h1, h2, h3⟩ : ∃ s : ℝ, s ^ 2 < (⟪u, p⟫ + r) ^ 2 ∧ s < ⟪u, p⟫ + r ∧
      s + (⟪u, p⟫ + r) ≤ 2 := by
    rcases le_or_gt (⟪u, p⟫ + r) 2 with a | a
    · exact ⟨0, by nlinarith, hi, by linarith⟩
    · exact ⟨2 - (⟪u, p⟫ + r), by nlinarith, by linarith, by linarith⟩
  refine ⟨p + ((s - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) • u, ?_⟩
  set q := p + ((s - (⟪u, p⟫ + r)) / ‖u‖ ^ 2) • u with hq
  have near (k : Fin 3) (hk : k ≠ i) : dist (e k) q < dist (e k) p := by
    have m := (move hu r p (e k) s hq).2
    rw [zero k hk] at m
    rw [← pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, ← sub_neg]
    by_contra n
    nlinarith [mul_nonneg pos.le (not_lt.1 n)]
  have far : dist (e i) p ≤ dist (e i) q := by
    have m := (move hu r p (e i) s hq).2
    rw [one] at m
    rw [← pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, ← sub_nonneg]
    by_contra n
    nlinarith [mul_pos pos (neg_pos.2 (not_le.1 n)),
      mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h3)]
  constructor
  · have : ({k | dist (e k) q < dist (e k) p} : Finset (Fin 3)) = univ.erase i := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun hk hki => absurd (hki ▸ hk) (not_lt.2 far), near k⟩
    rw [votes, this, card_erase_of_mem (mem_univ _)]; simp
  · refine card_le_one.2 fun k hk l hl => ?_
    have only (k : Fin 3) (hk : k ∈ ({k | dist (e k) p < dist (e k) q} : Finset (Fin 3))) :
        k = i := by
      by_contra n
      exact lt_asymm (near k n) (mem_filter.1 hk).2
    rw [only k hk, only l hl]

/-! ### Part (b) -/

/-- Those who do not vote for `y` against `c` live in a closed half-space that contains `c`. -/
lemma not_vote (x y c : E) :
    ¬ dist x y < dist x c ↔ (‖c‖ ^ 2 - ‖y‖ ^ 2) / 2 ≤ ⟪c - y, x⟫ := by
  rw [not_lt, ← pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_comm x c, real_inner_comm x y]
  constructor <;> intro h <;> linarith

lemma center_side (y c : E) : (‖c‖ ^ 2 - ‖y‖ ^ 2) / 2 ≤ ⟪c - y, c⟫ :=
  (not_vote c y c).1 (by simp)

/-- The three feet of `(10, 10)` on the side lines of the triangle `(0, 0)`, `(1, 0)`, `(0, 1)`. All
three corners are nearer to each foot, so the foot wins by three votes to none. -/
lemma three_votes : ∀ q ∈ ({!₂[10, 0], !₂[0, 10], !₂[1 / 2, 1 / 2]} : Set Plane),
    votes ![(!₂[0, 0] : Plane), !₂[1, 0], !₂[0, 1]] q !₂[10, 10] = 3 := by
  intro q hq
  have : ({i | dist (![(!₂[0, 0] : Plane), !₂[1, 0], !₂[0, 1]] i) q <
      dist (![(!₂[0, 0] : Plane), !₂[1, 0], !₂[0, 1]] i) !₂[10, 10]} : Finset (Fin 3)) = univ := by
    refine filter_true_of_mem fun i _ => ?_
    rw [← pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq, dist_sq]
    rcases hq with rfl | rfl | rfl <;> fin_cases i <;> simp <;> norm_num
  rw [votes, this]; simp

/-- `x.geo.helly.vote.solution`. (a) Three people live at the corners of a triangle in the plane.
For every place `p` there is a place `q` that gets exactly two votes against `p`, and `p` gets at
most one. The step of the prose: a side line does not contain `p`, and the foot of the perpendicular
on it is nearer to the two corners on it. But each foot can get three votes, as the example shows, and
the proof takes another point then. (b) For `n ≥ 1` people in `ℝᵈ` there is a place `c` such that every
other place gets at most `d n / (d + 1)` votes against it. -/
theorem vote :
    (∀ t : Fin 3 → Plane, AffineIndependent ℝ t → ∀ p, ∃ q, q ≠ p ∧ votes t q p = 2 ∧
      votes t p q ≤ 1) ∧
    (∀ t : Fin 3 → Plane, AffineIndependent ℝ t → ∀ p, ∃ i, p ∉ affineSpan ℝ (t '' {i}ᶜ) ∧
      ∃ q ∈ affineSpan ℝ (t '' {i}ᶜ), (∀ v ∈ affineSpan ℝ (t '' {i}ᶜ), ⟪p - q, v - q⟫ = 0) ∧
        ∀ k, k ≠ i → dist (t k) q < dist (t k) p) ∧
    (∀ q ∈ ({!₂[10, 0], !₂[0, 10], !₂[1 / 2, 1 / 2]} : Set Plane),
      votes ![(!₂[0, 0] : Plane), !₂[1, 0], !₂[0, 1]] q !₂[10, 10] = 3) ∧
    (∀ d n : ℕ, 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ c, ∀ y, y ≠ c → (votes x y c : ℝ) ≤ d * n / (d + 1)) := by
  refine ⟨fun t ht p => ?_, fun t ht p => side
    ⟨t, ht, ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩ p, three_votes, fun d n hn x => ?_⟩
  · obtain ⟨q, h, h'⟩ := two_votes
      ⟨t, ht, ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩ p
    refine ⟨q, ?_, h, h'⟩
    rintro rfl
    simp [votes] at h
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨c, hc⟩ := Middle.exists_middle x
    refine ⟨c, fun y hy => ?_⟩
    have few := hc (c - y) (sub_ne_zero.2 hy.symm) _ (center_side y c)
    have sum : votes x y c + #{i | ¬ dist (x i) y < dist (x i) c} = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        fun i => dist (x i) y < dist (x i) c
      rwa [card_univ, Fintype.card_fin] at this
    simp only [not_vote] at sum
    have sum : (votes x y c : ℝ) + Middle.count x (c - y) ((‖c‖ ^ 2 - ‖y‖ ^ 2) / 2) = n := by
      exact_mod_cast sum
    have e : (n : ℝ) / (d + 1) + d * n / (d + 1) = n := by field_simp; ring
    rw [Fintype.card_fin] at few
    linarith

end Arche.Lessons.Next.N10Helly.Vote
