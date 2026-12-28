import Arche.Lessons.First.G1Between.ClosedHull
import Arche.Lessons.First.G1Between.EveryDimension

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.between.wall.sea-and-garden`, stated in the pause of the
section "Take one thing away" and in the paragraph on hulls after it.

`positive` is the set of the real polynomials with a positive leading coefficient. `IsConvex`,
`Separated` and `IsAffine` are the notions of the certificates of geo.between.partition and
geo.between.false-every-dimension: a segment consists of the points `(1 - t) P + t Q` with
`0 ≤ t ≤ 1`, and an affine function is a linear one plus a constant.
-/

open Set Polynomial

namespace Arche.Developments.SeaAndGarden.Claim7

open Arche.Lessons.First.G1Affine.LinesConverse (IsAffine)
open Arche.Lessons.First.G1Between.Partition (IsConvex Separated)
open Arche.Lessons.First.G1Between.EveryDimension (positive pow_add_mem)
open Arche.Lessons.First.G1Between

/-- The line `y = 2` and the point `(1, 1)`, in the plane with its usual length. -/
def far : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 2} ∪ {!₂[1, 1]}

theorem far_closed : IsClosed far :=
  (isClosed_eq (by fun_prop) continuous_const).union isClosed_singleton

/-- Every point of the hull is farther from 0 than 1, and the points `(0, 1 + t)` with `0 < t ≤ 1` are
in the hull. -/
theorem far_hull : (∀ q ∈ convexHull ℝ far, 1 < ‖q‖) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → !₂[0, 1 + t] ∈ convexHull ℝ far := by
  have hc : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 1 = 2} := by
    intro p hp q hq s t _ _ hst
    have h1 : p 1 = 2 := hp
    have h2 : q 1 = 2 := hq
    change s * p 1 + t * q 1 = 2
    rw [h1, h2]
    linarith
  have hne : {p : EuclideanSpace ℝ (Fin 2) | p 1 = 2}.Nonempty := ⟨!₂[0, 2], by simp⟩
  rw [far, hc.convexHull_union (convex_singleton _) hne (singleton_nonempty _)]
  constructor
  · intro q hq
    obtain ⟨p, hp, _, rfl, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.1 hq
    have hp : p 1 = 2 := hp
    rw [← abs_of_nonneg (norm_nonneg _), ← abs_one, ← sq_lt_sq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    obtain rfl : t = 1 - s := by linarith
    rcases hs.eq_or_lt with rfl | hs
    · norm_num
    · rw [abs_one]
      nlinarith [sq_nonneg (s * p 0 + (1 - s) * 1)]
  · intro t h0 h1
    refine mem_convexJoin.2 ⟨!₂[(t - 1) / t, 2], by simp, _, rfl, t, 1 - t, h0.le, by linarith,
      by ring, ?_⟩
    ext i
    fin_cases i
    · simp [mul_div_cancel₀ _ h0.ne']
    · simp
      ring

/-- For each point of the hull there is one that is nearer to 0. -/
theorem far_nearer {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ convexHull ℝ far) :
    ∃ p ∈ convexHull ℝ far, ‖p‖ < ‖q‖ := by
  have h := far_hull.1 q hq
  have h0 : 0 < min 1 ((‖q‖ - 1) / 2) := lt_min one_pos (by linarith)
  have h1 := min_le_right 1 ((‖q‖ - 1) / 2)
  refine ⟨_, far_hull.2 _ h0 (min_le_left _ _), ?_⟩
  have e : (!₂[0, 1 + min 1 ((‖q‖ - 1) / 2)] : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 1 (1 + min 1 ((‖q‖ - 1) / 2)) := by
    ext i
    fin_cases i <;> simp
  rw [e, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

/-- The claim `m7`. -/
theorem certificate :
    -- the set of the polynomials with a positive leading coefficient is convex, without 0
    IsConvex ℝ positive ∧ (0 : ℝ[X]) ∉ positive ∧ positive = {p | 0 < p.leadingCoeff} ∧
    -- for `n` larger than the degree of `p`, `x ^ n + s p` is in it for every real number `s`
    (∀ (p : ℝ[X]) (n : ℕ), p.natDegree < n → ∀ s : ℝ, X ^ n + s • p ∈ positive) ∧
    -- an affine function that is not constant does not have these signs, nor the opposite ones
    (∀ f : ℝ[X] → ℝ, IsAffine ℝ f → (∃ p q, f p ≠ f q) →
      ¬ (f 0 ≤ 0 ∧ ∀ p ∈ positive, 0 ≤ f p) ∧ ¬ (0 ≤ f 0 ∧ ∀ p ∈ positive, f p ≤ 0)) ∧
    -- the space can be divided into two convex parts, one with 0 and one with that set
    (∃ C : Set ℝ[X], IsConvex ℝ C ∧ IsConvex ℝ Cᶜ ∧ 0 ∈ C ∧ positive ⊆ Cᶜ) ∧
    -- and there is no wall between the two parts of any such division
    (∀ C : Set ℝ[X], 0 ∈ C → positive ⊆ Cᶜ → ¬ Separated (K := ℝ) C Cᶜ) ∧
    -- the hull of the line `y = 0` and the point `(0, 1)`: a closed set whose hull is not closed
    (IsClosed ({p : Fin 2 → ℝ | p 1 = 0} ∪ {![0, 1]}) ∧
      convexHull ℝ ({p : Fin 2 → ℝ | p 1 = 0} ∪ {![0, 1]}) =
        {p | 0 ≤ p 1 ∧ p 1 < 1} ∪ {![0, 1]} ∧
      ¬ IsClosed (convexHull ℝ ({p : Fin 2 → ℝ | p 1 = 0} ∪ {![0, 1]}))) ∧
    -- the hull of finitely many points of `ℝⁿ` is compact
    (∀ (n : ℕ) (T : Set (Fin n → ℝ)), T.Finite → IsCompact (convexHull ℝ T)) ∧
    -- the line `y = 2` and the point `(1, 1)`: a closed set whose hull is not empty and not closed
    -- and has no point that is nearest to 0
    (IsClosed ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 2} ∪ {!₂[1, 1]}) ∧
      (convexHull ℝ ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 2} ∪ {!₂[1, 1]})).Nonempty ∧
      ¬ IsClosed (convexHull ℝ ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 2} ∪ {!₂[1, 1]})) ∧
      ¬ ∃ p ∈ convexHull ℝ ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 2} ∪ {!₂[1, 1]}),
        ∀ q ∈ convexHull ℝ ({p : EuclideanSpace ℝ (Fin 2) | p 1 = 2} ∪ {!₂[1, 1]}), ‖p‖ ≤ ‖q‖) := by
  have hne : (convexHull ℝ far).Nonempty := ⟨_, subset_convexHull ℝ _ (Or.inr rfl)⟩
  have hno : ¬ ∃ p ∈ convexHull ℝ far, ∀ q ∈ convexHull ℝ far, ‖p‖ ≤ ‖q‖ := by
    rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, hlt⟩ := far_nearer hp
    exact hlt.not_ge (h q hq)
  obtain ⟨c0, cB, -, -, d, hc, ns, -⟩ := EveryDimension.certificate
  refine ⟨cB, EveryDimension.zero_notMem, ?_, fun p n => pow_add_mem p,
    fun f hf ⟨p, q, hpq⟩ => ⟨fun h => hpq (hc f hf (.inl h) p q),
      fun h => hpq (hc f hf (.inr h) p q)⟩, ?_, ?_,
    ⟨ClosedHull.S_closed, ClosedHull.hull_eq, fun h => ?_⟩, fun n T hT => ?_,
    far_closed, hne, fun h => hno ?_, hno⟩
  · ext p
    exact ⟨fun h => h.2, EveryDimension.mem_positive⟩
  · obtain ⟨C, h1, h2, h3, h4⟩ := Partition.certificate _ _ c0 cB d
    exact ⟨C, h1, h4, h2 rfl, h3⟩
  · rintro C h0 hB ⟨f, hf, hne, h⟩
    exact ns ⟨f, hf, hne, h.imp
      (fun h => ⟨(singleton_subset_iff.2 h0).trans h.1, hB.trans h.2⟩)
      fun h => ⟨(singleton_subset_iff.2 h0).trans h.1, hB.trans h.2⟩⟩
  · exact ClosedHull.lim_notMem (h.mem_of_tendsto ClosedHull.run_lim
      ((Filter.eventually_ge_atTop 1).mono fun k => ClosedHull.run_mem))
  · exact ClosedHull.hull_compact hT.isCompact
  · obtain ⟨p, hp, h⟩ := h.exists_infDist_eq_dist hne 0
    refine ⟨p, hp, fun q hq => ?_⟩
    simpa using h.symm.trans_le (Metric.infDist_le_dist_of_mem (x := 0) hq)

end Arche.Developments.SeaAndGarden.Claim7
