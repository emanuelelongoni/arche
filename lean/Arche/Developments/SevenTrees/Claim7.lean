import Arche.Lessons.First.G1Motions.IsometryBetween
import Arche.Lessons.First.G1Motions.Congruence
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.motions.isometry.seven-trees`: the problem "Three villages
and a crossroads".

A Euclidean space `X` with the direction `V` is given as in the certificate of
`geo.motions.isometry`; its dimension may be infinite. The crossroads `K` has the number 0, and the
villages `A`, `B`, `C` have the numbers 1, 2, 3.
-/

namespace Arche.Developments.SevenTrees.Claim7

open Module
open Arche.Lessons.First.G1Motions.IsometryBetween (eq_mix)
open Arche.Lessons.First.G1Affine.Frames (HasDim Independent)
open scoped RealInnerProductSpace

/-- The distances along the roads: 1 between `K` and a village, 2 between two villages. -/
def road (i j : Fin 4) : ℝ := if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

/-- The number `g_ij = (d_0i² + d_0j² - d_ij²) / 2`, computed from a list `d` of distances. -/
noncomputable def gram {k : ℕ} (d : Fin (k + 1) → Fin (k + 1) → ℝ) (i j : Fin k) : ℝ :=
  (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2

/-- The points `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, `(1,1,1)`. -/
def corner : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 1]]

section
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- `g_ij = v_i · v_j` for the vectors `v_i = P_i - P_0`. -/
theorem gram_eq {k : ℕ} (P : Fin (k + 1) → X) (i j : Fin k) :
    gram (fun a b => dist (P a) (P b)) i j = ⟪P i.succ -ᵥ P 0, P j.succ -ᵥ P 0⟫ := by
  have h := norm_sub_sq_real (P i.succ -ᵥ P 0) (P j.succ -ᵥ P 0)
  rw [vsub_sub_vsub_cancel_right] at h
  rw [gram, dist_comm (P 0), dist_comm (P 0), dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    dist_eq_norm_vsub V, h]
  ring

/-- `∑ t_i t_j g_ij = |∑ t_i v_i|²`. -/
theorem sum_gram {k : ℕ} (P : Fin (k + 1) → X) (t : Fin k → ℝ) :
    ∑ i, ∑ j, t i * t j * gram (fun a b => dist (P a) (P b)) i j =
      ‖∑ i, t i • (P i.succ -ᵥ P 0)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gram_eq, real_inner_smul_left, real_inner_smul_right, mul_assoc]

include V in
/-- The solution of the second part: `K` would be the midpoint of `A` and `B` and of `A` and `C`, so
`B = C`. -/
theorem no_crossroads (P : Fin 4 → X) : ¬ ∀ i j, dist (P i) (P j) = road i j := by
  intro h
  have mid (j : Fin 4) (hj : road 1 j = 2) (hj' : road 0 j = 1) :
      P 0 = (1 / 2 : ℝ) • (P j -ᵥ P 1) +ᵥ P 1 := by
    have h1 := eq_mix (V := V) (t := 1 / 2) (P := P 1) (Q := P j) (S := P 0)
      (by rw [h, h, hj]; norm_num [road]) (by rw [h, h, hj, hj']; norm_num)
    rw [h1, Arche.Lessons.First.G1Motions.IsometryBetween.mix_eq]
  have h2 := (mid 2 (by norm_num [road, Fin.ext_iff]) (by norm_num [road, Fin.ext_iff])).symm.trans
    (mid 3 (by norm_num [road, Fin.ext_iff]) (by norm_num [road, Fin.ext_iff]))
  have h3 : P 2 = P 3 := vsub_left_cancel (smul_right_injective V (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (vadd_right_cancel _ h2))
  have h4 := h 2 3
  rw [h3, dist_self] at h4
  norm_num [road, Fin.ext_iff] at h4

/-- For four points with all distances 1, `|∑ t_i v_i|²` is half of
`(t_1 + t_2)² + (t_1 + t_3)² + (t_2 + t_3)²`. -/
theorem norm_sq_regular {P : Fin 4 → X} (h : ∀ i j, i ≠ j → dist (P i) (P j) = 1) (t : Fin 3 → ℝ) :
    ‖∑ i, t i • (P i.succ -ᵥ P 0)‖ ^ 2 =
      ((t 0 + t 1) ^ 2 + (t 0 + t 2) ^ 2 + (t 1 + t 2) ^ 2) / 2 := by
  have hg (i j : Fin 3) : gram (fun a b => dist (P a) (P b)) i j = if i = j then 1 else 1 / 2 := by
    simp only [gram]
    rw [h 0 _ (Fin.succ_ne_zero i).symm, h 0 _ (Fin.succ_ne_zero j).symm]
    split_ifs with hij
    · rw [hij, dist_self]; norm_num
    · rw [h _ _ fun e => hij (Fin.succ_injective _ e)]; norm_num
  rw [← sum_gram]
  simp only [hg, Fin.sum_univ_three, Fin.ext_iff]
  norm_num
  ring

theorem independent_regular {P : Fin 4 → X} (h : ∀ i j, i ≠ j → dist (P i) (P j) = 1) :
    Independent ℝ P := by
  refine Fintype.linearIndependent_iff.2 fun t ht => ?_
  have h1 := norm_sq_regular h t
  rw [ht, norm_zero] at h1
  have s1 := sq_nonneg (t 0 + t 1)
  have s2 := sq_nonneg (t 0 + t 2)
  have s3 := sq_nonneg (t 1 + t 2)
  have h01 : t 0 + t 1 = 0 := by nlinarith
  have h02 : t 0 + t 2 = 0 := by nlinarith
  have h12 : t 1 + t 2 = 0 := by nlinarith
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

end

theorem dist_corner (i j : Fin 4) (hij : i ≠ j) : dist (corner i) (corner j) = √2 := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | norm_num [corner, Fin.sum_univ_three, Real.dist_eq]

/-- The claim `m7`. `X` is any Euclidean space, of any dimension. -/
theorem certificate (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
    [NormedAddTorsor V X] :
    -- the distances along the roads satisfy all triangle inequalities
    (∀ p q r : Fin 4, road p r ≤ road p q + road q r) ∧
    -- no four points of `X` have these distances
    (¬ ∃ P : Fin 4 → X, ∀ i j, dist (P i) (P j) = road i j) ∧
    -- for points `P_0, ..., P_k` of `X` and `v_i = P_i - P_0` we have `g_ij = v_i · v_j`, and
    -- `∑ t_i t_j g_ij = |∑ t_i v_i|² ≥ 0`
    (∀ (k : ℕ) (P : Fin (k + 1) → X),
      (∀ i j, gram (fun a b => dist (P a) (P b)) i j = ⟪P i.succ -ᵥ P 0, P j.succ -ᵥ P 0⟫) ∧
      ∀ t : Fin k → ℝ,
        ∑ i, ∑ j, t i * t j * gram (fun a b => dist (P a) (P b)) i j =
          ‖∑ i, t i • (P i.succ -ᵥ P 0)‖ ^ 2 ∧
        0 ≤ ∑ i, ∑ j, t i * t j * gram (fun a b => dist (P a) (P b)) i j) ∧
    -- for the crossroads `g_ii = 1`, `g_ij = -1` for `i ≠ j`, and `t = (1, 1, 1)` gives `-3`
    ((∀ i j : Fin 3, gram road i j = if i = j then 1 else -1) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, (1 : ℝ) * 1 * gram road i j = -3) ∧
    -- if four points of `X` have all distances 1, the vectors from one of them to the others are
    -- linearly independent, so `X` does not have the dimension 2
    (∀ P : Fin 4 → X, (∀ i j, i ≠ j → dist (P i) (P j) = 1) →
      (LinearIndependent ℝ fun i : Fin 3 => P i.succ -ᵥ P 0) ∧ ¬ HasDim ℝ V 2) ∧
    -- in space the points `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, `(1,1,1)` have all distances `√2`, and
    -- divided by `√2` they have all distances 1
    ((∀ i j, i ≠ j → dist (corner i) (corner j) = √2) ∧
      ∀ i j, i ≠ j → dist ((√2)⁻¹ • corner i) ((√2)⁻¹ • corner j) = 1) := by
  have hg : ∀ i j : Fin 3, gram road i j = if i = j then 1 else -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [gram, road, Fin.ext_iff]
  refine ⟨?_, fun ⟨P, h⟩ => no_crossroads P h, fun k P => ⟨gram_eq P, fun t => ⟨sum_gram P t, ?_⟩⟩,
    ⟨hg, ?_⟩, fun P h => ⟨independent_regular h, fun hd => ?_⟩, dist_corner, fun i j hij => ?_⟩
  · intro p q r
    fin_cases p <;> fin_cases q <;> fin_cases r <;> norm_num [road, Fin.ext_iff]
  · rw [sum_gram]; positivity
  · simp only [hg, Fin.sum_univ_three, Fin.ext_iff]; norm_num
  · have := hd.1
    have h1 := (independent_regular h).fintype_card_le_finrank
    rw [hd.2, Fintype.card_fin] at h1
    omega
  · rw [dist_smul₀, dist_corner i j hij, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)

end Arche.Developments.SevenTrees.Claim7
