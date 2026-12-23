import Arche.Lessons.ConvexBodies.Distance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Set Metric
open scoped RealInnerProductSpace
namespace Arche.Lessons.ConvexBodies.CubeDistance
open Distance (d distortion)

variable {n : ℕ}

/-- The space `ℝⁿ` with the Euclidean length. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The sign `1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-! Step 1. -/

/-- Changing the sign `ε_i` pairs the choices with opposite values. -/
lemma mixed_sum {i j : Fin n} (h : i ≠ j) : ∑ ε : Fin n → Bool, sgn (ε i) * sgn (ε j) = 0 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun ε => Function.update ε i (!ε i)
  have inv : Function.Involutive flip := by
    intro ε
    simp [flip]
  have e := (inv.bijective).sum_comp (fun ε : Fin n → Bool => sgn (ε i) * sgn (ε j))
  have e' (ε : Fin n → Bool) :
      sgn (flip ε i) * sgn (flip ε j) = -(sgn (ε i) * sgn (ε j)) := by
    simp [flip, Function.update_of_ne h.symm, sgn_not]
  simp only [e', Finset.sum_neg_distrib] at e
  linarith

lemma sign_sum (i j : Fin n) :
    ∑ ε : Fin n → Bool, sgn (ε i) * sgn (ε j) = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_sq]
  · exact mixed_sum h

lemma square (c : Fin n → ℝ) (a : Fin n → V n) :
    ‖∑ i, c i • a i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪a i, a j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- The mean over all signs. -/
lemma mean (a : Fin n → V n) :
    (∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • a i‖ ^ 2) / 2 ^ n = ∑ i, ‖a i‖ ^ 2 := by
  rw [div_eq_iff (by positivity), Finset.sum_mul]
  simp only [square]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sign_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, real_inner_self_eq_norm_sq]
  ring

lemma long_sum (a : Fin n → V n) :
    ∃ ε : Fin n → Bool, ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, sgn (ε i) • a i‖ ^ 2 := by
  by_contra! h
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun ε _ => h ε
  rw [← mean a] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  rw [mul_div_cancel₀ _ (by positivity)] at this
  exact lt_irrefl _ this

/-! Step 2. -/

lemma signs_norm (hn : 1 ≤ n) (ε : Fin n → Bool) : ‖fun i => sgn (ε i)‖ = 1 := by
  have h (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (h _).le
  · exact (h (ε ⟨0, hn⟩)).symm.trans_le (norm_le_pi_norm (fun i => sgn (ε i)) ⟨0, hn⟩)

lemma lower (hn : 1 ≤ n) (T : (Fin n → ℝ) ≃L[ℝ] V n) : √n ≤ distortion T := by
  have : Nontrivial (V n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero (by omega))
  -- the normalisation `‖T⁻¹‖ = 1`
  obtain ⟨S, h1, h2⟩ := Distance.normalise T.symm
  rw [Distance.distortion_symm] at h2
  let U := S.symm
  have low (x : Fin n → ℝ) : ‖x‖ ≤ ‖U x‖ := by
    simpa [U] using (S : V n →L[ℝ] (Fin n → ℝ)).le_of_opNorm_le h1.le (S.symm x)
  have up (x : Fin n → ℝ) : ‖U x‖ ≤ distortion T * ‖x‖ :=
    (U : (Fin n → ℝ) →L[ℝ] V n).le_of_opNorm_le h2.le x
  have unit (i : Fin n) : 1 ≤ ‖U (Pi.single i 1)‖ := by
    refine le_trans ?_ (low (Pi.single i 1))
    simpa using norm_le_pi_norm (Pi.single i 1 : Fin n → ℝ) i
  obtain ⟨ε, hε⟩ := long_sum fun i => U (Pi.single i 1)
  have e : ∑ i, sgn (ε i) • U (Pi.single i 1) = U fun i => sgn (ε i) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hn' : (n : ℝ) ≤ ∑ i, ‖U (Pi.single i 1)‖ ^ 2 := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ (unit i)
  rw [e] at hε
  have hu := up fun i => sgn (ε i)
  rw [signs_norm hn, mul_one] at hu
  exact (Real.sqrt_le_left (norm_nonneg _)).mpr (hn'.trans hε) |>.trans hu

/-! Step 3. -/

lemma identity_bounds (x : Fin n → ℝ) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : V n)‖ ∧ ‖(WithLp.toLp 2 x : V n)‖ ≤ √n * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  · rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = n * ‖x‖ ^ 2 := by simp

/-- geo.convex-bodies.cube-distance.proof. The norm of `Fin n → ℝ` is the largest `|x_i|`, its
unit ball is the cube, and its distance from the Euclidean length is `√n`. -/
theorem cube_distance (n : ℕ) (hn : 1 ≤ n) :
    (∀ x : Fin n → ℝ, IsGreatest (range fun i => |x i|) ‖x‖) ∧
    closedBall (0 : Fin n → ℝ) 1 = {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1} ∧
    d (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)) = √n := by
  have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => |x i|
    exact ⟨i, le_antisymm (norm_le_pi_norm x i)
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hi)⟩
  · rintro _ ⟨i, rfl⟩
    exact norm_le_pi_norm x i
  · ext x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact forall_congr' fun i => abs_le
  · have : Nontrivial (Fin n → ℝ) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero (by omega))
    have : Nonempty ((Fin n → ℝ) ≃L[ℝ] V n) := ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm⟩
    exact le_antisymm (Distance.d_le_of_bounds (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
      identity_bounds) (le_ciInf (lower hn))

end Arche.Lessons.ConvexBodies.CubeDistance
