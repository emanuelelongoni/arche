import Arche.Lessons.Braids.SplitLink

/-! # A closed braid with four crossings -/

namespace Arche.Lessons.Braids.FourCrossings
open LaurentPolynomial Matrix Burau PolynomialSymmetry SplitLink LinkGroup Knots.Diagram

/-- The braid `(σ_1 σ_2⁻¹)²` with three strands. -/
def β : Braid 3 := (σ (n := 3) 0 * (σ (n := 3) 1)⁻¹) ^ 2

/-! ### Part (a) -/

lemma mat_zero : mat (n := 3) 0 = !![0, 1, 0; T 1, 1 - T 1, 0; 0, 0, 1] := by
  have e0 : lo (n := 3) 0 = 0 := rfl
  have e1 : hi (n := 3) 0 = 1 := rfl
  ext1 a b
  rw [Reverse.mat_apply, e0, e1]
  fin_cases a <;> fin_cases b <;> simp

lemma mat_one : matInv (n := 3) 1 = !![1, 0, 0; 0, 1 - T (-1), T (-1); 0, 1, 0] := by
  have e0 : lo (n := 3) 1 = 1 := rfl
  have e1 : hi (n := 3) 1 = 2 := rfl
  ext1 a b
  rw [Reverse.matInv_apply, e0, e1]
  fin_cases a <;> fin_cases b <;> simp

/-- The element `(1 - t)(1 - u)` with `u = t⁻¹`. -/
noncomputable def q : Λ := (1 - T 1) * (1 - T (-1))

lemma q_eq : q = 2 - T 1 - T (-1) := by rw [q]; linear_combination t_mul

/-- The matrix of `σ_1 σ_2⁻¹`. -/
lemma mat_C : (B 3 (σ (n := 3) 0 * (σ (n := 3) 1)⁻¹) : Mat 3) =
    !![0, 1 - T (-1), T (-1); T 1, q, T (-1) - 1; 0, 1, 0] := by
  have h : (1 - T 1) * T (-1) = (T (-1) - 1 : Λ) := by linear_combination -t_mul
  rw [B_mul, B_σ, B_σ_inv, mat_zero, mat_one]
  ext1 a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, q, h]

/-- The first two rows and columns of `B(β)`. -/
lemma mat_β : (B 3 β : Mat 3).submatrix (Fin.last 2).succAbove (Fin.last 2).succAbove =
    !![T 1 - 1, (1 - T (-1)) * q + T (-1); T 1 * q, q ^ 2 - q] := by
  have h := t_mul
  rw [β, pow_two, B_mul, mat_C, Matrix.mul_fin_three]
  ext1 a b
  fin_cases a <;> fin_cases b
  · change 0 * 0 + (1 - T (-1)) * T 1 + T (-1) * 0 = (T 1 - 1 : Λ)
    linear_combination -h
  · change 0 * (1 - T (-1)) + (1 - T (-1)) * q + T (-1) * 1 = (1 - T (-1)) * q + T (-1)
    ring
  · change T 1 * 0 + q * T 1 + (T (-1) - 1) * 0 = T 1 * q
    ring
  · change T 1 * (1 - T (-1)) + q * q + (T (-1) - 1) * 1 = q ^ 2 - q
    linear_combination -h + q_eq

lemma P_β : P (m := 2) β = -1 + 3 * T (-1) - T (-2) := by
  have h := minors (m := 2) β (Fin.last 2) (Fin.last 2)
  have e : (N β).submatrix (Fin.last 2).succAbove (Fin.last 2).succAbove =
      1 - !![T 1 - 1, (1 - T (-1)) * q + T (-1); T 1 * q, q ^ 2 - q] := by
    rw [← mat_β, N]
    ext1 a b
    simp [Matrix.one_apply]
  have s : (-1 : Λ) ^ ((Fin.last 2 : Fin 3) + (Fin.last 2 : Fin 3) : ℕ) *
      T (((2 : ℕ) : ℤ) - ((Fin.last 2 : Fin 3) : ℕ)) = 1 := by
    simp only [Fin.val_last, sub_self, T_zero, mul_one]; ring
  rw [s, one_mul, e, det_fin_two] at h
  have u : (T (-2) : Λ) = T (-1) ^ 2 := by rw [T_pow]; rfl
  -- the determinant is `(2 - t)(1 + p - p²) - tp((1 - u)p + u) = 2 - t + p - tp - p²`
  have step : P (m := 2) β = 2 - T 1 + q - T 1 * q - q ^ 2 := by
    rw [← h]
    simp
    linear_combination (q ^ 2 - q) * t_mul
  rw [step, q_eq, u]
  linear_combination (-1 : Λ) * t_mul

/-! ### Part (b) -/

/-- The value at `t = -1`, up to the sign, does not change under factors `±t^k`. -/
lemma Same.natAbs {n m : ℕ} {b : Braid (n + 1)} {c : Braid (m + 1)} (h : Same b c) :
    (ev (-1) (P b)).natAbs = (ev (-1) (P c)).natAbs := by
  obtain ⟨k, h | h⟩ := h <;> rw [h] <;> simp [Int.natAbs_mul]

lemma ev_β : ev (-1) (P (m := 2) β) = -5 := by
  rw [P_β]
  have e : ((-1 : ℤˣ) ^ (-2 : ℤ)) = 1 := by decide
  simp [e, show (3 : Λ) = 1 + 1 + 1 by norm_num]

lemma ev_circle : ev (-1) (P (1 : Braid (0 + 1))) = 1 := by
  have := minors (1 : Braid (0 + 1)) 0 0
  simp at this
  rw [← this, map_one]

lemma P_trefoil : P (m := 1) (TwoStrands.s1 ^ 3) = 1 - T 1 + T 2 := by
  have e : (T 2 : Λ) = T 1 ^ 2 := by rw [T_pow]; rfl
  rw [TwoStrands.P_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e]
  ring

lemma ev_trefoil : ev (-1) (P (m := 1) (TwoStrands.s1 ^ 3)) = 3 := by
  have e : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
  rw [P_trefoil, map_add, map_sub, map_one, ev_T, ev_T, e]; norm_num

lemma ev_mirror : (ev (-1) (P (m := 1) (TwoStrands.s1 ^ 3)⁻¹)).natAbs = 3 := by
  have h : ∀ k : ℤ, ev (-1) (((-1 : Λˣ) ^ k : Λˣ) : Λ) = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) := fun k => by
    have e : Units.map (ev (-1)).toMonoidHom (-1) = -1 := by ext; simp
    have := congrArg Units.val (map_zpow (Units.map (ev (-1)).toMonoidHom) (-1) k)
    rw [e] at this
    exact this
  rw [inverse, map_mul, map_mul, h, ev_T, ev_trefoil, Int.natAbs_mul, Int.natAbs_mul,
    Int.units_natAbs, Int.units_natAbs]
  rfl

lemma β_cycle : (p 3 β).IsCycleOn Set.univ := by
  have e : p 3 β = (Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹) ^ 2 := by
    rw [β, map_pow, map_mul, map_inv, p_σ, p_σ]; rfl
  refine ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun a _ b _ => ?_⟩
  have : ∀ a b : Fin 3, ∃ i : Fin 3,
      (((Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹) ^ 2) ^ i.val : Equiv.Perm (Fin 3)) a = b := by decide
  obtain ⟨i, hi⟩ := this a b
  exact ⟨i.val, by rw [e, zpow_natCast]; exact hi⟩

/-- The closed braid of the empty word with one strand is the circle without crossings. -/
lemma circle_chain (c : Piece 0 1 → ℕ) :
    Chain (closed (n := 1) c (Fin.elim0 : Fin 0 → Fin (1 - 1) × Bool)) circle := by
  have h : closed (n := 1) c (Fin.elim0 : Fin 0 → Fin (1 - 1) × Bool) =
      [.straight (wr c (0, 0)) (wr c (0, 0))] := rfl
  let e : Piece 0 1 ≃ Unit :=
    ⟨fun _ => (), fun _ => (0, 0), fun a => (by decide : ∀ a : Fin 1 × Fin 1, (0, 0) = a) a,
      fun _ => rfl⟩
  rw [h]
  exact (Chain.join _ []).trans (.rename [] e)

/-- `x.grp.braids.four-crossings.solution`. -/
theorem four_crossings :
    -- (a)
    (P (m := 2) β = -1 + 3 * T (-1) - T (-2) ∧
      P (m := 2) β = -T (-2) * (T 2 - 3 * T 1 + 1)) ∧
    -- (b) the closed braid has one component
    (p 3 β).IsCycleOn Set.univ ∧
    -- it is not the closed braid of `1 ∈ B_1`, a circle without crossings
    (Different β (1 : Braid 1) ∧
      ∀ (k : ℕ) (w : Fin k → Fin (3 - 1) × Bool) (u : Piece k 3 → ℕ), Jones.braid w = β →
        ¬ Chain (closed u w) circle) ∧
    -- it is not the closed braid of `σ_1³` or `σ_1⁻³` in `B_2`, a trefoil
    P (m := 1) (TwoStrands.s1 ^ 3) = 1 - T 1 + T 2 ∧
    Different β (TwoStrands.s1 ^ 3) ∧ Different β (TwoStrands.s1 ^ 3)⁻¹ := by
  have d1 : Different β (1 : Braid 1) := different (n := 2) (m := 0) fun h => by
    have := Same.natAbs h
    rw [ev_β, ev_circle] at this
    exact absurd this (by decide)
  refine ⟨⟨P_β, ?_⟩, β_cycle, ⟨d1, fun k w u hw h => ?_⟩, P_trefoil, ?_, ?_⟩
  · have e1 : (T (-2) : Λ) * T 2 = 1 := by rw [← T_add]; simp
    have e2 : (T (-2) : Λ) * T 1 = T (-1) := by rw [← T_add]; rfl
    rw [P_β]; linear_combination e1 - 3 * e2
  · exact d1.2 k 0 w Fin.elim0 u 0 hw rfl (h.trans (circle_chain 0).symm)
  · refine different (n := 2) (m := 1) fun h => ?_
    have := Same.natAbs h
    rw [ev_β, ev_trefoil] at this
    exact absurd this (by decide)
  · refine different (n := 2) (m := 1) fun h => ?_
    have := Same.natAbs h
    rw [ev_β, ev_mirror] at this
    exact absurd this (by decide)

end Arche.Lessons.Braids.FourCrossings
