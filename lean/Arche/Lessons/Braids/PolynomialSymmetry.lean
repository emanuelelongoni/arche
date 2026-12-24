import Arche.Lessons.Braids.Reverse
import Arche.Lessons.Braids.Garside
import TauCeti.LinearAlgebra.Charpoly.Permutation

/-! # The symmetry of the Alexander polynomial -/

namespace Arche.Lessons.Braids.PolynomialSymmetry
open LaurentPolynomial Matrix Burau Reverse

variable {n m : ℕ}

/-! ### Step 1 -/

/-- The invertible element `-t`. -/
noncomputable def mt : Λˣ := ⟨-T 1, -T (-1), by rw [neg_mul_neg, t_mul], by
  rw [neg_mul_neg, mul_comm, t_mul]⟩

/-- `(-t)^k = (-1)^k t^k`. -/
lemma mt_zpow (k : ℤ) : ((mt ^ k : Λˣ) : Λ) = (((-1 : Λˣ) ^ k : Λˣ) : Λ) * T k := by
  let tu : Λˣ := ⟨T 1, T (-1), t_mul, by rw [mul_comm, t_mul]⟩
  have e : mt = -1 * tu := by ext : 1; simp [mt, tu]
  have h : ∀ k : ℤ, ((tu ^ k : Λˣ) : Λ) = T k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [_root_.zpow_add_one, Units.val_mul, ih, T_add]
    | pred k ih => rw [_root_.zpow_sub_one, Units.val_mul, ih, T_sub]; rfl
  rw [e, mul_zpow, Units.val_mul, h]

/-- The block of `B(σ_i)` has the determinant `-t`: if its two rows are exchanged, the matrix becomes
triangular. -/
lemma det_mat (i : Fin (n - 1)) : (mat i).det = -T 1 := by
  have h := lo_ne_hi i
  have tri : ((mat i).submatrix (s i) id).IsUpperTriangular := by
    intro a b hab
    have hab : b < a := hab
    rw [submatrix_apply, id, mat_apply, s, Equiv.swap_apply_def]
    have hl : lo i < hi i := by simp [Fin.lt_def]
    split_ifs <;> first | rfl | (exfalso; subst_vars; first | exact lt_asymm hl hab | simp_all)
  have d := det_permute (s i) (mat i)
  rw [det_of_isUpperTriangular tri, s, Equiv.Perm.sign_swap h] at d
  have e : ∀ a, (mat i).submatrix (s i) id a a = if a = lo i then T 1 else 1 := by
    intro a
    rw [submatrix_apply, id, mat_apply, s, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [← s] at d
  simp only [e, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at d
  rw [d]; simp

/-- `det B(β) = (-t)^e`. -/
lemma det_B (b : Braid n) : (B n b : Mat n).det = (mt ^ e b : Λˣ) := by
  have : (Units.map (detMonoidHom (n := Fin n) (R := Λ))).comp (B n) =
      (zpowersHom Λˣ mt).comp (eHom n) := hom_ext fun i => by
    ext : 1
    change (B n (σ i) : Mat n).det = _
    rw [B_σ, det_mat]
    simp [eHom, mt]
  have := congrArg Units.val (DFunLike.congr_fun this b)
  exact this

/-- `det B̄(β) = (-t)^e`. -/
lemma det_red_B (b : Braid (m + 1)) :
    (red (B (m + 1) b : Mat (m + 1))).det = (mt ^ e b : Λˣ) := by
  rw [← det_B, det_red _ 1 (by rw [B_one, one_smul]), one_mul]

/-- Step 1. Part (b), with the factor `(-1)^{n-1} (-t)^{-e}`. -/
lemma inverse (b : Braid (m + 1)) :
    P b⁻¹ = (((-1 : Λˣ) ^ (e b + m) : Λˣ) : Λ) * T (-e b) * P b := by
  apply mul_left_cancel₀ (geom_ne_zero (m := m))
  have inv : red (B (m + 1) b⁻¹ : Mat (m + 1)) * red (B (m + 1) b : Mat (m + 1)) = 1 := by
    rw [← red_mul _ _ (B_one _), ← B_mul, inv_mul_cancel, map_one, Units.val_one, red_one]
  have h : 1 - red (B (m + 1) b⁻¹ : Mat (m + 1)) =
      -(red (B (m + 1) b⁻¹ : Mat (m + 1)) * (1 - red (B (m + 1) b : Mat (m + 1)))) := by
    rw [mul_sub, inv]; simp
  rw [← red_P, h, det_neg, det_mul, red_P, det_red_B, e_inv, mt_zpow, _root_.zpow_add, _root_.zpow_neg,
    Fintype.card_fin, _root_.zpow_natCast, Units.val_mul]
  have s1 : ((((-1 : Λˣ) ^ e b)⁻¹ : Λˣ) : Λ) = (((-1 : Λˣ) ^ e b : Λˣ) : Λ) := by
    rw [← _root_.inv_zpow]; simp
  rw [s1]; simp; ring

/-! ### Step 2 -/

/-- The braid `β'`: each `σ_i` is replaced by `σ_{n-i}`. -/
def prime (n : ℕ) : Braid n →* Braid n :=
  lift (fun i => σ i.rev)
    (fun i j h => (σ_far j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm)
    (fun i j h => (σ_near j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm)

@[simp] lemma prime_σ (i : Fin (n - 1)) : prime n (σ i) = σ i.rev := lift_σ ..

/-- `β' = Δ⁻¹ β Δ`. -/
lemma prime_eq (b : Braid n) : prime n b = (Garside.Δ n)⁻¹ * b * Garside.Δ n := by
  have : prime n = (MulAut.conj (Garside.Δ n)⁻¹).toMonoidHom := hom_ext fun i => by
    have := congrArg (toBraid n) (((Garside.garside n).2.2.1).1 i)
    rw [map_mul, map_mul, toBraid_pσ, toBraid_pσ] at this
    change σ i * Garside.Δ n = Garside.Δ n * σ i.rev at this
    rw [prime_σ]
    simp [mul_assoc, this]
  rw [this]; simp

/-- The substitution `t ↦ t⁻¹` in all entries. -/
noncomputable def bar (M : Mat n) : Mat n := M.map (invert (R := ℤ))

lemma bar_mul (A M : Mat n) : bar (A * M) = bar A * bar M :=
  Matrix.map_mul (f := (invert (R := ℤ)).toRingEquiv.toRingHom)

/-- `W M W` for the permutation matrix `W` that reverses the order of the coordinates. -/
def turn (M : Mat n) : Mat n := M.submatrix Fin.rev Fin.rev

lemma turn_mul (A M : Mat n) : turn (A * M) = turn A * turn M := by
  rw [turn, turn, turn]
  exact (submatrix_mul_equiv A M Fin.rev Fin.revPerm Fin.rev).symm

lemma lo_rev (i : Fin (n - 1)) : lo i.rev = (hi i).rev := by
  ext; simp only [lo_val, Fin.val_rev, hi_val]; omega

lemma hi_rev (i : Fin (n - 1)) : hi i.rev = (lo i).rev := by
  ext; simp only [lo_val, Fin.val_rev, hi_val]; omega

/-- The inverse of the block is the block with `t⁻¹` and with exchanged rows and columns. -/
lemma turn_mat (i : Fin (n - 1)) :
    matInv i = turn (bar (mat i.rev)) ∧ mat i = turn (bar (matInv i.rev)) := by
  have h := lo_ne_hi i
  constructor
  · ext1 a b
    rw [turn, submatrix_apply, bar, map_apply, mat_apply, matInv_apply, lo_rev, hi_rev]
    simp only [Fin.rev_inj]
    split_ifs <;> simp_all
  · ext1 a b
    rw [turn, submatrix_apply, bar, map_apply, mat_apply, matInv_apply, lo_rev, hi_rev]
    simp only [Fin.rev_inj]
    split_ifs <;> simp_all

/-- `B(β)⁻¹ = W B((β')^r)(t⁻¹) W`. -/
lemma B_inverse (b : Braid n) : (B n b⁻¹ : Mat n) = turn (bar (B n (rev (prime n b)))) := by
  induction b using braid_induction with
  | one =>
    simp only [inv_one, map_one, rev_one, Units.val_one]
    ext1 a b; simp [turn, bar, Matrix.one_apply, Fin.rev_inj, apply_ite]
  | gen i => rw [B_σ_inv, prime_σ, rev_σ, B_σ, (turn_mat i).1]
  | inv i => rw [inv_inv, map_inv, rev_inv, prime_σ, rev_σ, B_σ_inv, B_σ, (turn_mat i).2]
  | mul a b ha hb =>
    rw [_root_.mul_inv_rev, B_mul, ha, hb, map_mul, rev_mul, B_mul, bar_mul, turn_mul]

/-- `s_n(t⁻¹) = t^{1-n} s_n(t)`. -/
lemma geom_inv : invert (geom (m + 1)) = T (-(m : ℤ)) * geom (m + 1) := by
  rw [geom, map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [invert_T, ← T_add]; congr 1; omega

lemma invert_P (b : Braid (m + 1)) : T (-(m : ℤ)) * invert (P b) = P b⁻¹ := by
  have h : P (rev (prime (m + 1) b)) = P b := by
    rw [P_rev, prime_eq]
    simpa using P_conj b (Garside.Δ (m + 1))⁻¹
  have one : bar (B (m + 1) (rev (prime (m + 1) b)) : Mat (m + 1)) *ᵥ 1 = 1 := by
    funext a
    have := congrArg (invert (R := ℤ)) (congrFun (B_one (rev (prime (m + 1) b))) a)
    simpa [mulVec, dotProduct, bar, map_sum] using this
  have c : (B (m + 1) b⁻¹ : Mat (m + 1)).charpoly =
      (bar (B (m + 1) (rev (prime (m + 1) b)) : Mat (m + 1))).charpoly := by
    rw [B_inverse]
    exact charpoly_reindex Fin.revPerm (bar (B (m + 1) (rev (prime (m + 1) b)) : Mat (m + 1)))
  have d := det_of_charpoly (B_one _) one c
  have r : (1 - red (bar (B (m + 1) (rev (prime (m + 1) b)) : Mat (m + 1)))).det =
      invert (1 - red (B (m + 1) (rev (prime (m + 1) b)) : Mat (m + 1))).det := by
    have := (invert (R := ℤ)).toRingEquiv.toRingHom.map_det
      (1 - red (B (m + 1) (rev (prime (m + 1) b)) : Mat (m + 1)))
    refine Eq.trans ?_ this.symm
    congr 1
    ext1 j k
    simp [red_apply, bar, Matrix.one_apply, apply_ite]
  rw [r, red_P, red_P, h, map_mul, geom_inv] at d
  apply mul_left_cancel₀ (geom_ne_zero (m := m))
  rw [d]; ring

/-! ### Step 3 -/

/-- The value of a Laurent polynomial with integer coefficients at an invertible integer. -/
noncomputable def ev (u : ℤˣ) : Λ →+* ℤ := eval₂ (RingHom.id ℤ) u

@[simp] lemma ev_T (u : ℤˣ) (k : ℤ) : ev u (T k) = (u ^ k : ℤˣ) := by simp [ev]

/-- For `t = 1` the Burau matrix is the matrix of the permutation `p(β)`. -/
lemma B_at_one (b : Braid n) :
    (B n b : Mat n).map (ev 1) = permMatrixHom (R := ℤ) (p n b) := by
  have : (Units.map (ev 1).mapMatrix.toMonoidHom).comp (B n) =
      (permMatrixHom (R := ℤ)).toHomUnits.comp (p n) := hom_ext fun i => by
    ext1; ext1 a c
    change ev 1 ((B n (σ i) : Mat n) a c) = permMatrixHom (R := ℤ) (p n (σ i)) a c
    have h := lo_ne_hi i
    have e1 : ev 1 (T 1) = 1 := by rw [ev_T]; simp
    have e2 : ev 1 (1 - T 1) = 0 := by rw [map_sub, e1, map_one, sub_self]
    rw [B_σ, mat_apply, p_σ, permMatrixHom_apply, s_inv, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, s]
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj, Equiv.swap_apply_def]
    clear * - e1 e2 h
    split_ifs <;> grind
  have := congrArg Units.val (DFunLike.congr_fun this b)
  exact this

/-- The derivative at `1` of `∏ (X^l - 1)`. -/
lemma derivative_prod (M : Multiset ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (M.map fun d => (Polynomial.X ^ d - 1 : Polynomial ℤ)).prod)
      = if M.card = 1 then (M.sum : ℤ) else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons d M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul]
    rcases eq_or_ne M 0 with rfl | hM
    · simp [Polynomial.derivative_X_pow]
    · have : Polynomial.eval 1 (M.map fun d => (Polynomial.X ^ d - 1 : Polynomial ℤ)).prod = 0 := by
        obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hM
        obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hk
        simp
      have c : M.card + 1 ≠ 1 := by simpa using hM
      rw [Multiset.card_cons, ite_eq_right c]
      simp [this]

/-- Step 3. The value of `P_β` at `1`. -/
lemma at_one (b : Braid (m + 1)) :
    ev 1 (P b) = if (p (m + 1) b).fullCycleType.card = 1 then 1 else 0 := by
  set M := (B (m + 1) b : Mat (m + 1)).map (ev 1) with hM
  have one : M *ᵥ 1 = 1 := by
    funext a
    have := congrArg (ev 1) (congrFun (B_one b) a)
    simpa [mulVec, dotProduct, hM, map_sum] using this
  have c := charpoly_red M one
  rw [hM, B_at_one, charpoly_permMatrixHom] at c
  have d := congrArg (fun q => Polynomial.eval 1 (Polynomial.derivative q)) c
  simp only [derivative_prod, Polynomial.derivative_mul, Equiv.Perm.sum_fullCycleType] at d
  rw [← B_at_one, ← hM] at d
  have r : Polynomial.eval 1 (red M).charpoly = (m + 1) * ev 1 (P b) := by
    have g : ev 1 (geom (m + 1)) = m + 1 := by simp [geom]
    rw [← g, ← map_mul, ← red_P, eval_charpoly, RingHom.map_det]
    congr 1
    ext1 j k
    simp [red_apply, hM, Matrix.one_apply, apply_ite]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero,
    one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, sub_self, zero_mul, add_zero, r, Fintype.card_fin] at d
  have pos : (m + 1 : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ pos
  rw [← d]
  split_ifs <;> simp

/-- `grp.braids.polynomial-symmetry.proof`. A braid group with `n ≥ 1` strands is written as
`B_{m+1}`, so `m = n - 1`. -/
theorem polynomial_symmetry (m : ℕ) (b : Braid (m + 1)) :
    -- (a)
    invert (P b) = (((-1 : Λˣ) ^ (e b + m) : Λˣ) : Λ) * T (m - e b) * P b ∧
    -- (b)
    P b⁻¹ = (((-1 : Λˣ) ^ (e b + m) : Λˣ) : Λ) * T (-e b) * P b ∧
    -- (c)
    ((p (m + 1) b).IsCycleOn Set.univ → ev 1 (P b) = 1) ∧
    (¬ (p (m + 1) b).IsCycleOn Set.univ → ev 1 (P b) = 0) ∧
    -- the polynomial of a knot is not `0`
    ((p (m + 1) b).IsCycleOn Set.univ → P b ≠ 0) := by
  have key : (p (m + 1) b).IsCycleOn Set.univ ↔ (p (m + 1) b).fullCycleType.card = 1 := by
    rw [Multiset.card_eq_one]
    constructor
    · intro h
      exact ⟨_, (Equiv.Perm.fullCycleType_eq_singleton_iff _).2
        ⟨⟨0, fun y => h.2 (Set.mem_univ _) (Set.mem_univ y)⟩, rfl⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨⟨x, hx⟩, -⟩ := (Equiv.Perm.fullCycleType_eq_singleton_iff _).1 hk
      exact ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun y _ z _ => (hx y).symm.trans (hx z)⟩
  have c : (p (m + 1) b).IsCycleOn Set.univ → ev 1 (P b) = 1 := fun h => by
    rw [at_one, ite_eq_left (key.1 h)]
  refine ⟨?_, inverse b, c, fun h => by
    rw [at_one, ite_eq_right fun k => h (key.2 k)], fun h h0 => ?_⟩
  · have h := invert_P b
    rw [inverse] at h
    have t : (T (m : ℤ) : Λ) * T (-(m : ℤ)) = 1 := by rw [← T_add]; simp
    calc _ = T (m : ℤ) * (T (-(m : ℤ)) * invert (P b)) := by rw [← mul_assoc, t, one_mul]
      _ = _ := by rw [h, sub_eq_add_neg, T_add]; ring
  · have := c h
    rw [h0, map_zero] at this
    exact zero_ne_one this

end Arche.Lessons.Braids.PolynomialSymmetry
