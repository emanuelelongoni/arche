import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Arche.Lessons.MissingAlgebra.Linear.QRFactors

namespace Arche.Lessons.MissingAlgebra.Linear.QR
open Matrix Filter Topology
open Arche.Lessons.MissingAlgebra.Linear.TriangularPermutation
open Arche.Lessons.MissingAlgebra.Linear.QRFactors

variable {n : ℕ}

/-- The QR iteration that starts with `M`. The index is shifted by one: `A 0` is the `A₁` of the
prose. -/
structure Iteration (M : Matrix (Fin n) (Fin n) ℂ) (A Q R : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    Prop where
  start : A 0 = M
  unit : ∀ k, Unit' (Q k)
  pos : ∀ k, Pos (R k)
  split : ∀ k, A k = Q k * R k
  next : ∀ k, A (k + 1) = R k * Q k

/-- The iteration exists for every invertible matrix. -/
lemma exists_iteration {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) :
    ∃ A Q R, Iteration M A Q R := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => Nat.rec M (fun _ B => rf B * qf B) k
  have u (k) : IsUnit (A k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact (rf_pos ih).isUnit.mul (qf_unit ih).isUnit
  exact ⟨A, fun k => qf (A k), fun k => rf (A k), rfl, fun k => qf_unit (u k),
    fun k => rf_pos (u k), fun k => factor (u k), fun k => rfl⟩

/-- The iteration is unique. -/
lemma iteration_unique {M : Matrix (Fin n) (Fin n) ℂ} {A Q R A' Q' R'} (h : Iteration M A Q R)
    (h' : Iteration M A' Q' R') (k : ℕ) : A k = A' k ∧ Q k = Q' k ∧ R k = R' k := by
  have same (k) (e : A k = A' k) : Q k = Q' k ∧ R k = R' k :=
    unique (h.unit k) (h'.unit k) (h.pos k) (h'.pos k) ((h.split k).symm.trans (e.trans (h'.split k)))
  have e : A k = A' k := by
    induction k with
    | zero => exact h.start.trans h'.start.symm
    | succ k ih => rw [h.next, h'.next, (same k ih).1, (same k ih).2]
  exact ⟨e, same k e⟩

/-- Step 3, the products `Q₁ ⋯ Q_k`. -/
def qs (Q : ℕ → Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | k + 1 => qs Q k * Q k

/-- Step 3, the products `R_k ⋯ R₁`. -/
def rs (R : ℕ → Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | k + 1 => R k * rs R k

section Products
variable {M : Matrix (Fin n) (Fin n) ℂ} {A Q R : ℕ → Matrix (Fin n) (Fin n) ℂ}
  (h : Iteration M A Q R)
include h

lemma qs_unit (k) : Unit' (qs Q k) := by
  induction k with
  | zero => exact unit_one
  | succ k ih => exact ih.mul (h.unit k)

lemma rs_pos (k) : Pos (rs R k) := by
  induction k with
  | zero => exact pos_one
  | succ k ih => exact (h.pos k).mul ih

/-- Step 3, first claim. -/
lemma conj (k) : A k = (qs Q k)ᴴ * M * qs Q k := by
  induction k with
  | zero => simp [qs, h.start]
  | succ k ih =>
    have : A (k + 1) = (Q k)ᴴ * A k * Q k := by
      rw [h.next, h.split k, ← Matrix.mul_assoc (Q k)ᴴ, h.unit k, Matrix.one_mul]
    rw [this, ih, qs, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Step 3, second claim. -/
lemma power (k) : M ^ k = qs Q k * rs R k := by
  induction k with
  | zero => simp [qs, rs]
  | succ k ih =>
    have move : M * qs Q k = qs Q (k + 1) * R k := by
      calc M * qs Q k = qs Q k * ((qs Q k)ᴴ * M * qs Q k) := by
            rw [Matrix.mul_assoc _ M, ← Matrix.mul_assoc (qs Q k), (qs_unit h k).right,
              Matrix.one_mul]
        _ = _ := by rw [← conj h, h.split k, ← Matrix.mul_assoc]; rfl
    rw [pow_succ', ih, ← Matrix.mul_assoc, move, Matrix.mul_assoc]; rfl

end Products

/-- Entrywise convergence of matrices. -/
lemma tendsto_entries {F : ℕ → Matrix (Fin n) (Fin n) ℂ} {G : Matrix (Fin n) (Fin n) ℂ} :
    Tendsto F atTop (𝓝 G) ↔ ∀ i j, Tendsto (fun k => F k i j) atTop (𝓝 (G i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

/-- Step 4. `Λ^k L Λ^{-k} → 1`. -/
lemma squeeze {l : Fin n → ℂ} (anti : ∀ i j, i < j → ‖l j‖ < ‖l i‖) (nz : ∀ i, l i ≠ 0)
    {L : Matrix (Fin n) (Fin n) ℂ} (low : Lower L) (one : Ones L) :
    Tendsto (fun k => diagonal l ^ k * L * (diagonal fun i => (l i)⁻¹) ^ k) atTop (𝓝 1) := by
  rw [tendsto_entries]
  intro i j
  have e (k : ℕ) : (diagonal l ^ k * L * (diagonal fun i => (l i)⁻¹) ^ k) i j =
      L i j * (l i / l j) ^ k := by
    rw [diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul]
    simp only [Pi.pow_apply, div_eq_mul_inv, mul_pow]; ring
  simp only [e]
  rcases lt_trichotomy i j with t | rfl | t
  · simp [low i j t, Matrix.one_apply_ne t.ne]
  · simp [one i, div_self (nz i)]
  · rw [Matrix.one_apply_ne t.ne']
    have : ‖l i / l j‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (nz j))]; exact anti j i t
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).const_mul (L i j)

/-- An invertible upper triangular matrix is a diagonal matrix of phases times a positive one. -/
lemma phases {T : Matrix (Fin n) (Fin n) ℂ} (up : Upper T) (u : IsUnit T) :
    ∃ s : Fin n → ℂ, (∀ i, star (s i) * s i = 1) ∧ ∃ P, Pos P ∧ T = diagonal s * P := by
  have nz (i) : T i i ≠ 0 := by
    have d := (Matrix.isUnit_iff_isUnit_det T).mp u
    rw [det_of_isUpperTriangular (fun i j h => up i j h), isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff] at d
    exact d i (Finset.mem_univ i)
  have nn (i) : (‖T i i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (nz i)
  let s : Fin n → ℂ := fun i => T i i / ‖T i i‖
  have hs (i) : star (s i) * s i = 1 := by
    have sq : star (T i i) * T i i = (‖T i i‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    change star (T i i / ‖T i i‖) * (T i i / ‖T i i‖) = 1
    rw [star_div₀, show star (‖T i i‖ : ℂ) = ‖T i i‖ from Complex.conj_ofReal _,
      div_mul_div_comm, sq, ← pow_two, div_self (pow_ne_zero 2 (nn i))]
  refine ⟨s, hs, diagonal (fun i => star (s i)) * T, ⟨fun i j h => ?_, fun i => ?_⟩, ?_⟩
  · rw [diagonal_mul, up i j h, mul_zero]
  · have e : (diagonal (fun i => star (s i)) * T) i i = (‖T i i‖ : ℝ) := by
      rw [diagonal_mul]
      calc star (s i) * T i i = star (s i) * s i * ‖T i i‖ := by
            rw [mul_assoc, show s i * ‖T i i‖ = T i i from div_mul_cancel₀ _ (nn i)]
        _ = _ := by rw [hs, one_mul]
    rw [e]
    exact ⟨by simpa using nz i, by simp⟩
  · rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun i => s i * star (s i)) = 1 := funext fun i => by rw [mul_comm]; exact hs i
    rw [this]; simp

/-- Steps 4 to 6, for a factorisation `X⁻¹ = L P U` with the permutation `σ`. -/
lemma limit {M : Matrix (Fin n) (Fin n) ℂ} {A Q R : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h : Iteration M A Q R) {l : Fin n → ℂ} (anti : ∀ i j, i < j → ‖l j‖ < ‖l i‖)
    (nz : ∀ i, l i ≠ 0) {X L U : Matrix (Fin n) (Fin n) ℂ} {σ : Equiv.Perm (Fin n)}
    (hX : IsUnit X) (hM : M = X * diagonal l * X⁻¹) (low : Lower L) (one : Ones L) (up : Upper U)
    (uU : IsUnit U) (hi : X⁻¹ = L * σ.permMatrix ℂ * U) :
    (∀ i j, j < i → Tendsto (fun k => A k i j) atTop (𝓝 0)) ∧
      ∀ i, Tendsto (fun k => A k i i) atTop (𝓝 (l (σ⁻¹ i))) := by
  have dX := (Matrix.isUnit_iff_isUnit_det X).mp hX
  let P : Matrix (Fin n) (Fin n) ℂ := σ.permMatrix ℂ
  have PP : P * Pᵀ = 1 := by
    change σ.permMatrix ℂ * (σ.permMatrix ℂ)ᵀ = 1
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]; simp
  have PP' : Pᵀ * P = 1 := mul_eq_one_comm.mp PP
  have uP : IsUnit P := IsUnit.of_mul_eq_one _ PP
  -- `Λ' = P⁻¹ Λ P` has the same entries in another order.
  let l' : Fin n → ℂ := fun i => l (σ⁻¹ i)
  have swap : diagonal l * P = P * diagonal l' := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    change l i * (σ.permMatrix ℂ) i j = (σ.permMatrix ℂ) i j * l (σ⁻¹ j)
    by_cases t : σ i = j
    · subst t; simp [mul_comm]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, t]
  have swapk (k : ℕ) : diagonal l ^ k * P = P * diagonal l' ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, swap, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have inv (k : ℕ) : (diagonal fun i => (l i)⁻¹) ^ k * diagonal l ^ k = 1 := by
    rw [diagonal_pow, diagonal_pow, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    simp only [Pi.pow_apply]
    rw [← mul_pow, inv_mul_cancel₀ (nz i), one_pow]
  -- The factors `X P = Q R` of the first step.
  have uXP : IsUnit (X * P) := hX.mul uP
  let Q₀ := qf (X * P)
  let R₀ := rf (X * P)
  have q₀ : Unit' Q₀ := qf_unit uXP
  have r₀ : Pos R₀ := rf_pos uXP
  have f₀ : X * P = Q₀ * R₀ := factor uXP
  have dR := (Matrix.isUnit_iff_isUnit_det R₀).mp r₀.isUnit
  -- Step 4. `H k` is the `1 + F_k` of the prose.
  let G : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k =>
    diagonal l ^ k * L * (diagonal fun i => (l i)⁻¹) ^ k
  let H : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => Pᵀ * G k * P
  have limH : Tendsto H atTop (𝓝 1) := by
    have := ((squeeze anti nz low one).const_mul Pᵀ).mul_const P
    simpa [PP'] using this
  have powM (k : ℕ) : M ^ k = X * diagonal l ^ k * X⁻¹ := by
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv X dX]
    | succ k ih =>
      rw [pow_succ, ih, hM]
      calc X * diagonal l ^ k * X⁻¹ * (X * diagonal l * X⁻¹)
          = X * diagonal l ^ k * (X⁻¹ * X) * diagonal l * X⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul X dX, Matrix.mul_one, pow_succ]
                    simp only [Matrix.mul_assoc]
  have four (k : ℕ) : M ^ k = Q₀ * R₀ * H k * diagonal l' ^ k * U := by
    calc M ^ k = X * (diagonal l ^ k * L * 1 * P * U) := by
          rw [powM, hi]; simp only [Matrix.mul_assoc, Matrix.one_mul]; rfl
      _ = X * (G k * (diagonal l ^ k * P) * U) := by
          rw [← inv k]; simp only [G, Matrix.mul_assoc]
      _ = X * (1 * G k * (P * diagonal l' ^ k) * U) := by rw [swapk, Matrix.one_mul]
      _ = X * P * H k * diagonal l' ^ k * U := by
          rw [← PP]; simp only [H, Matrix.mul_assoc]
      _ = _ := by rw [f₀]
  -- Step 5.
  let W : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => R₀ * H k * R₀⁻¹
  have limW : Tendsto W atTop (𝓝 1) := by
    have := (limH.const_mul R₀).mul_const R₀⁻¹
    simpa [Matrix.mul_nonsing_inv R₀ dR] using this
  have unitH (k) : IsUnit (H k) := by
    have uD : IsUnit (diagonal l) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; exact fun i => (nz i).isUnit
    have uD' : IsUnit (diagonal fun i => (l i)⁻¹) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; exact fun i => (inv_ne_zero (nz i)).isUnit
    exact ((IsUnit.of_mul_eq_one _ PP').mul
      (((uD.pow k).mul (lower_unit low one)).mul (uD'.pow k))).mul uP
  have unitW (k) : IsUnit (W k) :=
    (r₀.isUnit.mul (unitH k)).mul (Matrix.isUnit_nonsing_inv_iff.mpr r₀.isUnit)
  let Q' : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => qf (W k)
  have limQ : Tendsto Q' atTop (𝓝 1) := (tendsto_factors limW).1
  have five (k : ℕ) : ∃ s : Fin n → ℂ, (∀ i, star (s i) * s i = 1) ∧
      qs Q k = Q₀ * Q' k * diagonal s := by
    let T := rf (W k) * R₀ * diagonal l' ^ k * U
    have dk : Upper (diagonal l' ^ k) := by
      rw [diagonal_pow]; exact fun i j t => diagonal_apply_ne _ t.ne'
    have udk : IsUnit (diagonal l' ^ k) := by
      refine IsUnit.pow k ?_
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; exact fun i => (nz _).isUnit
    have upT : Upper T :=
      upper_mul (upper_mul (upper_mul (rf_pos (unitW k)).1 r₀.1) dk) up
    have uT : IsUnit T := (((rf_pos (unitW k)).isUnit.mul r₀.isUnit).mul udk).mul uU
    obtain ⟨s, hs, P', pP, eT⟩ := phases upT uT
    refine ⟨s, hs, ?_⟩
    have us : Unit' (diagonal s) := by
      unfold Unit'
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext hs)
    have whole : M ^ k = Q₀ * Q' k * diagonal s * P' := by
      calc M ^ k = Q₀ * W k * R₀ * diagonal l' ^ k * U := by
            rw [four]
            simp only [W, Matrix.mul_assoc]
            rw [Matrix.nonsing_inv_mul_cancel_left _ _ dR]
        _ = Q₀ * (qf (W k) * rf (W k)) * R₀ * diagonal l' ^ k * U := by rw [← factor (unitW k)]
        _ = Q₀ * Q' k * T := by simp only [Q', T, Matrix.mul_assoc]
        _ = _ := by rw [eT]; simp only [Matrix.mul_assoc]
    exact (unique (qs_unit h k) ((q₀.mul (qf_unit (unitW k))).mul us) (rs_pos h k) pP
      ((power h k).symm.trans whole)).1
  -- Step 6.
  let B := Q₀ᴴ * M * Q₀
  have hB : B = R₀ * diagonal l' * R₀⁻¹ := by
    have eQ : Q₀ = X * P * R₀⁻¹ := by
      rw [f₀, Matrix.mul_nonsing_inv_cancel_right _ _ dR]
    have MQ : M * Q₀ = Q₀ * (R₀ * diagonal l' * R₀⁻¹) := by
      calc M * Q₀ = X * diagonal l * (X⁻¹ * X) * P * R₀⁻¹ := by
            conv_lhs => rw [eQ, hM]
            simp only [Matrix.mul_assoc]
        _ = X * (diagonal l * P) * R₀⁻¹ := by
            rw [Matrix.nonsing_inv_mul X dX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = X * P * diagonal l' * R₀⁻¹ := by rw [swap]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [f₀]; simp only [Matrix.mul_assoc]
    change Q₀ᴴ * M * Q₀ = _
    rw [Matrix.mul_assoc, MQ, ← Matrix.mul_assoc, q₀, Matrix.one_mul]
  have dU : Upper (diagonal l') := fun i j t => diagonal_apply_ne _ t.ne'
  have upB : Upper B := hB ▸ upper_mul (upper_mul r₀.1 dU) r₀.inv.1
  have diagB (i) : B i i = l' i := by
    rw [hB, upper_mul_diag (upper_mul r₀.1 dU) r₀.inv.1, upper_mul_diag r₀.1 dU, diagonal_apply_eq,
      mul_right_comm, ← upper_mul_diag r₀.1 r₀.inv.1, Matrix.mul_nonsing_inv R₀ dR, one_apply_eq,
      one_mul]
  let C : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => (Q' k)ᴴ * B * Q' k
  have limC : Tendsto C atTop (𝓝 B) := by
    have star := ((continuous_id.matrix_conjTranspose).tendsto (1 : Matrix (Fin n) (Fin n) ℂ)).comp
      limQ
    have := (star.mul_const B).mul limQ
    simpa using this
  -- The phases multiply each entry by a number of absolute value `1`.
  have entry (k : ℕ) : ∃ s : Fin n → ℂ, (∀ i, star (s i) * s i = 1) ∧
      ∀ i j, A k i j = star (s i) * C k i j * s j := by
    obtain ⟨s, hs, e⟩ := five k
    refine ⟨s, hs, fun i j => ?_⟩
    have : A k = diagonal (star s) * C k * diagonal s := by
      rw [conj h, e, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose]
      simp only [C, B, Matrix.mul_assoc]
    rw [this, mul_diagonal, diagonal_mul]; rfl
  have entries := tendsto_entries.mp limC
  constructor
  · intro i j t
    have zero := (entries i j).norm
    rw [upB i j t, norm_zero] at zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine zero.congr fun k => ?_
    obtain ⟨s, hs, e⟩ := entry k
    have ns (i) : ‖s i‖ = 1 := by
      have := congrArg norm (hs i)
      rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (s i)]
    rw [e, norm_mul, norm_mul, norm_star, ns, ns, one_mul, mul_one]
  · intro i
    have := entries i i
    rw [diagB] at this
    refine this.congr fun k => ?_
    obtain ⟨s, hs, e⟩ := entry k
    rw [e, mul_right_comm, hs, one_mul]

/-- The example of the remarks, for the last sentence of the statement: the entry above the diagonal
is `(-1)^k`. -/
lemma oscillates {A Q R : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Iteration !![-2, 1; 0, 1] A Q R) (k : ℕ) : A k = !![-2, (-1) ^ k; 0, 1] := by
  have model : Iteration !![-2, 1; 0, 1] (fun k => !![-2, (-1) ^ k; 0, 1])
      (fun _ => !![-1, 0; 0, 1]) (fun k => !![2, -(-1) ^ k; 0, 1]) := by
    refine ⟨by simp, fun k => ?_, fun k => ⟨?_, ?_⟩, fun k => ?_, fun k => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j t; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  exact (iteration_unique h model k).1

lemma noLimit : ¬ ∃ a : ℂ, Tendsto (fun k : ℕ => (-1 : ℂ) ^ k) atTop (𝓝 a) := by
  rintro ⟨a, h⟩
  have e := h.comp (tendsto_id.const_mul_atTop' (two_pos : (0 : ℕ) < 2))
  have o := h.comp ((tendsto_add_atTop_nat 1).comp
    (tendsto_id.const_mul_atTop' (two_pos : (0 : ℕ) < 2)))
  have e' : a = 1 := tendsto_nhds_unique e (by
    refine tendsto_const_nhds.congr fun k => ?_
    simp [pow_mul])
  have o' : a = -1 := tendsto_nhds_unique o (by
    refine tendsto_const_nhds.congr fun k => ?_
    simp [pow_mul, pow_succ])
  rw [e'] at o'
  norm_num at o'

open Module.End in
/-- lin.further.qr.proof. The factors exist and are unique, the iteration exists, all its matrices
are unitarily equivalent to `M`, and (a), (b) and (c) hold. The eigenvalues are given as `n` numbers
with strictly decreasing absolute values, none of them zero. The last clause shows by an example that
the entries above the diagonal need not converge. -/
theorem qr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ)
    (eig : ∀ i, HasEigenvalue (Matrix.toLin' M) (l i)) (anti : ∀ i j, i < j → ‖l j‖ < ‖l i‖)
    (nz : ∀ i, l i ≠ 0) :
    (∀ N : Matrix (Fin n) (Fin n) ℂ, IsUnit N →
      ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
        Unit' p.1 ∧ Pos p.2 ∧ N = p.1 * p.2) ∧
    (∃ A Q R, Iteration M A Q R) ∧
    (∀ A Q R, Iteration M A Q R →
      (∀ k, ∃ W, Unit' W ∧ A k = Wᴴ * M * W) ∧
      (∀ i j, j < i → Tendsto (fun k => A k i j) atTop (𝓝 0)) ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Tendsto (fun k => A k i i) atTop (𝓝 (l (π i)))) ∧
      ∀ X : Matrix (Fin n) (Fin n) ℂ, IsUnit X → M = X * diagonal l * X⁻¹ →
        (∀ (k : ℕ) (hk : k ≤ n), IsUnit (X⁻¹.submatrix (Fin.castLE hk) (Fin.castLE hk))) →
        ∀ i, Tendsto (fun k => A k i i) atTop (𝓝 (l i))) ∧
    ((∀ i, HasEigenvalue (Matrix.toLin' !![(-2 : ℂ), 1; 0, 1]) (![-2, 1] i)) ∧
      ∀ A Q R, Iteration !![-2, 1; 0, 1] A Q R →
        ¬ ∃ a, Tendsto (fun k => A k 0 1) atTop (𝓝 a)) := by
  -- Eigenvectors for different eigenvalues are independent, so `M = X Λ X⁻¹`.
  have inj : Function.Injective l := by
    intro i j e
    by_contra ne
    rcases lt_or_gt_of_ne ne with t | t
    · exact (anti _ _ t).ne (by rw [e])
    · exact (anti _ _ t).ne (by rw [e])
  choose x hx using fun i => (eig i).exists_hasEigenvector
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x j i
  have hX : IsUnit X := Matrix.linearIndependent_col_iff_isUnit.mp
    (eigenvectors_linearIndependent' (Matrix.toLin' M) l inj x hx)
  have dX := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have MX : M * X = X * diagonal l := by
    ext i j
    rw [mul_diagonal]
    have : (M *ᵥ x j) i = (l j • x j) i := congrFun (hx j).apply_eq_smul i
    change (M *ᵥ x j) i = x j i * l j
    rw [this, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM : M = X * diagonal l * X⁻¹ := by
    rw [← MX, Matrix.mul_nonsing_inv_cancel_right _ _ dX]
  have uM : IsUnit M := by
    rw [hM]
    refine (hX.mul ?_).mul (Matrix.isUnit_nonsing_inv_iff.mpr hX)
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; exact fun i => (nz i).isUnit
  refine ⟨fun N hN => ⟨(qf N, rf N), ⟨qf_unit hN, rf_pos hN, factor hN⟩, ?_⟩,
    exists_iteration uM, fun A Q R h => ⟨fun k => ⟨_, qs_unit h k, conj h k⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨Q, R⟩ ⟨q, r, e⟩
    obtain ⟨a, b⟩ := unique q (qf_unit hN) r (rf_pos hN) (e.symm.trans (factor hN))
    exact Prod.ext a b
  · obtain ⟨L, σ, U, low, one, up, uU, e⟩ :=
      (triangularPermutation X⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr hX)).1
    have both := limit h anti nz hX hM low one up uU e
    refine ⟨both.1, ⟨σ⁻¹, both.2⟩, fun Y hY hMY blocks => ?_⟩
    obtain ⟨L, U, low, one, up, uU, e⟩ :=
      (triangularPermutation Y⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr hY)).2 blocks
    have := (limit (σ := 1) h anti nz hY hMY low one up uU (by simpa using e)).2
    simpa using this
  · intro i
    fin_cases i
    · refine hasEigenvalue_of_hasEigenvector (x := ![1, 0]) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
      · ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct]
      · intro e; simpa using congrFun e 0
    · refine hasEigenvalue_of_hasEigenvector (x := ![1, 3]) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
      · ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct]; norm_num
      · intro e; simpa using congrFun e 0
  · rintro A Q R h ⟨a, ha⟩
    refine noLimit ⟨a, ha.congr fun k => ?_⟩
    rw [oscillates h k]; simp

end Arche.Lessons.MissingAlgebra.Linear.QR
