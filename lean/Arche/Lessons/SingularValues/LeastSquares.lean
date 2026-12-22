import Mathlib
open LinearMap RCLike Matrix
open scoped InnerProductSpace Matrix
namespace Arche.Lessons.SingularValues.LeastSquares
variable {K : Type*} [RCLike K] {n m : ℕ}
local notation "V" => EuclideanSpace K (Fin n)
local notation "W" => EuclideanSpace K (Fin m)

def Best (A : V →ₗ[K] W) (b : W) (x : V) :=
  ∀ y, ‖A x - b‖ ≤ ‖A y - b‖

def Result (A : V →ₗ[K] W) (b : W) :=
  (∀ x, Best A b x ↔ A.adjoint (A x) = A.adjoint b) ∧
  (∃ x, Best A b x) ∧ ∀ x y, Best A b x → Best A b y → A x = A y

/-- lin.svd.least-squares.proof-by-projection -/
theorem projection (M : Matrix (Fin m) (Fin n) K) (b : W) :
    Result M.toEuclideanLin b := by
  let A := M.toEuclideanLin
  obtain ⟨c, hc, d, hd, hb⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := A.range) b
  obtain ⟨z, hz⟩ := hc
  have inside (y : V) : A y - c ∈ A.range :=
    A.range.sub_mem ⟨y,rfl⟩ ⟨z,hz⟩
  have splitErr (y : V) : ‖A y - b‖^2 = ‖A y - c‖^2 + ‖d‖^2 := by
    rw [hb, ← sub_sub, norm_sub_sq (𝕜 := K), hd _ (inside y)]
    simp
  have step1 (x : V) : Best A b x ↔ A x = c := by
    constructor
    · intro h
      have t := pow_le_pow_left₀ (norm_nonneg _) (h z) 2
      rw [splitErr, splitErr, hz, sub_self, norm_zero] at t
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (A x - c)]))
    · intro h y
      nlinarith [splitErr x, splitErr y, show ‖A x - c‖ = 0 by simp [h],
        norm_nonneg (A y - b), sq_nonneg ‖A y - c‖]
  have step2 (x : V) : A x = c ↔ A.adjoint (A x) = A.adjoint b := by
    have foot : A x = c ↔ A x - b ∈ A.rangeᗮ := by
      rw [hb, ← sub_sub]
      constructor
      · intro h
        simpa [h] using A.rangeᗮ.neg_mem hd
      · intro h
        have u := A.rangeᗮ.add_mem h hd
        rw [sub_add_cancel] at u
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (u _ (inside x)))
    rw [foot, A.orthogonal_range, mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun x => (step1 x).trans (step2 x), ⟨z,(step1 z).mpr hz⟩,
    fun x y h k => ((step1 x).mp h).trans ((step1 y).mp k).symm⟩

/-- lin.svd.least-squares.proof-by-completing-the-square -/
theorem square (M : Matrix (Fin m) (Fin n) K) (b : W) :
    Result M.toEuclideanLin b := by
  let A := M.toEuclideanLin
  let g (x : V) := A.adjoint (A x - b)
  have expand (x h : V) : ‖A (x+h) - b‖^2 =
      ‖A x - b‖^2 + 2 * re ⟪g x,h⟫_K + ‖A h‖^2 := by
    unfold g
    rw [map_add, add_sub_right_comm, norm_add_sq (𝕜 := K), adjoint_inner_left]
  have sufficesEq (x : V) (e : A.adjoint (A x) = A.adjoint b) :
      Best A b x ∧ ∀ y, Best A b y → A x = A y := by
    have add (y : V) := expand x (y-x)
    simp only [add_sub_cancel, g, map_sub, e, sub_self, inner_zero_left, map_zero,
      mul_zero, add_zero] at add
    constructor
    · intro y
      nlinarith [add y, sq_nonneg ‖A y - A x‖, norm_nonneg (A y - b)]
    · intro y h
      apply Eq.symm
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith [add y, pow_le_pow_left₀ (norm_nonneg _) (h x) 2, norm_nonneg (A y - A x)]
  have necessary (x : V) (h : Best A b x) : A.adjoint (A x) = A.adjoint b := by
    have small (ε : ℝ) (he : 0 < ε) : 2 * ‖g x‖^2 ≤ ε * ‖A (g x)‖^2 := by
      have t := pow_le_pow_left₀ (norm_nonneg _) (h (x + (↑(-ε) : K) • g x)) 2
      rw [expand, inner_smul_right, inner_self_eq_norm_sq_to_K, ← ofReal_pow,
        ← ofReal_mul, ofReal_re, map_smul, norm_smul, norm_ofReal, abs_neg, abs_of_pos he] at t
      apply le_of_mul_le_mul_left _ he
      nlinarith
    have z : g x = 0 := by
      by_contra hn
      have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
      have hd : 0 < ‖A (g x)‖^2 + 1 := by positivity
      have t := small (‖g x‖^2 / (‖A (g x)‖^2 + 1)) (div_pos hp hd)
      rw [div_mul_eq_mul_div, le_div_iff₀ hd] at t
      nlinarith [mul_nonneg hp.le (sq_nonneg ‖A (g x)‖)]
    simpa [g, map_sub, sub_eq_zero] using z
  have existsEq : A.adjoint b ∈ (A.adjoint ∘ₗ A).range := by
    have self : (A.adjoint ∘ₗ A).adjoint = A.adjoint ∘ₗ A := by simp [adjoint_comp]
    rw [← show (A.adjoint ∘ₗ A).kerᗮ = (A.adjoint ∘ₗ A).range by
      rw [orthogonal_ker, self]]
    intro w hw
    change A.adjoint (A w) = 0 at hw
    have z : A w = 0 := inner_self_eq_zero.mp (by rw [← adjoint_inner_right, hw, inner_zero_right])
    rw [adjoint_inner_right, z, inner_zero_left]
  obtain ⟨x,hx⟩ := existsEq
  exact ⟨fun y => ⟨necessary y, fun e => (sufficesEq y e).1⟩,
    ⟨x,(sufficesEq x hx).1⟩, fun y z hy => (sufficesEq y (necessary y hy)).2 z⟩


/-- lin.svd.eg-line-through-points -/
theorem line :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1,0;1,1;1,2]
    let b : EuclideanSpace ℝ (Fin 3) := !₂[0,1,1]
    (¬ ∃ x, A.toEuclideanLin x = b) ∧
    Aᵀ * A = !![3,3;3,5] ∧ Aᵀ *ᵥ b.ofLp = ![2,3] ∧
    (∀ x, Best A.toEuclideanLin b x ↔ x = !₂[1/6,1/2]) ∧
    let r := b - A.toEuclideanLin !₂[1/6,1/2]
    r = !₂[-1/6,1/3,-1/6] ∧ Aᵀ *ᵥ r.ofLp = 0 := by
  intro A b
  have formula (x : EuclideanSpace ℝ (Fin 2)) :
      A.toEuclideanLin x = !₂[x 0,x 0+x 1,x 0+2*x 1] := by
    change WithLp.toLp 2 (A *ᵥ x.ofLp) = _
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have no : ¬ ∃ x, A.toEuclideanLin x = b := by
    rintro ⟨x,h⟩
    rw [formula] at h
    have e (i : Fin 3) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
    have u := e 0
    have v := e 1
    have w := e 2
    norm_num [b] at u v w
    linarith
  have gram : Aᵀ * A = !![3,3;3,5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ]
  have rhs : Aᵀ *ᵥ b.ofLp = ![2,3] := by
    ext i
    fin_cases i <;> norm_num [A,b,mulVec,dotProduct,Fin.sum_univ_succ]
  refine ⟨no,gram,rhs,?_,?_⟩
  · intro x
    rw [(projection A b).1, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x.ofLp) = WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp) ↔ _
    rw [mulVec_mulVec,gram,rhs]
    constructor
    · intro h
      have e (i : Fin 2) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h
      have u := e 0
      have v := e 1
      norm_num [mulVec,dotProduct,Fin.sum_univ_two] at u v
      ext i
      fin_cases i <;> norm_num <;> linarith
    · rintro rfl
      ext i
      fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]
  · dsimp only
    rw [formula]
    constructor <;> ext i <;> fin_cases i <;>
      norm_num [A,b,mulVec,dotProduct,Fin.sum_univ_succ]

end Arche.Lessons.SingularValues.LeastSquares
