import Arche.Lessons.ModulesPid.Smith

/-!
# Unknowns that can be divided

Certificate for `mod.grid.divisible.proof`.  A matrix over `R` acts on columns of elements of an
`R`-module `F`.  The diagonal form of the matrix leaves one unknown in each equation.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Grid.Divisible

open Matrix

section Ring
variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] {l m n : ℕ}

/-- Every element of `F` can be divided by every scalar except `0`. -/
def IsDivisible (R F : Type*) [CommRing R] [AddCommGroup F] [Module R F] : Prop :=
  ∀ a : R, a ≠ 0 → ∀ f : F, ∃ y : F, a • y = f

/-- The column `A y`, for a matrix `A` over `R` and a column `y` of elements of `F`. -/
def act (A : Matrix (Fin m) (Fin n) R) : (Fin n → F) →ₗ[R] (Fin m → F) where
  toFun y i := ∑ j, A i j • y j
  map_add' y z := by
    funext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    funext i
    simp [Finset.smul_sum, smul_comm c]

theorem act_apply (A : Matrix (Fin m) (Fin n) R) (y : Fin n → F) (i : Fin m) :
    act A y i = ∑ j, A i j • y j := rfl

/-- `(uA) y = u (A y)` for a row `u`. -/
theorem row_act (u : Fin m → R) (A : Matrix (Fin m) (Fin n) R) (y : Fin n → F) :
    ∑ i, u i • act A y i = ∑ j, (u ᵥ* A) j • y j := by
  simp only [act_apply, Finset.smul_sum, vecMul, dotProduct, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem act_mul (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (y : Fin n → F) :
    act (A * B) y = act A (act B y) := by
  funext i
  rw [act_apply A, row_act]
  rfl

theorem act_one (y : Fin n → F) : act (1 : Matrix (Fin n) (Fin n) R) y = y := by
  funext i
  simp [act_apply, Matrix.one_apply, ite_smul]

/-- A diagonal matrix: each equation has at most one unknown. -/
theorem act_diagonal {D : Matrix (Fin m) (Fin n) R} {a : Fin n → R}
    (hD : ∀ i j, D i j = if i.val = j.val then a j else 0) (z : Fin n → F) (i : Fin m) :
    act D z i = if h : i.val < n then a ⟨i, h⟩ • z ⟨i, h⟩ else 0 := by
  rw [act_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val, h⟩]
    · simp [hD]
    · intro j _ hj
      rw [hD, ite_eq_right (fun e => hj (Fin.ext e.symm)), zero_smul]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [hD, ite_eq_right (fun e : i.val = j.val => h (e ▸ j.isLt)), zero_smul]

/-- Step 1. The condition is necessary. -/
theorem necessary {A : Matrix (Fin m) (Fin n) R} {f : Fin m → F} {y : Fin n → F}
    (hy : act A y = f) (u : Fin m → R) (hu : u ᵥ* A = 0) : ∑ i, u i • f i = 0 := by
  rw [← hy, row_act, hu]
  simp

end Ring

variable {R F : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup F] [Module R F] {m n : ℕ}

/-- The diagonal form of a matrix, as proved for `mod.pid.smith`. -/
theorem diagonal_form (A : Matrix (Fin m) (Fin n) R) :
    ∃ (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R) (a : Fin n → R),
      IsUnit P ∧ IsUnit Q ∧ (∀ i j, i ≤ j → a i ∣ a j) ∧
      ∀ i j, (P * A * Q) i j = if i.val = j.val then a j else 0 :=
  ModulesPid.Smith.byFunctionals A

/-- Step 2. The condition is enough: solve `D z = P f` row by row and put `y = Q z`. -/
theorem enough (hF : IsDivisible R F) (A : Matrix (Fin m) (Fin n) R) (f : Fin m → F)
    (h : ∀ u : Fin m → R, u ᵥ* A = 0 → ∑ i, u i • f i = 0) : ∃ y : Fin n → F, act A y = f := by
  obtain ⟨P, Q, a, hP, hQ, -, hD⟩ := diagonal_form A
  -- a zero row of the diagonal form gives a row of `P` that kills `A`
  have zeroRow (i : Fin m) (hi : ∀ j, (P * A * Q) i j = 0) : act P f i = 0 := by
    have kill : (P i ᵥ* A) ᵥ* Q = 0 := by
      funext j
      rw [Matrix.vecMul_vecMul, Pi.zero_apply, ← hi j, Matrix.mul_assoc]
      rfl
    obtain ⟨Q', hQ'⟩ := hQ.exists_right_inv
    refine h (P i) ?_
    rw [← Matrix.vecMul_one (P i ᵥ* A), ← hQ', ← Matrix.vecMul_vecMul, kill, Matrix.zero_vecMul]
  -- one unknown at a time
  have one (j : Fin n) : ∃ z : F, ∀ hj : j.val < m, a j • z = act P f ⟨j, hj⟩ := by
    by_cases hj : j.val < m
    · by_cases ha : a j = 0
      · refine ⟨0, fun _ => ?_⟩
        rw [smul_zero, zeroRow]
        intro k
        rw [hD]
        split_ifs with e
        · rw [show k = j from Fin.ext e.symm, ha]
        · rfl
      · obtain ⟨z, hz⟩ := hF (a j) ha (act P f ⟨j, hj⟩)
        exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose z hz using one
  have solved : act (P * A * Q) z = act P f := by
    funext i
    rw [act_diagonal hD]
    split_ifs with hi
    · exact hz ⟨i, hi⟩ i.isLt
    · refine (zeroRow i fun j => ?_).symm
      rw [hD, ite_eq_right fun e : i.val = j.val => hi (e ▸ j.isLt)]
  obtain ⟨P', hP'⟩ := hP.exists_left_inv
  refine ⟨act Q z, ?_⟩
  rw [← act_one (R := R) (act A (act Q z)), ← hP', act_mul, ← act_mul A, ← act_mul P,
    ← Matrix.mul_assoc, solved, ← act_mul, hP', act_one]

/-- `mod.grid.divisible.proof`.  Let `F` be a divisible module over a principal ideal domain.  The
system `A y = f` has a solution in `F` if and only if `u f = 0` for every row `u` with `u A = 0`. -/
theorem divisible (hF : IsDivisible R F) (A : Matrix (Fin m) (Fin n) R) (f : Fin m → F) :
    (∃ y : Fin n → F, act A y = f) ↔ ∀ u : Fin m → R, u ᵥ* A = 0 → ∑ i, u i • f i = 0 :=
  ⟨fun ⟨_, hy⟩ => necessary hy, enough hF A f⟩

end Arche.Lessons.Next.N9Grid.Divisible
