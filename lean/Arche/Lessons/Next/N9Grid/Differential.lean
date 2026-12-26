import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.Basic
import Arche.Lessons.Next.N9Grid.SequencesFunctions

/-!
# One sign, and one equation too many

Certificate for `x.mod.grid.differential.solution`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Grid.Differential

open Polynomial Module Matrix Constants Divisible SequencesFunctions
open LinearOde.ConstantCoefficients (smooth D)
open scoped ContDiff

/-! ### Step 1: two equations for two functions -/

/-- The matrix of the system `x'' + x + y'' = 0`, `x'' + y'' + y = 0`. -/
def pair : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X ^ 2 + 1, X ^ 2; X ^ 2, X ^ 2 + 1]

theorem pair_det : pair.det = 2 * X ^ 2 + 1 := by
  rw [pair, Matrix.det_fin_two_of]
  ring

theorem pair_degree : pair.det.natDegree = 2 := by
  rw [pair_det, show (2 : ℂ[X]) = C 2 from rfl]
  compute_degree!

/-- The pairs of smooth functions with `x'' + x + y'' = 0` and `x'' + y'' + y = 0`. -/
def pairSpace : Submodule ℂ (smooth × smooth) where
  carrier := {p | D (D p.1) + p.1 + D (D p.2) = 0 ∧ D (D p.1) + D (D p.2) + p.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
    constructor
    · rw [← add_zero (0 : smooth)]
      nth_rw 1 [← h₁]
      rw [← k₁]
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    · rw [← add_zero (0 : smooth)]
      nth_rw 1 [← h₂]
      rw [← k₂]
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  smul_mem' := by
    rintro c p ⟨h₁, h₂⟩
    constructor
    · rw [← smul_zero c, ← h₁]
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]
    · rw [← smul_zero c, ← h₂]
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]

/-- Step 1. The determinant has degree `2`, so two constants are free. -/
theorem pair_count : Module.rank ℂ pairSpace = 2 := by
  have e := pairsEquiv D pair pairSpace fun x y => by
    rw [Fin.forall_fin_two]
    change _ ∧ _ ↔ _
    simp [pair, pow_two, add_assoc]
  rw [e.rank_eq, (constants functions.count).2.1 2 pair fun h => ?_, pair_degree]
  · rfl
  · have := pair_degree
    rw [h, natDegree_zero] at this
    omega

/-! ### Step 2: two equations for one function -/

/-- The matrix of the system `x'' - x = f`, `x' - x = g`. -/
def column : Matrix (Fin 2) (Fin 1) ℂ[X] := !![X ^ 2 - 1; X - 1]

theorem factor : (X ^ 2 - 1 : ℂ[X]) = (X + 1) * (X - 1) := by ring

theorem linear_ne : (X - 1 : ℂ[X]) ≠ 0 := by
  simpa using X_sub_C_ne_zero (1 : ℂ)

/-- Step 2. The rows that kill the matrix are the multiples of `(1, -(D + 1))`. -/
theorem rows (u : Fin 2 → ℂ[X]) :
    u ᵥ* column = 0 ↔ ∃ c : ℂ[X], u = c • ![1, -(X + 1)] := by
  have key : u ᵥ* column = 0 ↔ u 0 * (X ^ 2 - 1) + u 1 * (X - 1) = 0 := by
    rw [funext_iff, Fin.forall_fin_one]
    simp [column, vecMul, dotProduct, Fin.sum_univ_two]
  rw [key]
  constructor
  · intro h
    have h' : (u 0 * (X + 1) + u 1) * (X - 1) = 0 := by rw [← h]; ring
    have h₁ := (mul_eq_zero.1 h').resolve_right linear_ne
    refine ⟨u 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · change u 1 = u 0 * -(X + 1)
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_right h₁
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul]
    ring

/-- The system written with the matrix. -/
theorem column_system (x f g : smooth) :
    act column (fun _ => AEval'.of D x) = ![AEval'.of D f, AEval'.of D g] ↔
      D (D x) - x = f ∧ D x - x = g := by
  rw [funext_iff, Fin.forall_fin_two, act_of D column fun _ => x, act_of D column fun _ => x]
  simp only [column, pow_two, Fin.sum_univ_one, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, map_sub, map_mul, map_one, aeval_X, (AEval'.of D).injective.eq_iff]
  rfl

/-- Step 2. The condition on the right side, by `mod.grid.divisible`. -/
theorem solvable_iff (f g : smooth) :
    (∃ x : smooth, D (D x) - x = f ∧ D x - x = g) ↔ f = D g + g := by
  have h := divisible functions.divisible column ![AEval'.of D f, AEval'.of D g]
  have left : (∃ y : Fin 1 → AEval' D, act column y = ![AEval'.of D f, AEval'.of D g]) ↔
      ∃ x : smooth, D (D x) - x = f ∧ D x - x = g := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(AEval'.of D).symm (y 0), (column_system _ f g).1 ?_⟩
      rw [← hy]
      congr 1
      funext j
      rw [LinearEquiv.apply_symm_apply, Subsingleton.elim j 0]
    · rintro ⟨x, hx⟩
      exact ⟨_, (column_system x f g).2 hx⟩
  -- the row `(1, -(D + 1))`
  have one : (1 : ℂ[X]) • AEval'.of D f + (-(X + 1) : ℂ[X]) • AEval'.of D g =
      AEval'.of D (f - (D g + g)) := by
    rw [poly_smul, poly_smul, ← map_add]
    congr 1
    simp [sub_eq_add_neg]
  rw [← left, h]
  constructor
  · intro all
    have := all ![1, -(X + 1)] ((rows _).2 ⟨1, (one_smul _ _).symm⟩)
    rw [Fin.sum_univ_two] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [one, LinearEquiv.map_eq_zero_iff] at this
    exact sub_eq_zero.1 this
  · intro e u hu
    obtain ⟨c, rfl⟩ := (rows u).1 hu
    rw [Fin.sum_univ_two]
    simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_assoc]
    rw [← smul_add, one, e, sub_self, map_zero, smul_zero]

/-- The smooth functions with `x'' - x = 0` and `x' - x = 0`. -/
def columnSpace : Submodule ℂ smooth :=
  LinearMap.ker (D * D - 1) ⊓ LinearMap.ker (D - 1)

theorem mem_columnSpace (x : smooth) :
    x ∈ columnSpace ↔ D (D x) - x = 0 ∧ D x - x = 0 := Iff.rfl

/-- Step 2. The greatest common divisor of the two entries is `D - 1`. -/
theorem column_gcd : IsGcdOfMinors column (X - 1) := by
  intro d
  have entry (r : Fin 1 → Fin 2) : minor column r = column (r 0) 0 := by
    rw [minor, det_unique]
    rfl
  constructor
  · intro h r _
    rw [entry]
    generalize r 0 = i
    fin_cases i
    · change d ∣ X ^ 2 - 1
      rw [factor]
      exact h.mul_left _
    · exact h
  · intro h
    have := h (fun _ => 1) (Subsingleton.strictMono _)
    rwa [entry] at this

/-- Step 2. One constant is free. -/
theorem column_count : Module.rank ℂ columnSpace = 1 := by
  let one : smooth ≃ₗ[ℂ] (Fin 1 → smooth) := (LinearEquiv.funUnique (Fin 1) ℂ smooth).symm
  have e := solutionsEquiv D column (columnSpace.map one.toLinearMap) fun y => by
    rw [Submodule.mem_map_equiv, Fin.forall_fin_two, mem_columnSpace]
    change D (D (y 0)) - y 0 = 0 ∧ D (y 0) - y 0 = 0 ↔ _
    simp [column, pow_two]
  rw [(one.submoduleMap columnSpace).rank_eq, e.rank_eq,
    (constants functions.count).1 2 1 column ?_ (X - 1) column_gcd]
  · rw [show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C, Nat.cast_one]
  · refine ⟨fun _ => 1, Subsingleton.strictMono _, ?_⟩
    rw [minor, det_unique]
    exact linear_ne

/-- Step 2. Two solutions for one right side differ by a solution for the right side `0`. -/
theorem differ {f g x₀ : smooth} (h₀ : D (D x₀) - x₀ = f ∧ D x₀ - x₀ = g) (x : smooth) :
    (D (D x) - x = f ∧ D x - x = g) ↔ x - x₀ ∈ columnSpace := by
  rw [mem_columnSpace, ← h₀.1, ← h₀.2, ← sub_eq_zero, ← sub_eq_zero (a := D x - x)]
  simp only [map_sub]
  rw [sub_sub_sub_comm, sub_sub_sub_comm (D x)]

/-! ### Step 3: divisible or not -/

/-- Step 3. In `ℚ/ℤ` the class of `q` is `a` times the class of `q / a`. -/
theorem rationals : IsDivisible ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  intro a ha f
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective f
  refine ⟨QuotientAddGroup.mk (q / a), ?_⟩
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 ha)]

/-- The smooth functions with `x (s + 1) = x s` for all `s`. -/
def periodic : Submodule ℂ (ℝ → ℂ) where
  carrier := {x | x ∈ smooth ∧ ∀ s : ℝ, x (s + 1) = x s}
  zero_mem' := ⟨smooth.zero_mem, fun _ => rfl⟩
  add_mem' {x y} hx hy := ⟨smooth.add_mem hx.1 hy.1, fun s => by
    rw [Pi.add_apply, Pi.add_apply, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨smooth.smul_mem c hx.1, fun s => by
    rw [Pi.smul_apply, Pi.smul_apply, hx.2]⟩

theorem periodic_le : periodic ≤ smooth := fun _ hx => hx.1

/-- The derivative of such a function is such a function. -/
theorem periodic_deriv (x : smooth) (hx : ∀ s : ℝ, x.1 (s + 1) = x.1 s) (s : ℝ) :
    (D x).1 (s + 1) = (D x).1 s := by
  have h := (has_deriv x (s + 1)).comp_add_const s 1
  rw [show (fun r : ℝ => x.1 (r + 1)) = x.1 from funext hx] at h
  exact h.unique (has_deriv x s)

/-- The derivative on the functions with `x (s + 1) = x s`. -/
def periodicD : End ℂ periodic :=
  (smooth.subtype ∘ₗ D ∘ₗ Submodule.inclusion periodic_le).codRestrict periodic
    fun x => ⟨(D ⟨x.1, x.2.1⟩).2, periodic_deriv _ x.2.2⟩

theorem periodicD_apply (x : periodic) (s : ℝ) : (periodicD x).1 s = deriv x.1 s := rfl

/-- Step 3. The equation `x' = 1` has no solution with `x (s + 1) = x s`, since its solutions are the
functions `s + c`. -/
theorem no_period (x : smooth) (hx : ∀ s, (D x).1 s = 1) : ¬ ∀ s : ℝ, x.1 (s + 1) = x.1 s := by
  intro per
  have der (s : ℝ) : HasDerivAt (fun s : ℝ => x.1 s - (s : ℂ)) 0 s := by
    have := (has_deriv x s).sub (hasDerivAt_id' s).ofReal_comp
    rw [hx, Complex.ofReal_one, sub_self] at this
    exact this
  have const := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) (0 + 1) 0
  rw [per 0] at const
  simp at const

theorem periodic_not : ¬ IsDivisible ℂ[X] (AEval' periodicD) := by
  intro h
  let one : periodic := ⟨fun _ => 1, show ContDiff ℝ ∞ _ from contDiff_const, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := h X X_ne_zero (AEval'.of periodicD one)
  obtain ⟨x, rfl⟩ := (AEval'.of periodicD).surjective z
  rw [poly_smul, aeval_X, (AEval'.of periodicD).injective.eq_iff] at hz
  exact no_period ⟨x.1, x.2.1⟩ (fun s => congrFun (congrArg Subtype.val hz) s) x.2.2

/-- Step 3. The characteristic polynomial of `T` kills a space of finite dimension. -/
theorem finite_not {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [Nontrivial V] (T : End K V) : ¬ IsDivisible K[X] (AEval' T) := by
  intro h
  obtain ⟨f, hf⟩ := exists_ne (0 : V)
  obtain ⟨z, hz⟩ := h T.charpoly T.charpoly_monic.ne_zero (AEval'.of T f)
  obtain ⟨y, rfl⟩ := (AEval'.of T).surjective z
  rw [poly_smul, LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at hz
  exact hf ((AEval'.of T).map_eq_zero_iff.1 hz.symm)

/-- `x.mod.grid.differential.solution`.  All functions are smooth functions `ℝ → ℂ`.
(a) The matrix of `x'' + x + y'' = 0`, `x'' + y'' + y = 0` has the determinant `2 t ^ 2 + 1` of degree `2`,
and the solutions form a space of dimension `2`.
(b) There is an `x` with `x'' - x = f` and `x' - x = g` if and only if `f = g' + g`.  The solutions for the
right side `0` form a space of dimension `1`, and from one solution `x₀` one gets all others by adding the
elements of this space.
(c) `ℚ/ℤ` is divisible over `ℤ`; the functions with `x (s + 1) = x s` are not divisible over `ℂ[D]`; a
space of finite dimension other than `0` with an operator `T` is never divisible over `K[t]`. -/
theorem solution :
    (pair.det = 2 * X ^ 2 + 1 ∧ pair.det.natDegree = 2 ∧ Module.rank ℂ pairSpace = 2) ∧
    ((∀ f g : smooth, (∃ x : smooth, D (D x) - x = f ∧ D x - x = g) ↔ f = D g + g) ∧
      Module.rank ℂ columnSpace = 1 ∧
      ∀ f g x₀ : smooth, D (D x₀) - x₀ = f ∧ D x₀ - x₀ = g →
        ∀ x : smooth, (D (D x) - x = f ∧ D x - x = g) ↔ x - x₀ ∈ columnSpace) ∧
    (IsDivisible ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ∧
      ¬ IsDivisible ℂ[X] (AEval' periodicD) ∧
      ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
        (T : End K V), ¬ IsDivisible K[X] (AEval' T)) :=
  ⟨⟨pair_det, pair_degree, pair_count⟩,
    ⟨solvable_iff, column_count, fun _ _ _ h₀ => differ h₀⟩,
    rationals, periodic_not, fun _ _ _ _ _ _ _ T => finite_not T⟩

end Arche.Lessons.Next.N9Grid.Differential
