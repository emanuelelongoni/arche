import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim6

open Module.End

/-!
Certificate for the claim `m6` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the problem "Pushing lists".
-/

/-- The space of the lists `x_0, x_1, ...` of complex numbers for which the sum of the `|x_i| ^ 2`
is finite. -/
abbrev L2 := lp (fun _ : ℕ => ℂ) 2

/-- A list of complex numbers lies in the space exactly if the sum of the squares is finite. -/
theorem mem_iff (x : ℕ → ℂ) : Memℓp x 2 ↔ Summable fun i => ‖x i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- The square of the length is the sum of the squares of the entries. -/
theorem norm_sq (x : L2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

/-- The operator `S`, which pushes a list by one place and puts 0 in front:
`(x_0, x_1, ...)` becomes `(0, x_0, x_1, ...)`. -/
noncomputable def S : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => Nat.casesOn i 0 fun j => x j, (mem_iff _).2 <| by
        rw [← summable_nat_add_iff 1]
        exact (mem_iff _).1 x.2⟩
      map_add' := by
        intro x y
        ext i
        cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        cases i <;> simp } 1 (by
    intro x
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq, norm_sq, Summable.tsum_eq_zero_add]
    · simp
    · refine (mem_iff _).1 ?_
      exact lp.memℓp _)

@[simp] theorem S_zero (x : L2) : S x 0 = 0 := rfl

@[simp] theorem S_succ (x : L2) (i : ℕ) : S x (i + 1) = x i := rfl

/-- The adjoint of `S` drops the first entry. -/
theorem adjoint_apply (y : L2) (i : ℕ) : ContinuousLinearMap.adjoint S y i = y (i + 1) := by
  have h := ContinuousLinearMap.adjoint_inner_right S (lp.single 2 i (1 : ℂ)) y
  have hS : S (lp.single 2 i (1 : ℂ)) = lp.single 2 (i + 1) (1 : ℂ) := by
    ext j
    cases j with
    | zero => simp [lp.single_apply]
    | succ j => simp [lp.single_apply, Pi.single_apply]
  rw [hS, lp.inner_single_left, lp.inner_single_left] at h
  simpa using h

/-- The claim `m6`. -/
theorem certificate :
    -- `S` pushes a list by one place
    (∀ x : L2, S x 0 = 0 ∧ ∀ i, S x (i + 1) = x i) ∧
    -- its adjoint drops the first entry
    (∀ (y : L2) (i : ℕ), ContinuousLinearMap.adjoint S y i = y (i + 1)) ∧
    -- first push, then drop: nothing has changed
    (ContinuousLinearMap.adjoint S).comp S = ContinuousLinearMap.id ℂ L2 ∧
    -- first drop, then push: the first entry is replaced by 0
    (∀ y : L2, S (ContinuousLinearMap.adjoint S y) 0 = 0 ∧
      ∀ i, S (ContinuousLinearMap.adjoint S y) (i + 1) = y (i + 1)) ∧
    -- `S` has no eigenvalue
    (∀ l : ℂ, ¬ HasEigenvalue (S : L2 →ₗ[ℂ] L2) l) ∧
    -- the eigenvalues of the adjoint are the numbers with absolute value smaller than 1
    (∀ l : ℂ, HasEigenvalue (ContinuousLinearMap.adjoint S : L2 →ₗ[ℂ] L2) l ↔ ‖l‖ < 1) := by
  refine ⟨fun x => ⟨S_zero x, S_succ x⟩, adjoint_apply, ?_, fun y => ⟨S_zero _, fun i => ?_⟩,
    fun l hl => ?_, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · ext x i
    simp [adjoint_apply]
  · rw [S_succ, adjoint_apply]
  · obtain ⟨x, hx⟩ := hl.exists_hasEigenvector
    have h : S x = l • x := hx.apply_eq_smul
    have h0 : l * x 0 = 0 := by
      have := congrArg (fun y : L2 => y 0) h
      simpa using this.symm
    have h1 : ∀ i, l * x (i + 1) = x i := fun i => by
      have := congrArg (fun y : L2 => y (i + 1)) h
      simpa using this.symm
    refine hx.2 ?_
    ext i
    change x i = 0
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [← h1 i, zero_mul]
    · induction i with
      | zero => exact (mul_eq_zero.1 h0).resolve_left hl0
      | succ i ih => exact (mul_eq_zero.1 ((h1 i).trans ih)).resolve_left hl0
  · obtain ⟨x, hx⟩ := hl.exists_hasEigenvector
    have h : ContinuousLinearMap.adjoint S x = l • x := hx.apply_eq_smul
    have h1 : ∀ i, x (i + 1) = l * x i := fun i => by
      have := congrArg (fun y : L2 => y i) h
      simpa [adjoint_apply] using this
    have h2 : ∀ i, x i = l ^ i * x 0 := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [h1, ih]; ring
    have h0 : x 0 ≠ 0 := fun h0 => hx.2 (by
      ext i
      change x i = 0
      rw [h2, h0, mul_zero])
    have hs : Summable fun i => ‖x i‖ ^ 2 := (mem_iff _).1 x.2
    have hs' : Summable fun i : ℕ => (‖l‖ ^ 2) ^ i := by
      refine (summable_mul_right_iff (a := ‖x 0‖ ^ 2) (by positivity)).1 (hs.congr fun i => ?_)
      rw [h2 i, norm_mul, norm_pow]
      ring
    have := (summable_geometric_iff_norm_lt_one.1 hs')
    rw [norm_pow, norm_norm] at this
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg l) two_ne_zero).1 this
  · let x : L2 := ⟨fun i => l ^ i, (mem_iff _).2 (by
      refine (summable_geometric_of_lt_one (sq_nonneg ‖l‖)
        (pow_lt_one₀ (norm_nonneg l) hl two_ne_zero)).congr fun i => ?_
      rw [norm_pow]
      ring)⟩
    have hx : ∀ i, x i = l ^ i := fun _ => rfl
    refine hasEigenvalue_of_hasEigenvector (x := x) ⟨mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩
    · ext i
      change ContinuousLinearMap.adjoint S x i = l * x i
      rw [adjoint_apply, hx, hx, pow_succ']
    · have := congrArg (fun y : L2 => y 0) h0
      simp [hx] at this

end Arche.Developments.OneEntryForEach.Claim6
