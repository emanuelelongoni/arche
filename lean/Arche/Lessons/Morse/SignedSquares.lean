import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Logic.Equiv.Fintype
import Arche.Lessons.Morse.SecondOrder

/-! A constant linear change of the coordinates turns a nondegenerate symmetric form into a sum and
difference of squares (end of step 3 of top.morse.lemma.proof). -/
noncomputable section
namespace Arche.Lessons.Morse.SignedSquares
open Shared SmoothSquareRoot
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The number of negative eigenvalues of a symmetric matrix, counted with multiplicity. -/
def negatives {H : Matrix (Fin n) (Fin n) ℝ} (h : H.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i => h.eigenvalues i < 0).card

/-- One can number the eigenvalues such that the negative ones come first. -/
lemma order (l : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n),
    ∀ i, (σ i).val < (Finset.univ.filter fun i => l i < 0).card ↔ l i < 0 := by
  set k := (Finset.univ.filter fun i => l i < 0).card
  have hk : k ≤ n := by simpa using (Finset.univ.filter fun i => l i < 0).card_le_univ
  have c : Fintype.card {i // l i < 0} = Fintype.card {j : Fin n // j.val < k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,Fin.card_filter_val_lt,min_eq_right hk]
  let e := Fintype.equivOfCardEq c
  refine ⟨e.extendSubtype,fun i => ⟨fun h => ?_,fun h => e.extendSubtype_mem i h⟩⟩
  by_contra no
  exact e.extendSubtype_not_mem i no h

variable {H : Matrix (Fin n) (Fin n) ℝ} (h : H.IsHermitian) {T : X n →L[ℝ] X n}

/-- In coordinates along eigenvectors the form is a sum of multiples of squares. -/
lemma diagonal (sym : T ∈ SymMat (X n)) (hT : ∀ i j, ⟪T (unit i),unit j⟫ = H i j) (u : X n) :
    ⟪T u,u⟫ = ∑ i, h.eigenvalues i * ⟪h.eigenvectorBasis i,u⟫^2 := by
  have self (v w : X n) : ⟪T v,w⟫ = ⟪v,T w⟫ := by
    have := ContinuousLinearMap.adjoint_inner_left T w v
    rwa [show ContinuousLinearMap.adjoint T = T from sym] at this
  have act (v : X n) : T v = WithLp.toLp 2 (H.mulVec v) := by
    ext j
    have a : (T v) j = ⟪unit j,T v⟫ := by simp [EuclideanSpace.inner_single_left]
    rw [a,← self,PiLp.inner_apply]
    simp only [Matrix.mulVec,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have b : (T (unit j)) i = H j i := by
      rw [← hT]
      simp [EuclideanSpace.inner_single_right]
    rw [b]
    exact mul_comm _ _
  have eig (i) : T (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
    rw [act,h.mulVec_eigenvectorBasis]
    rfl
  rw [← h.eigenvectorBasis.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [self,eig,real_inner_smul_right,real_inner_comm]
  ring

/-- End of step 3. With `k` the number of negative eigenvalues, half the form is
`-y₁² - ⋯ - y_k² + y_{k+1}² + ⋯ + y_n²` in suitable linear coordinates `y`. -/
theorem signedSquares (inv : IsUnit H) (sym : T ∈ SymMat (X n))
    (hT : ∀ i j, ⟪T (unit i),unit j⟫ = H i j) : ∃ A : X n ≃L[ℝ] X n, ∀ u,
      (1/2) * ⟪T u,u⟫ = -∑ j with j.val < negatives h, (A u j)^2 +
        ∑ j with ¬ j.val < negatives h, (A u j)^2 := by
  have ne (i) : h.eigenvalues i ≠ 0 := by
    have d := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp inv)
    rw [h.det_eq_prod_eigenvalues] at d
    exact fun e => d (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e]))
  obtain ⟨σ,hσ⟩ := order h.eigenvalues
  let a (i : Fin n) : ℝ := √(|h.eigenvalues i| / 2)
  have pos (i) : 0 < a i := Real.sqrt_pos.mpr (half_pos (abs_pos.mpr (ne i)))
  have sq (i) : a i ^ 2 = |h.eigenvalues i| / 2 := Real.sq_sqrt (by positivity)
  let A₀ : X n →ₗ[ℝ] X n :=
    { toFun := fun u => WithLp.toLp 2 fun j => a (σ.symm j) * ⟪h.eigenvectorBasis (σ.symm j),u⟫
      map_add' := fun u v => by ext j; simp [inner_add_right,mul_add]
      map_smul' := fun c u => by ext j; simp [real_inner_smul_right,mul_left_comm] }
  have hA (u) (i) : A₀ u (σ i) = a i * ⟪h.eigenvectorBasis i,u⟫ := by simp [A₀]
  have inj : Function.Injective A₀ := by
    apply (injective_iff_map_eq_zero A₀).mpr
    intro u hu
    apply h.eigenvectorBasis.repr.injective
    ext i
    have := hA u i
    rw [hu] at this
    have z := (mul_eq_zero.mp (show a i * _ = 0 from this.symm)).resolve_left (pos i).ne'
    simpa [OrthonormalBasis.repr_apply_apply] using z
  let A := (LinearEquiv.ofInjectiveEndo A₀ inj).toContinuousLinearEquiv
  refine ⟨A,fun u => ?_⟩
  change _ = -∑ j with j.val < negatives h, (A₀ u j)^2 + ∑ j with ¬ j.val < negatives h, (A₀ u j)^2
  rw [diagonal h sym hT,Finset.sum_filter,Finset.sum_filter,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp σ _)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA,mul_pow,sq]
  by_cases neg : h.eigenvalues i < 0
  · have m : (σ i).val < negatives h := (hσ i).mpr neg
    rw [ite_eq_left m,ite_eq_right (not_not.mpr m),abs_of_neg neg]
    ring
  · have m : ¬ (σ i).val < negatives h := fun m => neg ((hσ i).mp m)
    rw [ite_eq_right m,ite_eq_left m,abs_of_nonneg (not_lt.mp neg)]
    ring

end Arche.Lessons.Morse.SignedSquares
