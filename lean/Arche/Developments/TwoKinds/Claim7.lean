import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.content.inheritance.two-kinds`.

`Matrix.mvPolynomialX (Fin n) (Fin n) K` is the matrix whose entry at the place `(i, j)` is the letter
`X (i, j)`. The induction is made for matrices of different letters out of any set of letters.
-/

open MvPolynomial Matrix

variable {K σ : Type*} [Field K]

/-- The square matrix whose entry at the place `(i, j)` is the letter `X (f (i, j))`. -/
noncomputable def letters (K : Type*) [Field K] {n : ℕ} (f : Fin n × Fin n → σ) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ K) := of fun i j => X (f (i, j))

/-- If only letters from `s` occur in the entries of a matrix, only they occur in its determinant. -/
theorem det_mem {n : ℕ} (s : Set σ) (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (h : ∀ i j, A i j ∈ supported K s) : A.det ∈ supported K s := by
  rw [det_apply]
  exact Subalgebra.sum_mem _ fun p _ => by
    rw [Units.smul_def]
    exact Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => h _ _) _

/-- If the entries of a square matrix with at least one row are different letters, its determinant is
irreducible. -/
theorem irreducible_letters (n : ℕ) (f : Fin (n + 1) × Fin (n + 1) → σ) (hf : Function.Injective f) :
    Irreducible (letters K f).det := by
  classical
  induction n with
  | zero =>
    rw [det_fin_one]
    exact prime_X.irreducible
  | succ n ih =>
    -- the matrix without the first row and the first column
    let f' : Fin (n + 1) × Fin (n + 1) → σ := fun p => f (p.1.succ, p.2.succ)
    have hf' : Function.Injective f' := fun p q h => by
      have := hf h
      simp only [Prod.mk.injEq, Fin.succ_inj] at this
      exact Prod.ext this.1 this.2
    have hg := ih f' hf'
    set g := (letters K f').det with hgdef
    let h : MvPolynomial σ K := ∑ j : Fin (n + 1), (-1) ^ (j.succ : ℕ) * X (f (0, j.succ)) *
      ((letters K f).submatrix Fin.succ j.succ.succAbove).det
    have e : (letters K f).det = g * X (f (0, 0)) + h := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      congr 1
      simp only [Fin.val_zero, pow_zero, one_mul]
      rw [mul_comm]
      rfl
    -- neither `g` nor `h` contains the letter in the corner
    have key : ∀ i j, (i, j) ≠ (0, 0) → (X (f (i, j)) : MvPolynomial σ K) ∈
        supported K {f (0, 0)}ᶜ := fun i j hij => X_mem_supported.2 fun h0 => hij (hf h0)
    have out : ∀ p : MvPolynomial σ K, p ∈ supported K {f (0, 0)}ᶜ → f (0, 0) ∉ p.vars :=
      fun p hp h0 => mem_supported.1 hp h0 rfl
    have hg0 : g ∈ supported K {f (0, 0)}ᶜ := det_mem _ _ fun i j => key _ _ (by simp)
    have hh0 : h ∈ supported K {f (0, 0)}ᶜ := by
      refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
      · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
      · exact key _ _ (by simp)
      · exact det_mem _ _ fun i k => key _ _ (by simp)
    rw [e]
    refine irreducible_mul_X_add _ _ _ hg.ne_zero (out _ hg0) (out _ hh0)
      (hg.isRelPrime_iff_not_dvd.2 fun hd => ?_)
    -- if `g` divided `h`, it would divide the determinant
    have hd' : g ∣ (letters K f).det := by rw [e]; exact dvd_add (dvd_mul_right _ _) hd
    -- put in the matrix that exchanges the first two basis vectors
    let P : Matrix (Fin (n + 2)) (Fin (n + 2)) K := (Equiv.swap (0 : Fin (n + 2)) 1).permMatrix K
    let s : σ → K := Function.extend f (fun p => P p.1 p.2) 0
    have hs : ∀ i j, s (f (i, j)) = P i j := fun i j => hf.extend_apply _ _ _
    have d1 : eval s (letters K f).det = -1 := by
      rw [RingHom.map_det, show (eval s).mapMatrix (letters K f) = P by
        ext i j; simp [letters, hs], det_permutation, Equiv.Perm.sign_swap (by simp)]
      simp
    have d2 : eval s g = 0 := by
      rw [hgdef, RingHom.map_det]
      refine det_eq_zero_of_row_eq_zero 0 fun j => ?_
      have h1 : P 1 j.succ = 0 := by
        simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Fin.succ_ne_zero, eq_comm]
      simpa [letters, f', hs] using h1
    have := map_dvd (eval s) hd'
    rw [d1, d2, zero_dvd_iff] at this
    exact neg_ne_zero.2 one_ne_zero this

/-- The claim `m7`, and the special case (a) of the problem. -/
theorem certificate (K : Type*) [Field K] :
    -- the determinant of a matrix of `n²` different letters is irreducible for `n ≥ 1`
    (∀ n : ℕ, 1 ≤ n → Irreducible (det (mvPolynomialX (Fin n) (Fin n) K))) ∧
    -- `ad - bc` is irreducible among the polynomials in four letters
    Irreducible (X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) K) := by
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact irreducible_letters n id Function.injective_id
  · have := irreducible_letters (K := K) 1 (fun p => (finProdFinEquiv p : Fin 4))
      finProdFinEquiv.injective
    rw [det_fin_two] at this
    exact this

end Arche.Developments.TwoKinds.Claim7
