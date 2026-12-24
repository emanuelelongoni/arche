import Mathlib

open Matrix Polynomial
namespace Arche.Lessons.Exterior.Determinant
open Equiv Finset
variable {R : Type*} [CommRing R] {m n : Type} [Fintype m] [Fintype n]
  [dm : DecidableEq m] [DecidableEq n]

def basis (R : Type*) [CommRing R] (i : n) : n → R := Pi.single i 1

theorem expand {M : Type*} [AddCommGroup M] [Module R M]
    (f : (n → R) [⋀^n]→ₗ[R] M) (A : Matrix n n R) :
    f Aᵀ = A.det • f (basis R) := by
  have cols : (fun i => Aᵀ i) = fun j => ∑ i, A i j • basis R i := by
    funext j k
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have h := f.toMultilinearMap.map_sum (fun j i => A i j • basis R i)
  rw [← cols] at h
  refine h.trans ?_
  rw [det_apply, Finset.sum_smul]
  symm
  refine Fintype.sum_of_injective (fun σ : Perm n => (σ : n → n))
    (fun _ _ he => Equiv.ext (congrFun he)) _ _ ?_ ?_
  · intro p hp
    have hn : ¬ Function.Injective p := fun hi =>
      hp ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), rfl⟩
    change f (fun j => A (p j) j • basis R (p j)) = 0
    erw [f.map_smul_univ (fun j => A (p j) j) (basis R ∘ p),
      f.map_eq_zero_of_not_injective _ (fun h => hn h.of_comp), smul_zero]
  · intro σ
    change _ = f (fun j => A (σ j) j • basis R (σ j))
    erw [f.map_smul_univ (fun j => A (σ j) j) (basis R ∘ σ), f.map_perm]
    rw [smul_assoc, smul_comm]

-- Terms indexed by σ and σ times a column swap cancel even in characteristic two.
lemma cancel (A : Matrix n n R) (i j : n) (h : i ≠ j) (he : Aᵀ i = Aᵀ j) :
    A.det = 0 := by
  rw [det_apply']
  refine sum_involution (fun σ _ => σ * Equiv.swap i j) ?_
    (fun σ _ _ => (not_congr Equiv.mul_swap_eq_iff).mpr h) (fun _ _ => mem_univ _)
    (fun σ _ => Equiv.mul_swap_involutive i j σ)
  intro σ _
  have pe : (∏ x, A (σ x) x) = ∏ x, A ((σ * Equiv.swap i j) x) x := by
    refine Fintype.prod_equiv (Equiv.swap i j) _ _ ?_
    intro x
    have hc := congrFun (Equiv.apply_swap_eq_self (v := fun k => Aᵀ k) he x) (σ x)
    simpa using hc.symm
  simp [pe, Perm.sign_swap h, -Perm.sign_swap']

/-- lin.exterior.characterised.proof. Inputs to the bundled form are columns. -/
theorem characterised {M : Type*} [AddCommGroup M] [Module R M]
    (f : (n → R) [⋀^n]→ₗ[R] M) (A : Matrix n n R) :
    f Aᵀ = A.det • f (basis R) ∧
    (∃ d : (n → R) [⋀^n]→ₗ[R] R, (∀ B : Matrix n n R, d Bᵀ = B.det) ∧
      d (basis R) = 1) ∧
    ∀ r : R, ∃! g : (n → R) [⋀^n]→ₗ[R] R, g (basis R) = r := by
  let d : (n → R) [⋀^n]→ₗ[R] R := { Matrix.detRowAlternating with
    map_eq_zero_of_eq' := fun v i j he h => by
      exact (det_transpose (Matrix.of v)).symm.trans (cancel (Matrix.of v)ᵀ i j h he) }
  have eval (B : Matrix n n R) : d Bᵀ = B.det := det_transpose B
  have norm : d (basis R) = 1 := by
    have eq : (basis R : n → n → R) = fun i => (1 : Matrix n n R)ᵀ i := by
      funext i j
      simp [basis, Pi.single_apply, Matrix.one_apply]
    rw [eq, eval, det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [Matrix.one_apply]
    intro σ _ hn
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hn)
    rw [prod_eq_zero (mem_univ i) (by exact ite_eq_right hi), mul_zero]
  refine ⟨expand f A, ⟨d, eval, norm⟩, fun r => ⟨r • d, by simp [norm], ?_⟩⟩
  intro g hg
  apply AlternatingMap.ext
  intro v
  have hv := expand g (Matrix.of v)ᵀ
  rw [hg] at hv
  exact hv.trans (by change (Matrix.of v)ᵀ.det * r = r * (Matrix.of v).det; rw [det_transpose, mul_comm])

private def restrictRows (C : Matrix m n R) (D : Matrix n n R) :
    (m → R) [⋀^m]→ₗ[R] R where
  toFun v := (fromBlocks (Matrix.of v) 0 Cᵀ D).det
  map_update_add' v i x y := by
    rename_i dec
    cases Subsingleton.elim dec dm
    have eq (z : m → R) : fromBlocks (Matrix.of (Function.update v i z)) 0 Cᵀ D =
        (fromBlocks (Matrix.of v) 0 Cᵀ D).updateRow (.inl i) (Sum.elim z 0) := by
      ext a b
      cases a <;> cases b <;> simp [updateRow_apply, Function.update_apply]; split <;> simp_all
    rw [eq, eq, eq, show Sum.elim (x+y) (0 : n → R) = Sum.elim x 0 + Sum.elim y 0 by
      funext a; cases a <;> simp, det_updateRow_add]
  map_update_smul' v i r x := by
    rename_i dec
    cases Subsingleton.elim dec dm
    have eq (z : m → R) : fromBlocks (Matrix.of (Function.update v i z)) 0 Cᵀ D =
        (fromBlocks (Matrix.of v) 0 Cᵀ D).updateRow (.inl i) (Sum.elim z 0) := by
      ext a b
      cases a <;> cases b <;> simp [updateRow_apply, Function.update_apply]; split <;> simp_all
    rw [eq, eq, show Sum.elim (r • x) (0 : n → R) = r • Sum.elim x 0 by
      funext a; cases a <;> simp, det_updateRow_smul]
    rfl
  map_eq_zero_of_eq' v i j he h := by
    apply det_zero_of_row_eq (Sum.inl_injective.ne h)
    funext a
    cases a <;> simp [he]

private lemma first (A : Matrix m m R) (C : Matrix m n R) (D : Matrix n n R) :
    (fromBlocks A C 0 D).det = A.det * (fromBlocks 1 C 0 D).det := by
  have hb : (Matrix.of (basis R) : Matrix m m R) = 1 := by
    ext i j
    simp [basis, Pi.single_apply, Matrix.one_apply, eq_comm]
  have e := expand (restrictRows C Dᵀ) A
  change (fromBlocks Aᵀ 0 Cᵀ Dᵀ).det = A.det * (fromBlocks (Matrix.of (basis R)) 0 Cᵀ Dᵀ).det at e
  rw [hb] at e
  rw [← det_transpose, ← det_transpose (fromBlocks 1 C 0 D), fromBlocks_transpose,
    fromBlocks_transpose, transpose_one, transpose_zero]
  exact e

private lemma top (C : Matrix m n R) : (fromBlocks 1 C 0 1).det = 1 := by
  let U : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 C 0 1
  rw [det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [Fintype.prod_sum_type]
  intro σ _ hn
  suffices ∃ i, U (σ i) i = 0 by
    obtain ⟨i, hi⟩ := this
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (f := fun j => U (σ j) j) (mem_univ i) hi)
  by_contra! h
  have l (i : m) : σ (.inl i) = .inl i := by
    have a := h (.inl i)
    cases e : σ (.inl i) <;> simp [U, e, Matrix.one_apply] at a ⊢
    exact a.1
  apply hn
  ext i
  cases i with
  | inl i => exact l i
  | inr i =>
    have a := h (.inr i)
    cases e : σ (.inr i) with
    | inl j => exact False.elim (Sum.inr_ne_inl (σ.injective (e.trans (l j).symm)))
    | inr j =>
      by_cases hj : j = i
      · simp [hj]
      · simp [U, e, hj] at a

/-- lin.exterior.block-triangular.proof -/
theorem blocks (A : Matrix m m R) (C : Matrix m n R) (D : Matrix n n R) :
    (fromBlocks A C 0 D).det = A.det * D.det ∧
    (fromBlocks A 0 Cᵀ D).det = A.det * D.det := by
  have upper (P : Matrix m m R) (Q : Matrix n n R) :
      (fromBlocks P C 0 Q).det = P.det * Q.det := by
    have flip (B : Matrix n n R) :
        (fromBlocks 1 C 0 B).det = (fromBlocks Bᵀ Cᵀ 0 1).det := by
      rw [← det_transpose, fromBlocks_transpose, transpose_zero, transpose_one,
        ← det_submatrix_equiv_self (Equiv.sumComm m n).symm]
      congr 1
      ext i j
      cases i <;> cases j <;> rfl
    rw [first, flip, first, top, mul_one, det_transpose]
  refine ⟨upper A D, ?_⟩
  rw [← det_transpose, fromBlocks_transpose, transpose_zero, transpose_transpose,
    upper, det_transpose, det_transpose]

end Arche.Lessons.Exterior.Determinant
