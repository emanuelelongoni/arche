import Arche.Lessons.Astra.FldFormulas1.Shared

/-! Characteristic polynomial of multiplication modulo a monic polynomial. Roots are counted with multiplicity. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Newton
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Polynomial Module
open scoped BigOperators Matrix

/-- In the power basis, column j is the remainder of q X^j. -/
def mat {R : Type} [CommRing R] (d : ℕ) (p q : R[X]) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => ((q * X^j.val) %ₘ p).coeff i.val

lemma specialize {R : Type} [CommRing R] {p : R[X]} (hp : p.Monic) (q : R[X])
    (φ : R →+* ℂ) (d : ℕ) :
    (mat d (p.map φ) (q.map φ)) = (mat d p q).map φ := by
  ext i j
  simp only [mat, Matrix.of_apply, Matrix.map_apply, ← coeff_map, map_modByMonic φ hp,
    Polynomial.map_mul, Polynomial.map_pow, map_X]

variable {p q : ℂ[X]} {c : ℕ → ℂ}

def e (c : ℕ → ℂ) (k : ℕ) : ℂ[X] := ∏ j ∈ Finset.range k, (X - C (c j))

lemma monic_e (c : ℕ → ℂ) (k : ℕ) : (e c k).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma deg_e (c : ℕ → ℂ) (k : ℕ) : (e c k).natDegree = k := by
  rw [e, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma succ (c : ℕ → ℂ) (k : ℕ) : X * e c k = C (c k) * e c k + e c (k+1) := by
  unfold e
  rw [Finset.prod_range_succ]
  ring

lemma factor (hp : p.Monic) : ∃ c, p = e c p.natDegree := by
  let l := p.roots.toList
  let c (i : ℕ) := l[i]?.getD 0
  have len : p.natDegree = l.length := by
    simp [l, (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have list : List.ofFn (fun j : Fin l.length => c j.val) = l := by
    convert List.ofFn_get l using 2
    funext j
    simp [c]
  refine ⟨c, ?_⟩
  rw [e, len, ← Fin.prod_univ_eq_prod_range]
  calc
    p = (p.roots.map (fun x => X - C x)).prod := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (l.map (fun x => X - C x)).prod := by
      conv_lhs => rw [← Multiset.coe_toList p.roots]
      rfl
    _ = _ := by
      conv_lhs => rw [← list, List.map_ofFn, List.prod_ofFn]
      rfl

abbrev BasisP (p : ℂ[X]) := Basis (Fin p.natDegree) ℂ (AdjoinRoot p)

def left (b : BasisP p) (q : ℂ[X]) := Algebra.leftMulMatrix b (AdjoinRoot.mk p q)

lemma power (hp : p.Monic) (q : ℂ[X]) :
    mat p.natDegree p q = left (AdjoinRoot.powerBasisAux' hp) q := by
  ext i j
  have pw : AdjoinRoot.powerBasisAux' hp j = AdjoinRoot.mk p (X^j.val) := by
    rw [map_pow, AdjoinRoot.mk_X]
    exact (AdjoinRoot.powerBasis' hp).basis_eq_pow j
  rw [left, Algebra.leftMulMatrix_eq_repr_mul, pw, ← map_mul,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
  rfl

/-- The Newton polynomials are monic, of consecutive degrees. Thus their
coordinates in the power basis form a triangular matrix of determinant one. -/
lemma newton (hp : p.Monic) (c : ℕ → ℂ) :
    ∃ b : BasisP p, ∀ j, b j = AdjoinRoot.mk p (e c j.val) := by
  let b := AdjoinRoot.powerBasisAux' hp
  let v (i : Fin p.natDegree) := AdjoinRoot.mk p (e c i.val)
  have changeBasis : b.toMatrix v =
      Matrix.of (fun i j : Fin p.natDegree => (e c j.val).coeff i.val) := by
    ext i j
    rw [Basis.toMatrix_apply, Matrix.of_apply]
    dsimp only [b, v]
    rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hp).mpr (degree_lt_degree (by rw [deg_e]; exact j.isLt))]
  have unit : IsUnit (b.det v) := by
    rw [Basis.det_apply, changeBasis, Matrix.det_matrixOfPolynomials
      (fun j => e c j.val) (fun _ => deg_e _ _) (fun _ => monic_e _ _)]
    exact isUnit_one
  obtain ⟨li, span⟩ := b.is_basis_iff_det.mpr unit
  exact ⟨Basis.mk li span.ge, fun i => Basis.mk_apply _ _ i⟩

lemma xColumn (fac : p = e c p.natDegree) (b : BasisP p)
    (hb : ∀ j, b j = AdjoinRoot.mk p (e c j.val)) (i j : Fin p.natDegree)
    (lt : i ≤ j) :
    left b X i j = if j = i then c j.val else 0 := by
  have shift : AdjoinRoot.mk p X * b j =
      c j.val • b j + AdjoinRoot.mk p (e c (j.val+1)) := by
    rw [hb, ← map_mul, succ, map_add, map_mul, AdjoinRoot.mk_C, Algebra.smul_def]
    rfl
  have tail : b.repr (AdjoinRoot.mk p (e c (j.val+1))) i = 0 := by
    rcases (Nat.succ_le_of_lt j.isLt).eq_or_lt with h | h
    · rw [show j.val + 1 = p.natDegree from h, ← fac, AdjoinRoot.mk_self, map_zero]; rfl
    · let k : Fin p.natDegree := ⟨j.val+1, h⟩
      have ne : k ≠ i := ne_of_gt (lt_of_le_of_lt lt (show j < k from Nat.lt_succ_self _))
      rw [show AdjoinRoot.mk p (e c (j.val+1)) = b k from (hb k).symm, Basis.repr_self_apply]
      simp [ne]
  rw [left, Algebra.leftMulMatrix_eq_repr_mul, shift, map_add, map_smul,
    add_apply, tail, add_zero, smul_apply, Basis.repr_self_apply]
  simp [mul_ite]

lemma triangular (fac : p = e c p.natDegree) (b : BasisP p)
    (hb : ∀ j, b j = AdjoinRoot.mk p (e c j.val)) (q : ℂ[X]) :
    (left b q).IsLowerTriangular ∧ ∀ j, left b q j j = q.eval (c j.val) := by
  have tx : (left b X).IsLowerTriangular := by
    intro i j h
    have hij : i < j := h
    rw [xColumn fac b hb i j hij.le, ite_eq_right hij.ne']
  have dx (j : Fin p.natDegree) : left b X j j = c j.val := by
    simp [xColumn fac b hb j j le_rfl]
  induction q using Polynomial.induction_on with
  | C a =>
    have eq : left b (C a) = algebraMap ℂ (Matrix _ _ ℂ) a :=
      (Algebra.leftMulMatrix b).commutes a
    rw [eq]
    constructor
    · intro i j h
      have hij : i < j := h
      simp [Matrix.algebraMap_eq_diagonal, hij.ne]
    · intro j
      simp [Matrix.algebraMap_eq_diagonal]
  | add q r h k =>
    rw [show left b (q+r) = left b q + left b r by simp only [left, map_add]]
    exact ⟨h.1.add k.1, fun j => by rw [Matrix.add_apply, h.2, k.2, eval_add]⟩
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, show left b (C a * X^n * X) = left b (C a * X^n) * left b X by
      simp only [left, map_mul]]
    refine ⟨h.1.mul tx, fun j => ?_⟩
    rw [eval_mul, eval_X, ← h.2 j, ← dx j]
    exact congrFun (Matrix.IsLowerTriangular.diag_mul h.1 tx) j

lemma characteristic (hp : p.Monic) (fac : p = e c p.natDegree) (q : ℂ[X]) :
    (mat p.natDegree p q).charpoly = ∏ j : Fin p.natDegree, (X - C (q.eval (c j.val))) := by
  let : Module.Free ℂ (AdjoinRoot p) := hp.free_adjoinRoot
  let : Module.Finite ℂ (AdjoinRoot p) := hp.finite_adjoinRoot
  obtain ⟨b, hb⟩ := newton hp c
  obtain ⟨low, diag⟩ := triangular fac b hb q
  have up : (left b q)ᵀ.IsUpperTriangular := fun _ _ h => low h
  have eq : (mat p.natDegree p q).charpoly = (left b q).charpoly := by
    rw [power hp]
    simp only [left, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [eq, ← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ up]
  simp only [Matrix.transpose_apply, diag]

lemma zero_product {d : ℕ} (u : Fin d → ℂ) :
    {z : ℂ | (∏ j, (X - C (u j))).eval z = 0} = range u := by
  ext z
  simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- Every distinct root of the characteristic polynomial is a value at a root
of p, even if some of those roots coincide. -/
theorem values (hp : p.Monic) (q : ℂ[X]) :
    {z : ℂ | (mat p.natDegree p q).charpoly.eval z = 0} =
      q.eval '' {x : ℂ | p.eval x = 0} := by
  obtain ⟨c, fac⟩ := factor hp
  have eq : {x : ℂ | p.eval x = 0} = range (fun j : Fin p.natDegree => c j.val) := by
    conv_lhs => rw [fac, e, ← Fin.prod_univ_eq_prod_range]
    exact zero_product _
  rw [characteristic hp fac, zero_product (fun j : Fin p.natDegree => q.eval (c j.val)), eq,
    ← Set.range_comp]
  rfl

end Arche.Lessons.Astra.FldFormulas1.Newton
