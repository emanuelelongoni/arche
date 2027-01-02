import Arche.Lessons.CharPoly.Triangular
import Arche.Lessons.Symmetric.CycleSums

namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Tensor
noncomputable section
open PiTensorProduct Module Equiv Polynomial
open Arche.Lessons.Symmetric.CycleSums

variable (K V : Type) [Field K] [AddCommGroup V] [Module K V]

abbrev T (n : ℕ) := PiTensorProduct K (fun _ : Fin n => V)

def τ (n : ℕ) : Representation K (Perm (Fin n)) (T K V n) where
  toFun p := (reindex K (fun _ : Fin n => V) p).toLinearMap
  map_one' := by rw [show (1 : Perm (Fin n)) = Equiv.refl _ from rfl, reindex_refl]; rfl
  map_mul' p q := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change reindex K (fun _ : Fin n => V) (p*q) (tprod K v) =
      reindex K (fun _ : Fin n => V) p (reindex K (fun _ : Fin n => V) q (tprod K v))
    rw [reindex_tprod,reindex_tprod,reindex_tprod]
    rfl

variable {K V} {m n : ℕ}

def D (n : ℕ) (g : End K V) : (τ K V n).IntertwiningMap (τ K V n) where
  toLinearMap := PiTensorProduct.map (fun _ : Fin n => g)
  isIntertwining' p := LinearMap.ext (fun x => map_reindex (fun _ : Fin n => g) p x)

lemma exchange (p : Perm (Fin n)) (v : Fin n → V) :
    τ K V n p (tprod K v) = tprod K (fun i => v (p.symm i)) := reindex_tprod p v

lemma action (g : End K V) (v : Fin n → V) :
    (D n g).toLinearMap (tprod K v) = tprod K (fun i => g (v i)) := map_tprod _ _

lemma D_one (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    (D n (1 : End K V)).toLinearMap = 1 := PiTensorProduct.map_one

variable [FiniteDimensional K V]

lemma rank (n : ℕ) (dim : finrank K V = m) : finrank K (T K V n) = m^n := by
  let b := Module.finBasisOfFinrankEq K V dim
  rw [finrank_eq_card_basis (Basis.piTensorProduct (fun _ : Fin n => b))]
  simp

omit [FiniteDimensional K V] in
lemma D_mul (g h : End K V) :
    (D n (g*h)).toLinearMap = (D n g).toLinearMap * (D n h).toLinearMap :=
  PiTensorProduct.map_mul (fun _ : Fin n => g) (fun _ : Fin n => h)


lemma triangular (g : End K V) (dim : finrank K V = m) (hs : g.charpoly.Splits) :
    ∃ b : Basis (Fin m) K V, (LinearMap.toMatrix b b g).IsUpperTriangular ∧
      g.charpoly = ∏ i, (X - C (LinearMap.toMatrix b b g i i)) := by
  let b := finBasisOfFinrankEq K V dim
  obtain ⟨P,hP,cp⟩ := Arche.Lessons.CharPoly.Triangular.triangular
    (LinearMap.toMatrix b b g) (by rw [LinearMap.charpoly_toMatrix]; exact hs)
  let e := Matrix.toLinOfInv b b P.val_inv P.inv_val
  have eq : LinearMap.toMatrix (b.map e) (b.map e) g =
      (P⁻¹).val * LinearMap.toMatrix b b g * P.val := by
    have changeBasis : LinearMap.toMatrix (b.map e) (b.map e) g =
        LinearMap.toMatrix b b ((Matrix.toLin b b (P⁻¹).val ∘ₗ g) ∘ₗ Matrix.toLin b b P.val) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Basis.map_repr, Basis.map_apply, LinearMap.toMatrix_apply]
      rfl
    rw [changeBasis,LinearMap.toMatrix_comp b b b,LinearMap.toMatrix_comp b b b,
      LinearMap.toMatrix_toLin,LinearMap.toMatrix_toLin]
  rw [LinearMap.charpoly_toMatrix] at cp
  exact ⟨b.map e,by rw [eq]; exact hP,by simp only [eq]; exact cp⟩

omit [FiniteDimensional K V] in
lemma coefficients (p : Perm (Fin n)) (g : End K V) (b : Basis (Fin m) K V) :
    LinearMap.trace K _ (τ K V n p * (D n g).toLinearMap) =
      ∑ i : Fin n → Fin m, ∏ j, LinearMap.toMatrix b b g (i (p j)) (i j) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (Basis.piTensorProduct (fun _ : Fin n => b)),
    Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Basis.piTensorProduct_apply,mul_apply_eq_comp,
    action,exchange,Basis.piTensorProduct_repr_tprod_apply]
  rw [← Equiv.prod_comp p (fun j => b.repr (g (b (i (p.symm j)))) (i j))]
  simp only [Equiv.symm_apply_apply,LinearMap.toMatrix_apply]

lemma diagonal (p : Perm (Fin n)) (A : Matrix (Fin m) (Fin m) K)
    (h : A.IsUpperTriangular) :
    (∑ i : Fin n → Fin m, ∏ j, A (i (p j)) (i j)) =
      prodCycles p (fun r => ∑ k, A k k ^ r) := by
  classical
  rw [power_sums p (fun k => A k k)]
  let : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
  symm
  refine (Finset.sum_congr rfl ?_).trans
    (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  · intro i hi
    apply Finset.prod_congr rfl
    intro j _
    rw [show i (p j) = i j from congrFun (Finset.mem_filter.mp hi).2 j]
  · intro i hi notfix
    by_contra nz
    have le : ∀ j ∈ Finset.univ, (i (p j)).val ≤ (i j).val := by
      intro j hj
      exact le_of_not_gt fun gt => nz (Finset.prod_eq_zero hj (h gt))
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp (Equiv.sum_comp p (fun j => (i j).val))
    exact notfix (Finset.mem_filter.mpr ⟨hi, funext fun j => Fin.ext (eq j (Finset.mem_univ j))⟩)

lemma roots (x : Fin m → K) :
    (∏ i, (X - C (x i))).roots = Finset.univ.val.map x := by
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map x),Multiset.map_map,
    Finset.prod_eq_multiset_prod]
  rfl

theorem trace (p : Perm (Fin n)) (g : End K V) (x : Fin m → K)
    (dim : finrank K V = m) (h : g.charpoly = ∏ i, (X - C (x i))) :
    LinearMap.trace K _ (τ K V n p * (D n g).toLinearMap) =
      prodCycles p (fun r => ∑ i, x i ^ r) := by
  obtain ⟨b,ub,cp⟩ := triangular g dim (by rw [h]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  let y := fun i => LinearMap.toMatrix b b g i i
  have vals : Finset.univ.val.map y = Finset.univ.val.map x := by
    rw [← roots,← roots,← h,cp]
  rw [coefficients p g b, diagonal p _ ub]
  apply congrArg (prodCycles p)
  funext r
  have sr := congrArg (fun l : Multiset K => (l.map (fun v => v^r)).sum) vals
  simp only [Multiset.map_map, Function.comp_def] at sr
  rw [Finset.sum_eq_multiset_sum,Finset.sum_eq_multiset_sum]
  exact sr

end
end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Tensor
