import Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Bases

noncomputable section
namespace Arche.Lessons.Astra.AbelianSmithNormalForm3.Aligned

open Arche.Lessons.Astra.AbelianSmithNormalForm1
open Arche.Lessons.Astra.AbelianSmithNormalForm2.Bases
open Matrix Module Function
open Corner (Mat)
abbrev Vec (m : ℕ) := Fin m → ℤ
variable {m n k : ℕ}

def rows (B : Basis (Fin n) ℤ (Vec n)) : Mat n n := Matrix.of fun i j => B i j
def coords (B : Basis (Fin n) ℤ (Vec n)) : Mat n n :=
  (LinearMap.toMatrix' B.equivFun.toLinearMap)ᵀ

lemma coordinates (B : Basis (Fin n) ℤ (Vec n)) (x : Vec n) :
    x ᵥ* coords B = B.equivFun x := by
  rw [coords,vecMul_transpose,LinearMap.toMatrix'_mulVec]; rfl

lemma inverse (B : Basis (Fin n) ℤ (Vec n)) : rows B * coords B = 1 := by
  ext i j
  change (B i ᵥ* coords B) j = _
  rw [coordinates,Basis.equivFun_self,Matrix.one_apply]

lemma units (B : Basis (Fin n) ℤ (Vec n)) : IsUnit (rows B) ∧ IsUnit (coords B) := by
  let u : Units (Mat n n) := ⟨_,_,inverse B,mul_eq_one_comm.mp (inverse B)⟩
  exact ⟨u.isUnit,(u⁻¹).isUnit⟩

/-- Apply the minimum-value aligned-bases construction to a subgroup. -/
lemma align (H : Submodule ℤ (Vec n)) :
    ∃ (k : ℕ) (h : k ≤ n) (d : Fin k → ℕ), (∀ i, 0 < d i) ∧
      (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∃ (B : Basis (Fin n) ℤ (Vec n)) (C : Basis (Fin k) ℤ H),
        ∀ i, (C i).val = (d i : ℤ) • B (Fin.castLE h i) := by
  obtain ⟨k,h,d,w,_,_⟩ := byMinimum.{0,0}.1 (Pi.basisFun ℤ (Fin n)) H.toAddSubgroup
  exact ⟨k,h,d,w⟩

/-- Join a section and a basis of the kernel. -/
lemma sectionBasis (γ : Vec m →ₗ[ℤ] Vec k) (hγ : Surjective γ) :
    k ≤ m ∧ ∃ B : Basis (Fin m) ℤ (Vec m), ∀ i j,
      γ (B i) j = if i.val = j.val then 1 else 0 := by
  obtain ⟨σ,hs⟩ := γ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hγ)
  have hσ (v) : γ (σ v) = v := DFunLike.congr_fun hs v
  let f := σ.coprod (LinearMap.ker γ).subtype
  have fg (x) : γ (f x) = x.1 := by
    change γ (σ x.1+x.2.val) = _
    rw [map_add,hσ,show γ x.2.val = 0 from x.2.property,add_zero]
  have bij : Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have e : a = c := (fg _).symm.trans ((congrArg γ h).trans (fg _))
      subst c
      exact Prod.ext rfl (Subtype.ext (add_left_cancel (show σ a + b.val = σ a + d.val from h)))
    · intro x
      refine ⟨(γ x,⟨x - σ (γ x),by rw [LinearMap.mem_ker,map_sub,hσ,sub_self]⟩),?_⟩
      exact add_sub_cancel _ _
  obtain ⟨l,_,_,_,_,_,C,_⟩ := align (LinearMap.ker γ)
  let e := LinearEquiv.ofBijective f bij
  let b := ((Pi.basisFun ℤ (Fin k)).prod C).map e
  have h : k+l = m := by
    simpa [finrank_pi] using (finrank_eq_card_basis b).symm
  let t := (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).trans (finCongr h)
  refine ⟨by omega,b.reindex t,fun i j => ?_⟩
  obtain ⟨x,rfl⟩ := t.surjective i
  rw [Basis.reindex_apply,Equiv.symm_apply_apply,Basis.map_apply]
  change γ (f _) j = _
  rw [fg]
  cases x with
  | inl a =>
    rw [Basis.prod_apply_inl_fst,Pi.basisFun_apply]
    simp [t,Pi.single_apply,Fin.ext_iff,eq_comm]
  | inr a =>
    rw [Basis.prod_apply_inr_fst]
    have he : (t (.inr a)).val ≠ j.val := by simp [t]; omega
    rw [ite_eq_right he]; rfl

/-- Coordinates in the aligned basis. This gives the block shape on arbitrary
linear combinations of the rows, in particular on each row separately. -/
lemma entry {H : Submodule ℤ (Vec n)} {h : k ≤ n} {d : Fin k → ℕ}
    {B : Basis (Fin n) ℤ (Vec n)} {T : Basis (Fin k) ℤ H}
    (diag : ∀ i, (T i).val = (d i : ℤ) • B (Fin.castLE h i))
    (x : H) (j : Fin n) : (x.val ᵥ* coords B) j =
      if hj : j.val < k then T.equivFun x ⟨j.val,hj⟩ * (d ⟨j.val,hj⟩ : ℤ) else 0 := by
  have sum : x.val = ∑ i, T.equivFun x i • (d i : ℤ) • B (Fin.castLE h i) := by
    have e := congrArg H.subtype (T.sum_equivFun x).symm
    simpa only [map_sum,map_smul,Submodule.subtype_apply,diag] using e
  rw [coordinates,sum,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,Basis.equivFun_self,smul_eq_mul]
  split
  next hj =>
    rw [Finset.sum_eq_single (⟨j.val,hj⟩ : Fin k)]
    · simp
    · intro i _ hi
      have ne : Fin.castLE h i ≠ j := fun e => hi (Fin.ext (congrArg (@Fin.val n) e))
      simp [ne]
    · simp
  next hj =>
    apply Finset.sum_eq_zero
    intro i _
    have ne : Fin.castLE h i ≠ j := fun e => hj (e ▸ (show (Fin.castLE h i).val < k from i.isLt))
    simp [ne]

lemma changeRows (A : Mat m n) {h : k ≤ n} {d : Fin k → ℕ}
    {B : Basis (Fin n) ℤ (Vec n)} {T : Basis (Fin k) ℤ (LinearMap.range A.vecMulLinear)}
    (diag : ∀ i, (T i).val = (d i : ℤ) • B (Fin.castLE h i))
    (pos : ∀ i, 0 < d i) :
    ∃ C : Mat m k, Surjective C.vecMulLinear ∧ ∀ x : Vec m, ∀ j : Fin n,
      (x ᵥ* A ᵥ* coords B) j =
      if hj : j.val < k then (x ᵥ* C) ⟨j.val,hj⟩ * (d ⟨j.val,hj⟩ : ℤ) else 0 := by
  let γ := T.equivFun.toLinearMap.comp A.vecMulLinear.rangeRestrict
  let C := (LinearMap.toMatrix' γ)ᵀ
  have shape (x : Vec m) (j : Fin n) : (x ᵥ* A ᵥ* coords B) j =
      if hj : j.val < k then (x ᵥ* C) ⟨j.val,hj⟩ * (d ⟨j.val,hj⟩ : ℤ) else 0 := by
    rw [show x ᵥ* C = γ x by unfold C; rw [vecMul_transpose,LinearMap.toMatrix'_mulVec]]
    exact entry diag (A.vecMulLinear.rangeRestrict x) j
  refine ⟨C,?_,shape⟩
  intro y
  let z := T.equivFun.symm y
  obtain ⟨x,hx⟩ := z.property
  refine ⟨x,?_⟩
  funext i
  have eq := shape x (Fin.castLE h i)
  have he : x ᵥ* A = z.val := hx
  rw [he,entry diag z,dite_eq_left (show (Fin.castLE h i).val < k from i.isLt),
    dite_eq_left (show (Fin.castLE h i).val < k from i.isLt)] at eq
  have te : T.equivFun z = y := T.equivFun.apply_symm_apply _
  rw [te] at eq
  exact mul_right_cancel₀ (show (d i : ℤ) ≠ 0 from Int.ofNat_ne_zero.mpr (pos i).ne') eq.symm

lemma smithShape {D : Mat m n} {d : Fin k → ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (pos : ∀ i, 0 < d i) (chain : ∀ i j, i ≤ j → d i ∣ d j)
    (hd : ∀ i j, D i j = if h : j.val < k then
      (if i.val = j.val then 1 else 0) * (d ⟨j.val,h⟩ : ℤ) else 0) :
    Corner.Smith D k := by
  have supp (i j) : D i j ≠ 0 ↔ i.val = j.val ∧ i.val < k := by
    rw [hd]
    split
    next h =>
      have nz : (d ⟨j.val,h⟩ : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (pos _).ne'
      by_cases eq : i.val = j.val
      · rw [ite_eq_left eq,one_mul]
        exact iff_of_true nz ⟨eq,eq.symm ▸ h⟩
      simp [eq]
    next h => simp; omega
  refine ⟨le_min hm hn,supp,?_,?_⟩
  · intro i j
    rw [hd]
    split
    · split <;> simp
    · exact le_rfl
  intro i j a b hij hab hia
  by_cases hb : b.val < k
  · have hj : j.val < k := by omega
    rw [hd,hd,dite_eq_left hj,dite_eq_left hb,ite_eq_left hij,ite_eq_left hab,one_mul,one_mul]
    exact Int.natCast_dvd_natCast.mpr (chain _ _ (Fin.mk_le_mk.mpr (by omega)))
  rw [hd a b,dite_eq_right hb]
  exact dvd_zero _

theorem certificate (A : Mat m n) :
    ∃ (P : Mat m m) (Q : Mat n n) (k : ℕ), IsUnit P ∧ IsUnit Q ∧
      Corner.Smith (P * A * Q) k ∧ (A.map (Int.cast : ℤ → ℚ)).rank = k := by
  obtain ⟨k,hn,d,pos,chain,B,T,diag⟩ := align (LinearMap.range A.vecMulLinear)
  obtain ⟨C,surj,shape⟩ := changeRows A diag pos
  obtain ⟨hm,W,hw⟩ := sectionBasis C.vecMulLinear surj
  have hp := (units W).1
  have hq := (units B).2
  have hs : Corner.Smith (rows W * A * coords B) k := by
    apply smithShape hm hn pos chain
    intro i j
    change (W i ᵥ* A ᵥ* coords B) j = _
    rw [shape]
    split
    next h =>
      rw [← vecMulLinear_apply,hw]
    · rfl
  exact ⟨rows W,coords B,k,hp,hq,hs,Rank.rank A _ _ _ hp hq rfl hs.size hs.support⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm3.Aligned
