import Arche.Lessons.LieRepresentations.EgThree

set_option linter.unusedSectionVars false
namespace Arche.Lessons.LieRepresentations.Square
open LieModule Module Sl3 Highest SlThree EgThree
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
/- The action of sl₃(ℂ) on a tensor product is found as such, not as a restriction of the
action of all matrices. Both are the same by definition. -/
attribute [-instance] LieSubalgebra.instBracketSubtypeMem
attribute [local instance 2000] TensorProduct.LieModule.lieRingModule TensorProduct.LieModule.lieModule
noncomputable section

section Sums
variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup X] [Module ℂ X] [LieRingModule L X] [LieModule ℂ L X]
  [AddCommGroup Y] [Module ℂ Y] [LieRingModule L Y] [LieModule ℂ L Y]

/-- If each vector of V is i(x)+k(y) in exactly one way, V is the direct sum of X and Y. -/
lemma sum_iso (i : X →ₗ⁅ℂ,L⁆ V) (k : Y →ₗ⁅ℂ,L⁆ V) (inj : ∀ x y, i x + k y = 0 → x = 0 ∧ y = 0)
    (sur : ∀ v, ∃ x y, i x + k y = v) : Nonempty (V ≃ₗ⁅ℂ,L⁆ X × Y) := by
  let T : X × Y →ₗ⁅ℂ,L⁆ V := i.comp first + k.comp second
  have t (p : X × Y) : T p = i p.1 + k p.2 := rfl
  refine ⟨(Maps.equivOf T ⟨?_,?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro p hp
    rw [t] at hp
    obtain ⟨a,b⟩ := inj _ _ hp
    exact Prod.ext a b
  · intro v
    obtain ⟨x,y,h⟩ := sur v
    exact ⟨(x,y),h⟩
end Sums

/-! ### Symmetric and alternating tensors -/
abbrev VV := Column ⊗[ℂ] Column
/-- s_ij and a_ij. -/
def s (i j : Fin 3) : VV := u i ⊗ₜ u j + u j ⊗ₜ u i
def a (i j : Fin 3) : VV := u i ⊗ₜ u j - u j ⊗ₜ u i
lemma s_symm (i j) : s i j = s j i := add_comm _ _
lemma a_symm (i j) : a i j = -a j i := (neg_sub _ _).symm

lemma lie_scalar (x : L) (c : ℂ) (t : VV) : ⁅x,c • t⁆ = c • ⁅x,t⁆ := lie_smul c x t
lemma minus (t : VV) : (-1:ℂ) • t = -t := by module

lemma lie_s (x : L) (i j) : ⁅x,s i j⁆ = (⁅x,u i⁆ ⊗ₜ u j + u i ⊗ₜ ⁅x,u j⁆) +
    (⁅x,u j⁆ ⊗ₜ u i + u j ⊗ₜ ⁅x,u i⁆) := by
  rw [s,lie_add,TensorProduct.LieModule.lie_tmul_right,TensorProduct.LieModule.lie_tmul_right]
lemma lie_a (x : L) (i j) : ⁅x,a i j⁆ = (⁅x,u i⁆ ⊗ₜ u j + u i ⊗ₜ ⁅x,u j⁆) -
    (⁅x,u j⁆ ⊗ₜ u i + u j ⊗ₜ ⁅x,u i⁆) := by
  rw [a,lie_sub,TensorProduct.LieModule.lie_tmul_right,TensorProduct.LieModule.lie_tmul_right]

lemma f₁u₁ : ⁅f₁,u 1⁆ = 0 := by columns
lemma f₁u₂ : ⁅f₁,u 2⁆ = 0 := by columns
lemma f₂u₀ : ⁅f₂,u 0⁆ = 0 := by columns
lemma f₂u₂ : ⁅f₂,u 2⁆ = 0 := by columns
lemma e₁u₀ : ⁅e₁,u 0⁆ = 0 := by columns
lemma e₂u₀ : ⁅e₂,u 0⁆ = 0 := by columns
lemma e₁u₁ : ⁅e₁,u 1⁆ = u 0 := by columns
lemma e₂u₁ : ⁅e₂,u 1⁆ = 0 := by columns

/-- s_11 = 2 u_1 ⊗ u_1 has the highest weight (2,0). -/
lemma s_highest : IsHighest (s 0 0) 2 0 := by
  have t := tensor u_highest u_highest
  have d : s 0 0 = (2:ℂ) • (u 0 ⊗ₜ[ℂ] u 0) := by rw [s,two_smul]
  obtain ⟨n,⟨w1,w2⟩,k1,k2⟩ := t
  refine ⟨by rw [d]; exact smul_ne_zero two_ne_zero n,⟨?_,?_⟩,?_,?_⟩ <;> rw [d,lie_scalar]
  · rw [w1,smul_comm]; norm_num
  · rw [w2,smul_comm]; norm_num
  · rw [k1,smul_zero]
  · rw [k2,smul_zero]

/-- The alternating functional with the value 1 on a_12. -/
lemma a_ne : a 0 1 ≠ 0 := by
  intro z
  have t := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (ζ 0) (ζ 1)) z
  simp [a,u,ζ] at t

/-- a_12 has the highest weight (0,1). -/
lemma a_highest : IsHighest (a 0 1) 0 1 := by
  refine ⟨a_ne,⟨?_,?_⟩,?_,?_⟩ <;> rw [lie_a]
  · rw [u_highest.2.1.1,wu₁.1,a]
    simp only [TensorProduct.tmul_smul,← TensorProduct.smul_tmul']; module
  · rw [u_highest.2.1.2,wu₁.2,a]
    simp only [TensorProduct.tmul_smul,← TensorProduct.smul_tmul']; module
  · rw [e₁u₀,e₁u₁]; simp
  · rw [e₂u₀,e₂u₁]; simp

/-- The subspaces S and A that s_11 and a_12 generate. -/
abbrev S := gen s_highest
abbrev A := gen a_highest

/-- Step 1. S contains all s_ij. -/
lemma s_mem (i j : Fin 3) : s i j ∈ S := by
  have half {y : VV} (t : (2:ℂ) • y ∈ S) : y ∈ S := (S.toSubmodule.smul_mem_iff two_ne_zero).mp t
  have m00 : s 0 0 ∈ S := mem_gen s_highest
  have m01 : s 0 1 ∈ S := half (by
    have t := S.lie_mem (x := f₁) m00
    rw [lie_s,f₁u₀] at t
    have q : (2:ℂ) • s 0 1 = u 1 ⊗ₜ u 0 + u 0 ⊗ₜ u 1 + (u 1 ⊗ₜ u 0 + u 0 ⊗ₜ u 1) := by
      rw [s]; module
    rw [q]; exact t)
  have m11 : s 1 1 ∈ S := by
    have t := S.lie_mem (x := f₁) m01
    rw [lie_s,f₁u₀,f₁u₁] at t
    simpa [s] using t
  have m02 : s 0 2 ∈ S := by
    have t := S.lie_mem (x := f₂) m01
    rw [lie_s,f₂u₀,f₂u₁] at t
    simpa [s] using t
  have m12 : s 1 2 ∈ S := by
    have t := S.lie_mem (x := f₁) m02
    rw [lie_s,f₁u₀,f₁u₂] at t
    simpa [s] using t
  have m22 : s 2 2 ∈ S := by
    have t := S.lie_mem (x := f₂) m12
    rw [lie_s,f₂u₁,f₂u₂] at t
    simpa [s] using t
  fin_cases i <;> fin_cases j
  exacts [m00,m01,m02,s_symm 0 1 ▸ m01,m11,m12,s_symm 0 2 ▸ m02,s_symm 1 2 ▸ m12,m22]

/-- Step 2. A contains all a_ij. -/
lemma a_mem (i j : Fin 3) : a i j ∈ A := by
  have m01 : a 0 1 ∈ A := mem_gen a_highest
  have m02 : a 0 2 ∈ A := by
    have t := A.lie_mem (x := f₂) m01
    rw [lie_a,f₂u₀,f₂u₁] at t
    simpa [a] using t
  have m12 : a 1 2 ∈ A := by
    have t := A.lie_mem (x := f₁) m02
    rw [lie_a,f₁u₀,f₁u₂] at t
    simpa [a] using t
  have z (i) : a i i ∈ A := by rw [a,sub_self]; exact A.zero_mem
  have n {i j} (m : a i j ∈ A) : a j i ∈ A := by rw [a_symm]; exact A.neg_mem m
  fin_cases i <;> fin_cases j
  exacts [z 0,m01,m02,n m01,z 1,m12,n m02,n m12,z 2]

/-- The exchange of the factors commutes with the action, so the symmetric and the alternating
tensors are invariant. -/
def swap : VV →ₗ[ℂ] VV := TensorProduct.comm ℂ Column Column
lemma swap_lie (x : L) (t : VV) : swap ⁅x,t⁆ = ⁅x,swap t⁆ := by
  induction t using TensorProduct.inductionOn with
  | add p q hp hq => rw [lie_add,map_add,map_add,lie_add,hp,hq]
  | tmul v w =>
    change swap ⁅x,v ⊗ₜ[ℂ] w⁆ = ⁅x,w ⊗ₜ[ℂ] v⁆
    rw [TensorProduct.LieModule.lie_tmul_right,TensorProduct.LieModule.lie_tmul_right,map_add,
      add_comm]
    rfl
/-- The tensors with swap t = c t. -/
def part (c : ℂ) : LieSubmodule ℂ L VV :=
  { Module.End.eigenspace swap c with
    lie_mem := by
      intro x t ht
      have ht : swap t = c • t := Module.End.mem_eigenspace_iff.mp ht
      apply Module.End.mem_eigenspace_iff.mpr
      rw [swap_lie,ht,lie_scalar] }
lemma mem_part (c : ℂ) (t : VV) : t ∈ part c ↔ swap t = c • t := Module.End.mem_eigenspace_iff

lemma S_le : S ≤ part 1 := gen_le _ _ (by
  rw [mem_part,one_smul,s,map_add]; rfl)
lemma A_le : A ≤ part (-1) := gen_le _ _ (by
  rw [mem_part,minus,a,map_sub]; exact (neg_sub _ _).symm)

/-- The coordinates of a tensor. -/
def B : Basis (Fin 3 × Fin 3) ℂ VV := (Pi.basisFun ℂ (Fin 3)).tensorProduct (Pi.basisFun ℂ (Fin 3))
lemma B_apply (p) : B p = u p.1 ⊗ₜ u p.2 := by
  rw [B,Basis.tensorProduct_apply',Pi.basisFun_apply,Pi.basisFun_apply]; rfl

lemma disjoint {p q : VV} (hp : p ∈ S) (hq : q ∈ A) (h : p+q = 0) : p = 0 ∧ q = 0 := by
  have h1 := (mem_part _ _).mp (S_le hp)
  have h2 := (mem_part _ _).mp (A_le hq)
  have h3 := congrArg swap h
  rw [map_add,h1,h2,map_zero] at h3
  have k : (2:ℂ) • p = 0 := by
    calc (2:ℂ) • p = (p+q) + ((1:ℂ) • p + (-1:ℂ) • q) := by module
      _ = 0 := by rw [h,h3,add_zero]
  have hp0 := (smul_eq_zero.mp k).resolve_left two_ne_zero
  exact ⟨hp0,by rwa [hp0,zero_add] at h⟩

lemma covers (t : VV) : ∃ p ∈ S, ∃ q ∈ A, p+q = t := by
  have m : t ∈ S.toSubmodule ⊔ A.toSubmodule := by
    rw [← B.sum_repr t]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    rw [B_apply,show u r.1 ⊗ₜ[ℂ] u r.2 = (1/2:ℂ) • s r.1 r.2 + (1/2:ℂ) • a r.1 r.2 by
      rw [s,a]; module]
    exact Submodule.add_mem_sup (S.smul_mem _ (s_mem _ _)) (A.smul_mem _ (a_mem _ _))
  exact Submodule.mem_sup.mp m

/-- The dimensions 6 and 3: the six s_ij with i ≤ j span S, the three a_ij with i < j span A,
and together there are 9. -/
lemma dims : finrank ℂ S = 6 ∧ finrank ℂ A = 3 := by
  let P := Submodule.span ℂ (Set.range ![s 0 0,s 0 1,s 0 2,s 1 1,s 1 2,s 2 2])
  let Q := Submodule.span ℂ (Set.range ![a 0 1,a 0 2,a 1 2])
  have sP (i j) : s i j ∈ P := by
    have g (k) : ![s 0 0,s 0 1,s 0 2,s 1 1,s 1 2,s 2 2] k ∈ P := Submodule.subset_span ⟨k,rfl⟩
    fin_cases i <;> fin_cases j
    exacts [g 0,g 1,g 2,s_symm 0 1 ▸ g 1,g 3,g 4,s_symm 0 2 ▸ g 2,s_symm 1 2 ▸ g 4,g 5]
  have aQ (i j) : a i j ∈ Q := by
    have g (k) : ![a 0 1,a 0 2,a 1 2] k ∈ Q := Submodule.subset_span ⟨k,rfl⟩
    have z (i) : a i i ∈ Q := by rw [a,sub_self]; exact Q.zero_mem
    have n {i j} (m : a i j ∈ Q) : a j i ∈ Q := by rw [a_symm]; exact Q.neg_mem m
    fin_cases i <;> fin_cases j
    exacts [z 0,g 0,g 1,n (g 0),z 1,g 2,n (g 1),n (g 2),z 2]
  have sym (t : VV) : t + swap t ∈ P := by
    rw [← B.sum_repr t,map_sum,← Finset.sum_add_distrib]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul,← smul_add,B_apply]
    exact P.smul_mem _ (sP r.1 r.2)
  have alt (t : VV) : t - swap t ∈ Q := by
    rw [← B.sum_repr t,map_sum,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul,← smul_sub,B_apply]
    exact Q.smul_mem _ (aQ r.1 r.2)
  have SP : S.toSubmodule ≤ P := by
    intro t ht
    have h := (mem_part _ _).mp (S_le ht)
    have k := sym t
    rw [h,one_smul,← two_smul ℂ] at k
    exact (P.smul_mem_iff two_ne_zero).mp k
  have AQ : A.toSubmodule ≤ Q := by
    intro t ht
    have h := (mem_part _ _).mp (A_le ht)
    have k := alt t
    rw [h,minus,sub_neg_eq_add,← two_smul ℂ] at k
    exact (Q.smul_mem_iff two_ne_zero).mp k
  have dS : finrank ℂ S ≤ 6 := (Submodule.finrank_mono SP).trans (finrank_range_le_card _)
  have dA : finrank ℂ A ≤ 3 := (Submodule.finrank_mono AQ).trans (finrank_range_le_card _)
  have c : IsCompl S.toSubmodule A.toSubmodule := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      exact (disjoint h1 (A.neg_mem h2) (add_neg_cancel x)).1
    · rw [codisjoint_iff,eq_top_iff]
      intro t _
      exact Submodule.mem_sup.mpr (covers t)
  have t := Submodule.finrank_add_eq_of_isCompl c
  have n : finrank ℂ VV = 9 := by rw [finrank_eq_card_basis B]; simp
  rw [n] at t
  change finrank ℂ S + finrank ℂ A = 9 at t
  omega

lemma S_iso : Nonempty ((Vab 2 0).V ≃ₗ⁅ℂ,L⁆ S) := by
  obtain ⟨v,hv⟩ := Vab_highest 2 0
  have := irreducible s_highest
  have h : IsHighest (⟨_,mem_gen s_highest⟩ : S) 2 0 := ⟨fun z => s_highest.1 (congrArg Subtype.val z),
    ⟨Subtype.ext s_highest.2.1.1,Subtype.ext s_highest.2.1.2⟩,Subtype.ext s_highest.2.2.1,
    Subtype.ext s_highest.2.2.2⟩
  exact same_weight (by simpa using hv) h

lemma A_iso : Nonempty ((Vab 0 1).V ≃ₗ⁅ℂ,L⁆ A) := by
  obtain ⟨v,hv⟩ := Vab_highest 0 1
  have := irreducible a_highest
  have h : IsHighest (⟨_,mem_gen a_highest⟩ : A) 0 1 := ⟨fun z => a_highest.1 (congrArg Subtype.val z),
    ⟨Subtype.ext a_highest.2.1.1,Subtype.ext a_highest.2.1.2⟩,Subtype.ext a_highest.2.2.1,
    Subtype.ext a_highest.2.2.2⟩
  exact same_weight (by simpa using hv) h

lemma first_square : Nonempty (VV ≃ₗ⁅ℂ,L⁆ (Vab 2 0).V × (Vab 0 1).V) ∧
    finrank ℂ (Vab 2 0).V = 6 ∧ finrank ℂ (Vab 0 1).V = 3 := by
  obtain ⟨T⟩ := S_iso
  obtain ⟨R⟩ := A_iso
  refine ⟨sum_iso (S.incl.comp T.toLieModuleHom) (A.incl.comp R.toLieModuleHom) ?_ ?_,
    T.toLinearEquiv.finrank_eq.trans dims.1,R.toLinearEquiv.finrank_eq.trans dims.2⟩
  · intro x y h
    obtain ⟨p,q⟩ := disjoint (T x).property (R y).property h
    exact ⟨T.injective ((Subtype.ext p).trans (map_zero T).symm),
      R.injective ((Subtype.ext q).trans (map_zero R).symm)⟩
  · intro v
    obtain ⟨p,hp,q,hq,h⟩ := covers v
    refine ⟨T.symm ⟨p,hp⟩,R.symm ⟨q,hq⟩,?_⟩
    change (T (T.symm ⟨p,hp⟩) : VV) + (R (R.symm ⟨q,hq⟩) : VV) = v
    rw [LieModuleEquiv.apply_symm_apply,LieModuleEquiv.apply_symm_apply]; exact h

/-! ### Step 3. The product with the dual space -/
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
/-- The action on matrices is T ↦ xT - Tx. -/
lemma lie_M (x : L) (T : M) : ⁅x,T⁆ = x.val * T - T * x.val := rfl

/-- v ⊗ φ goes to the matrix of w ↦ φ(w) v. -/
def toM : Column ⊗[ℂ] Row →ₗ[ℂ] M := TensorProduct.lift (LinearMap.mk₂ ℂ
  (fun v φ => Matrix.of fun i j => φ (u j) * v i)
  (fun v w φ => by ext i j; simp [mul_add]) (fun c v φ => by ext i j; simp; ring)
  (fun v φ ψ => by ext i j; simp [add_mul]) (fun c v φ => by ext i j; simp; ring))
lemma toM_tmul (v : Column) (φ : Row) (i j) : toM (v ⊗ₜ φ) i j = φ (u j) * v i := rfl
/-- This is the matrix of w ↦ φ(w) v. -/
lemma toM_mulVec (v w : Column) (φ : Row) : (toM (v ⊗ₜ φ)).mulVec w = φ w • v := by
  have t := LinearMap.congr_fun (row_sum φ) w
  ext i
  rw [t]
  simp only [Matrix.mulVec,dotProduct,toM_tmul,Fin.sum_univ_three,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,ζ,LinearMap.proj_apply]
  ring

lemma mulVec_ext {P Q : M} (h : ∀ w, P.mulVec w = Q.mulVec w) : P = Q :=
  Matrix.toLin'.injective (LinearMap.ext h)

lemma toM_lie (x : L) (t) : toM ⁅x,t⁆ = ⁅x,toM t⁆ := by
  induction t using TensorProduct.inductionOn with
  | add p q hp hq => rw [lie_add,map_add,map_add,lie_add,hp,hq]
  | tmul v φ =>
    apply mulVec_ext
    intro w
    rw [TensorProduct.LieModule.lie_tmul_right,map_add,Matrix.add_mulVec,toM_mulVec,toM_mulVec,
      row,lie_M,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,toM_mulVec,
      toM_mulVec,Matrix.mulVec_smul,neg_smul,column,column]
    abel

lemma toM_bijective : Function.Bijective toM := by
  have sur : Function.Surjective toM := by
    intro T
    refine ⟨∑ i, ∑ j, T i j • (u i ⊗ₜ ζ j),?_⟩
    ext a b
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,toM_tmul,smul_eq_mul]
    simp [u,ζ,Pi.single_apply,Finset.sum_ite_eq]
  have d : finrank ℂ (Column ⊗[ℂ] Row) = finrank ℂ M := by
    rw [finrank_tensorProduct,Module.finrank_matrix]
    simp [Subspace.dual_finrank_eq]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mpr sur,sur⟩

def toMequiv : Column ⊗[ℂ] Row ≃ₗ⁅ℂ,L⁆ M :=
  Maps.equivOf { toM with map_lie' := fun {x t} => toM_lie x t } toM_bijective

/-- The matrices of trace 0 inside all matrices. -/
def inc : L →ₗ⁅ℂ,L⁆ M :=
  { (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ).toSubmodule.subtype with
    map_lie' := fun {x y} => LieAlgebra.SpecialLinear.sl_bracket _ _ x y }
lemma inc_apply (x : L) : inc x = x.val := rfl

/-- The multiples of the unit matrix, with the action zero. -/
def scalar : one.V →ₗ⁅ℂ,L⁆ M :=
  { (LinearMap.toSpanSingleton ℂ M 1 : ℂ →ₗ[ℂ] M) with
    map_lie' := fun {x c} => by
      change (0:ℂ) • (1:M) = ⁅x,(show ℂ from c) • (1:M)⁆
      rw [lie_M,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self,zero_smul] }
lemma scalar_apply (c : ℂ) : scalar c = c • (1:M) := rfl

lemma one_iso : Nonempty ((Vab 0 0).V ≃ₗ⁅ℂ,L⁆ one.V) := by
  obtain ⟨c,nc⟩ := one_exists
  have d : finrank ℂ one.V = 1 := finrank_self ℂ
  have irr : IsIrreducible ℂ L one.V := by
    apply irreducible_of_gen (one_highest nc)
    rw [eq_top_iff]
    intro x _
    obtain ⟨r,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' c nc).mp d x
    exact (gen (one_highest nc)).smul_mem _ (mem_gen (one_highest nc))
  obtain ⟨v,hv⟩ := Vab_highest 0 0
  exact same_weight (by simpa using hv) (one_highest nc)

lemma second_square : Nonempty (Column ⊗[ℂ] Row ≃ₗ⁅ℂ,L⁆ (Vab 1 1).V × (Vab 0 0).V) ∧
    finrank ℂ (Vab 1 1).V = 8 ∧ finrank ℂ (Vab 0 0).V = 1 := by
  obtain ⟨T⟩ := adjoint_iso
  obtain ⟨R⟩ := one_iso
  have iso : Nonempty (M ≃ₗ⁅ℂ,L⁆ (Vab 1 1).V × (Vab 0 0).V) := by
    apply sum_iso (inc.comp T.symm.toLieModuleHom) (scalar.comp R.toLieModuleHom)
    · intro x y h
      change (T.symm x).val + (show ℂ from R y) • (1:M) = 0 at h
      have t : Matrix.trace (T.symm x).val = 0 := (T.symm x).property
      have k := congrArg Matrix.trace h
      rw [Matrix.trace_add,t,Matrix.trace_smul,Matrix.trace_one] at k
      have z : (show ℂ from R y) = 0 := by
        rw [zero_add,Matrix.trace_zero] at k
        exact (smul_eq_zero.mp k).resolve_right (by simp)
      rw [z,zero_smul,add_zero] at h
      exact ⟨T.symm.injective ((Subtype.ext h).trans (map_zero T.symm).symm),
        R.injective (Eq.trans z (map_zero R).symm)⟩
    · intro P
      let c : ℂ := Matrix.trace P/3
      have q : P - c • (1:M) ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ := by
        change Matrix.trace (P - c • (1:M)) = 0
        rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
        simp [c]
      refine ⟨T ⟨_,q⟩,R.symm (show one.V from c),?_⟩
      change inc (T.symm (T ⟨_,q⟩)) + scalar (R (R.symm (show one.V from c))) = P
      rw [LieModuleEquiv.symm_apply_apply,LieModuleEquiv.apply_symm_apply]
      exact sub_add_cancel P (c • (1:M))
  obtain ⟨K⟩ := iso
  have d0 : finrank ℂ (Vab 0 0).V = 1 := R.toLinearEquiv.finrank_eq.trans (finrank_self ℂ)
  have d := K.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,Module.finrank_matrix,d0] at d
  exact ⟨⟨toMequiv.trans K⟩,by simp at d; omega,d0⟩

/-- x.ring.lie-representations.square.solution. V ⊗ V ≅ V(2,0) ⊕ V(0,1) with the dimensions
6 and 3, and V ⊗ V* ≅ V(1,1) ⊕ V(0,0) with the dimensions 8 and 1. -/
theorem square :
    (∀ a b, IsIrreducible ℂ L (Vab a b).V ∧ ∃ v : (Vab a b).V, IsHighest v (a:ℂ) (b:ℂ)) ∧
    (Nonempty (Column ⊗[ℂ] Column ≃ₗ⁅ℂ,L⁆ (Vab 2 0).V × (Vab 0 1).V) ∧
      finrank ℂ (Vab 2 0).V = 6 ∧ finrank ℂ (Vab 0 1).V = 3) ∧
    (Nonempty (Column ⊗[ℂ] Row ≃ₗ⁅ℂ,L⁆ (Vab 1 1).V × (Vab 0 0).V) ∧
      finrank ℂ (Vab 1 1).V = 8 ∧ finrank ℂ (Vab 0 0).V = 1) :=
  ⟨fun a b => ⟨inferInstance,Vab_highest a b⟩,first_square,second_square⟩
end
end Arche.Lessons.LieRepresentations.Square
