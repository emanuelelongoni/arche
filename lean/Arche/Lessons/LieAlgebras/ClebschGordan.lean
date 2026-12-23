import Mathlib

namespace Arche.Lessons.LieAlgebras.ClebschGordan

open scoped TensorProduct
open TensorProduct
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

noncomputable def act (A : Module.End K V) (B : Module.End K W) :
    Module.End K (V ⊗[K] W) := A.rTensor W + B.lTensor V

lemma pureAction (A : Module.End K V) (B : Module.End K W) (x : V) (y : W) :
    act A B (x ⊗ₜ[K] y) = A x ⊗ₜ[K] y + x ⊗ₜ[K] B y := rfl

/-- ring.lie.clebsch-gordan.proof, step 1. The mixed terms cancel. -/
theorem tensorBracket (A C : Module.End K V) (B D : Module.End K W) :
    act A B * act C D - act C D * act A B = act (A*C-C*A) (B*D-D*B) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,pureAction,map_add,sub_tmul,tmul_sub]
  abel

variable {m n : ℕ}
abbrev Index (m n : ℕ) := Fin (m+1) × Fin (n+1)

/-- ring.lie.clebsch-gordan.proof, step 2. Tensor basis and its weights. -/
theorem tensorBasis {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (A : Module.End ℂ X) (B : Module.End ℂ Y)
    (v : Module.Basis (Fin (m+1)) ℂ X) (w : Module.Basis (Fin (n+1)) ℂ Y)
    (hv : ∀ i, A (v i) = ((m:ℂ)-2*i.val) • v i)
    (hw : ∀ j, B (w j) = ((n:ℂ)-2*j.val) • w j) :
    ∃ b : Module.Basis (Index m n) ℂ (X ⊗[ℂ] Y), ∀ p,
      act A B (b p) = ((m:ℂ)+n-2*(p.1.val+p.2.val)) • b p := by
  refine ⟨v.tensorProduct w, ?_⟩
  rintro ⟨i,j⟩
  simp only [Module.Basis.tensorProduct_apply,pureAction,hv,hw,smul_tmul',tmul_smul]
  rw [← add_tmul]
  congr 1
  module

def mult (m n k : ℕ) :=
  Fintype.card {p : Index m n // k + 2*(p.1.val+p.2.val) = m+n}

lemma pairs (s k : ℕ) (h : k+2*s = m+n) (hm : n ≤ m) :
    mult m n k = min s n + 1 := by
  let e : {p : Index m n // k + 2*(p.1.val+p.2.val) = m+n} ≃ Fin (min s n + 1) :=
    { toFun := fun ⟨⟨i,j⟩,hp⟩ => ⟨j.val,by dsimp at hp; omega⟩
      invFun := fun j => ⟨(⟨s-j.val,by omega⟩,⟨j.val,by omega⟩),by dsimp; omega⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,hp⟩
        dsimp at hp
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · rfl
      right_inv := by intro j; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

lemma absent (k : ℕ) (h : ¬∃ s : ℕ, k+2*s = m+n) : mult m n k = 0 := by
  unfold mult
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun p => h ⟨_,p.property⟩⟩

/-- ring.lie.clebsch-gordan.proof, step 2. Apply the adjacent-weight
difference to all nonnegative indices, including the opposite parity. -/
theorem summands (hm : n ≤ m) (k : ℕ) :
    mult m n k - mult m n (k+2) =
      if m-n ≤ k ∧ k ≤ m+n ∧ (m+n-k)%2 = 0 then 1 else 0 := by
  by_cases h : ∃ s : ℕ, k+2*s = m+n
  · obtain ⟨s,hs⟩ := h
    rw [pairs s k hs hm]
    cases s with
    | zero =>
      rw [absent (k+2) (by rintro ⟨t,ht⟩; omega)]
      split <;> omega
    | succ i =>
      rw [pairs i (k+2) (by omega) hm]
      split <;> omega
  · rw [absent k h]
    split
    · exact (h ⟨(m+n-k)/2,by omega⟩).elim
    · simp

open Module Module.End
lemma diagonalDim {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (T : End ℂ X) (b : Basis ι ℂ X) (a : ι → ℂ) (ha : ∀ i, T (b i) = a i • b i)
    (k : ℂ) (P : ι → Prop) [DecidablePred P] (hp : ∀ i, P i ↔ a i = k) :
    finrank ℂ (T.eigenspace k) = Fintype.card {i // P i} := by
  classical
  let c : {i // P i} → X := fun i => b i.val
  have li : LinearIndependent ℂ c := b.linearIndependent.comp _ Subtype.val_injective
  have eq : T.eigenspace k = Submodule.span ℂ (Set.range c) := by
    apply le_antisymm
    · intro x hx
      have e := mem_eigenspace_iff.mp hx
      rw [← b.sum_repr x]
      apply Submodule.sum_mem
      intro i _
      by_cases h : P i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,h⟩,rfl⟩)
      have co : (b.coord i).comp T = a i • b.coord i := by
        apply b.ext
        intro j
        by_cases ij : i = j
        · subst j; simp [ha]
        simp [ha,ij]
      have z := LinearMap.congr_fun co x
      simp only [LinearMap.comp_apply,e,map_smul,LinearMap.smul_apply,smul_eq_mul] at z
      have nz := mt (hp i).mpr h
      have zero : b.repr x i = 0 := (mul_eq_zero.mp
        (show (a i-k)*b.coord i x = 0 by rw [sub_mul,← z,sub_self])).resolve_left
          (sub_ne_zero.mpr nz)
      rw [zero,zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi⟩,rfl⟩
      exact mem_eigenspace_iff.mpr ((ha i).trans (by rw [(hp i).mp hi]))
  rw [eq,finrank_span_eq_card li]

/-- ring.lie.clebsch-gordan.proof, step 2. Actual eigenspace dimensions
give the required multiplicities under the cited difference rule. -/
theorem tensorDifference {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (A : End ℂ X) (B : End ℂ Y)
    (v : Basis (Fin (m+1)) ℂ X) (w : Basis (Fin (n+1)) ℂ Y)
    (hv : ∀ i, A (v i) = ((m:ℂ)-2*i.val) • v i)
    (hw : ∀ j, B (w j) = ((n:ℂ)-2*j.val) • w j)
    (hm : n ≤ m) (k : ℕ) :
    finrank ℂ ((act A B).eigenspace (k:ℂ)) - finrank ℂ ((act A B).eigenspace ((k+2:ℕ):ℂ)) =
      if m-n ≤ k ∧ k ≤ m+n ∧ (m+n-k)%2 = 0 then 1 else 0 := by
  obtain ⟨b,hb⟩ := tensorBasis A B v w hv hw
  have eq (t : ℕ) : finrank ℂ ((act A B).eigenspace (t:ℂ)) = mult m n t := by
    unfold mult
    apply diagonalDim _ b _ hb
    intro i
    rw [sub_eq_iff_eq_add,eq_comm (a := (m:ℂ)+n)]
    norm_cast
  rw [eq,eq,summands hm]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
/-- ring.lie.clebsch-gordan.proof, step 1. Assemble the tensor representation. -/
theorem tensorRep {L : Type*} [LieRing L] [LieAlgebra K L]
    (ρ : L →ₗ⁅K⁆ End K V) (σ : L →ₗ⁅K⁆ End K W) :
    ∃ τ : L →ₗ⁅K⁆ End K (V ⊗[K] W), ∀ x v w,
      τ x (v ⊗ₜ[K] w) = ρ x v ⊗ₜ[K] w + v ⊗ₜ[K] σ x w := by
  let τ : L →ₗ⁅K⁆ End K (V ⊗[K] W) :=
    { toFun := fun x => act (ρ x) (σ x)
      map_add' := by
        intro x y
        apply TensorProduct.ext'
        intro v w
        simp only [map_add,LinearMap.add_apply,pureAction,add_tmul,tmul_add]
        abel
      map_smul' := by
        intro c x
        apply TensorProduct.ext'
        intro v w
        simp only [map_smul,LinearMap.smul_apply,pureAction,smul_add,smul_tmul',tmul_smul,
          RingHom.id_apply]
      map_lie' := by
        intro x y
        rw [LieHom.map_lie,LieHom.map_lie]
        exact (tensorBracket (ρ x) (ρ y) (σ x) (σ y)).symm }
  exact ⟨τ,fun _ _ _ => rfl⟩

end Arche.Lessons.LieAlgebras.ClebschGordan
