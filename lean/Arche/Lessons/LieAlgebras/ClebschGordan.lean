import Arche.Lessons.LieAlgebras.Reducible

/-! ring.lie.clebsch-gordan.proof: the tensor product of two representations, and the summands of
`V_m ⊗ V_n`, found by counting the eigenvalues of `h`. -/
noncomputable section
namespace Arche.Lessons.LieAlgebras.ClebschGordan
open Module Module.End TensorProduct
open Sl2 (Space up down wt unitVec)
open Shared Reducible
attribute [local instance 100] LieRing.ofAssociativeRing

section tensor
variable {K L V W : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Step 1. The formula `x(v ⊗ w) = xv ⊗ w + v ⊗ xw` defines a representation: in the bracket the terms
`xv ⊗ yw` and `yv ⊗ xw` cancel. -/
def tensor (ρ : Rep K L V) (σ : Rep K L W) : Rep K L (V ⊗[K] W) where
  toFun x := (ρ x).rTensor W + (σ x).lTensor V
  map_add' x y := by
    ext v w
    simp
    abel
  map_smul' c x := by
    ext v w
    simp [smul_tmul']
  map_lie' {x y} := by
    ext v w
    simp only [LieHom.map_lie,LieRing.of_associative_ring_bracket,AlgebraTensorModule.curry_apply,
      curry_apply,LinearMap.coe_restrictScalars,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,mul_apply_eq_comp,map_add,sub_tmul,tmul_sub]
    abel

@[simp] lemma tensor_tmul (ρ : Rep K L V) (σ : Rep K L W) (x : L) (v : V) (w : W) :
    tensor ρ σ x (v ⊗ₜ w) = ρ x v ⊗ₜ w + v ⊗ₜ σ x w := rfl
end tensor

variable (m n : ℕ)

/-- Step 2. The vectors `v_i ⊗ w_j` form a basis of eigenvectors of `h` with the eigenvalues
`m + n - 2(i + j)`. -/
lemma eigenvalues (μ : ℂ) :
    finrank ℂ (eigenspace (tensor (model m) (model n) Shared.h) μ) =
      Nat.card {p : Fin (m+1) × Fin (n+1) // (m:ℂ) + n - 2 * (p.1.val + p.2.val) = μ} := by
  refine (diagonal ((Pi.basisFun ℂ (Fin (m+1))).tensorProduct (Pi.basisFun ℂ (Fin (n+1))))
    (fun p => (m:ℂ) + n - 2 * (p.1.val + p.2.val)) (fun p => ?_) μ).2.2
  have a := (Sl2.model m).1 p.1
  have b := (Sl2.model n).1 p.2
  simp only [unitVec] at a b
  rw [Module.Basis.tensorProduct_apply,Pi.basisFun_apply,Pi.basisFun_apply,tensor_tmul,model,model,
    toRep_h,toRep_h,a,b,tmul_smul,← smul_tmul',← add_smul]
  congr 1
  ring

/-- Step 2. For `s ≤ m` the number of the pairs with `i + j = s` is `s + 1` if `s ≤ n`, and `n + 1` if
`n ≤ s`. -/
lemma pairs {s : ℕ} (hs : s ≤ m) :
    Nat.card {p : Fin (m+1) × Fin (n+1) // p.1.val + p.2.val = s} = min s n + 1 := by
  have e : {p : Fin (m+1) × Fin (n+1) // p.1.val + p.2.val = s} ≃ Fin (min s n + 1) := {
    toFun := fun p => ⟨p.val.2.val,by have := p.prop; omega⟩
    invFun := fun j => ⟨(⟨s - j.val,by omega⟩,⟨j.val,by omega⟩),by
      change s - j.val + j.val = s
      omega⟩
    left_inv := fun p => by
      have := p.prop
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext rfl))
      change s - p.val.2.val = p.val.1.val
      omega
    right_inv := fun j => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]

/-- The multiplicity of the eigenvalue `m + n - 2s`. -/
lemma multiplicity {k s : ℕ} (hk : m + n = k + 2 * s) (hs : s ≤ m) :
    finrank ℂ (eigenspace (tensor (model m) (model n) Shared.h) (k:ℂ)) = min s n + 1 := by
  rw [eigenvalues,← pairs m n hs]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  rw [sub_eq_iff_eq_add]
  constructor
  · intro h
    have : m + n = k + 2 * (p.1.val + p.2.val) := by exact_mod_cast h
    omega
  · intro h
    have : m + n = k + 2 * (p.1.val + p.2.val) := by omega
    exact_mod_cast this

/-- There are no other eigenvalues `k ≥ 0`. -/
lemma noOther {k : ℕ} (hk : ∀ s, m + n ≠ k + 2 * s) :
    finrank ℂ (eigenspace (tensor (model m) (model n) Shared.h) (k:ℂ)) = 0 := by
  rw [eigenvalues]
  have : IsEmpty {p : Fin (m+1) × Fin (n+1) // (m:ℂ) + n - 2 * (p.1.val + p.2.val) = k} := by
    refine ⟨fun p => hk (p.val.1.val + p.val.2.val) ?_⟩
    have := sub_eq_iff_eq_add.mp p.prop
    exact_mod_cast this
  exact Nat.card_of_isEmpty

/-- Step 2. The multiplicity grows by 1 from `s - 1` to `s ≤ n` and then stays the same, so the summands
are `V_{m+n-2s}` for `0 ≤ s ≤ n`. -/
theorem summands (h : n ≤ m) : Iso (tensor (model m) (model n))
    (sum fun s : Fin (n+1) => model (m + n - 2 * s.val)) := by
  refine determined _ (fun s : Fin (n+1) => m + n - 2 * s.val) fun k => ?_
  have e : (k + 2 : ℂ) = (k + 2 : ℕ) := by push_cast; rfl
  rw [e]
  by_cases hk : ∃ s, m + n = k + 2 * s
  · obtain ⟨s,hs⟩ := hk
    rw [multiplicity m n hs (by omega)]
    have next : finrank ℂ (eigenspace (tensor (model m) (model n) Shared.h) ((k + 2 : ℕ) : ℂ)) =
        min s (n + 1) := by
      cases s with
      | zero => rw [noOther m n (by omega)]; simp
      | succ s => rw [multiplicity m n (s := s) (by omega) (by omega)]; omega
    rw [next]
    by_cases sn : s ≤ n
    · have : Unique {j : Fin (n+1) // m + n - 2 * j.val = k} :=
        ⟨⟨⟨⟨s,by omega⟩,by change m + n - 2 * s = k; omega⟩⟩,fun j => Subtype.ext (Fin.ext (by
          have := j.prop
          change j.val.val = s
          omega))⟩
      rw [Nat.card_unique]
      omega
    · have : IsEmpty {j : Fin (n+1) // m + n - 2 * j.val = k} := ⟨fun j => by
        have := j.prop
        omega⟩
      rw [Nat.card_of_isEmpty]
      omega
  · push Not at hk
    rw [noOther m n hk,noOther m n fun s => by have := hk (s+1); omega]
    have : IsEmpty {j : Fin (n+1) // m + n - 2 * j.val = k} := ⟨fun j => hk j.val.val (by
      have := j.prop
      omega)⟩
    rw [Nat.card_of_isEmpty]

/-- ring.lie.clebsch-gordan.proof. For representations `ρ`, `σ` of any Lie algebra `L` over a field on
`V` and `W` there is exactly one representation of `L` on `V ⊗ W` with `x(v ⊗ w) = xv ⊗ w + v ⊗ xw`. For
`m ≥ n ≥ 0` the representation `V_m ⊗ V_n` of `sl₂(ℂ)` with this formula is isomorphic to the direct sum
of the `V_{m+n-2s}` for `s = 0, 1, …, n`. -/
theorem clebschGordan.{u,v,w,w'} :
    (∀ (K : Type u) (L : Type v) (V : Type w) (W : Type w') [Field K] [LieRing L] [LieAlgebra K L]
      [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (ρ : Rep K L V) (σ : Rep K L W),
      ∃! τ : Rep K L (V ⊗[K] W), ∀ x v w, τ x (v ⊗ₜ w) = ρ x v ⊗ₜ w + v ⊗ₜ σ x w) ∧
    ∀ m n : ℕ, n ≤ m → ∀ τ : Rep ℂ sl2 (Space m ⊗[ℂ] Space n),
      (∀ x v w, τ x (v ⊗ₜ w) = model m x v ⊗ₜ w + v ⊗ₜ model n x w) →
      Iso τ (sum fun s : Fin (n+1) => model (m + n - 2 * s.val)) := by
  have unique {K : Type u} {L : Type v} {V : Type w} {W : Type w'} [Field K] [LieRing L]
      [LieAlgebra K L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {ρ : Rep K L V}
      {σ : Rep K L W} {τ : Rep K L (V ⊗[K] W)}
      (h : ∀ x v w, τ x (v ⊗ₜ w) = ρ x v ⊗ₜ w + v ⊗ₜ σ x w) : τ = tensor ρ σ :=
    LieHom.ext fun x => TensorProduct.ext' fun v w => h x v w
  refine ⟨fun K L V W _ _ _ _ _ _ _ ρ σ => ⟨tensor ρ σ,fun _ _ _ => rfl,fun τ h => unique h⟩,
    fun m n hn τ h => ?_⟩
  have : τ = tensor (model m) (model n) := LieHom.ext fun x => TensorProduct.ext' fun v w => h x v w
  exact this ▸ summands m n hn

end Arche.Lessons.LieAlgebras.ClebschGordan
