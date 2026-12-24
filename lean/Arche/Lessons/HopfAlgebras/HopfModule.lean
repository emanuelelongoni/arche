import Arche.Lessons.HopfAlgebras.Antipode
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-! Right Hopf modules and the isomorphism `M^co ⊗ H ≃ M`. -/

namespace Arche.Lessons.HopfAlgebras.HopfModule

open TensorProduct Coalgebra HopfAlgebra

/-- A right Hopf module over `H`: a right action `act m h = mh` and a right coaction
`coact = ρ : M → M ⊗ H`, with the rules of `ring.hopf.hopf-module`. -/
structure RightHopfModule (k H M : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] where
  /-- the action `(m, h) ↦ mh` -/
  act : M →ₗ[k] H →ₗ[k] M
  /-- the coaction `ρ` -/
  coact : M →ₗ[k] M ⊗[k] H
  act_one : ∀ m, act m 1 = m
  act_mul : ∀ m a b, act m (a * b) = act (act m a) b
  coassoc : ∀ m, TensorProduct.assoc k M H H (coact.rTensor H (coact m)) =
    (comul (R := k)).lTensor M (coact m)
  counit : ∀ m, TensorProduct.rid k M ((counit (R := k)).lTensor M (coact m)) = m
  /-- `ρ(mh) = ∑ m₀h₁ ⊗ m₁h₂` -/
  coact_act : ∀ m h, coact (act m h) =
    TensorProduct.map (TensorProduct.lift act) (LinearMap.mul' k H)
      (TensorProduct.tensorTensorTensorComm k M H H H (coact m ⊗ₜ comul h))

noncomputable section

variable {k H M : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]

/-- Splitting the second factor of `Δ h` again gives the same as splitting the first. -/
lemma regroup {V ι : Type*} [AddCommGroup V] [Module k V] (G : H ⊗[k] (H ⊗[k] H) →ₗ[k] V)
    {h : H} (r : Repr k h ι) :
    ∑ i ∈ r.index, G (r.left i ⊗ₜ comul (r.right i)) =
      ∑ i ∈ r.index, G (TensorProduct.assoc k H H H (comul (r.left i) ⊗ₜ r.right i)) := by
  have := congrArg G (coassoc_apply (R := k) h)
  rw [← r.eq] at this
  simpa using this.symm

namespace RightHopfModule
variable (X : RightHopfModule k H M)

/-- The coinvariants `{m | ρ m = m ⊗ 1}`. -/
def coinv : Submodule k M :=
  LinearMap.eqLocus X.coact ((TensorProduct.mk k M H).flip 1)

lemma mem_coinv {m : M} : m ∈ X.coinv ↔ X.coact m = m ⊗ₜ 1 := Iff.rfl

/-- `P(m) = ∑ m₀ S(m₁)`. -/
def P : M →ₗ[k] M := TensorProduct.lift X.act ∘ₗ (antipode k).lTensor M ∘ₗ X.coact

lemma P_eq {m : M} {S : Finset (M × H)} (hS : X.coact m = ∑ i ∈ S, i.1 ⊗ₜ[k] i.2) :
    X.P m = ∑ i ∈ S, X.act i.1 (antipode k i.2) := by
  simp [P, hS]

/-- `∑ m₀ ⊗ Δ(m₁) = ∑ ρ(m₀) ⊗ m₁`. -/
lemma regroup {V : Type*} [AddCommGroup V] [Module k V] (G : M ⊗[k] (H ⊗[k] H) →ₗ[k] V)
    {m : M} {S : Finset (M × H)} (hS : X.coact m = ∑ i ∈ S, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ S, G (TensorProduct.assoc k M H H (X.coact i.1 ⊗ₜ i.2)) =
      ∑ i ∈ S, G (i.1 ⊗ₜ comul i.2) := by
  have := congrArg G (X.coassoc m)
  rw [hS] at this
  simpa using this

lemma sum_counit {m : M} {S : Finset (M × H)} (hS : X.coact m = ∑ i ∈ S, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ S, Coalgebra.counit (R := k) i.2 • i.1 = m := by
  have := X.counit m
  rw [hS] at this
  simpa using this

/-- `(m ⊗ a) ⊗ (b ⊗ c) ↦ m S(c) ⊗ a S(b)`. -/
def Φ : (M ⊗[k] H) ⊗[k] (H ⊗[k] H) →ₗ[k] M ⊗[k] H :=
  TensorProduct.map (TensorProduct.lift X.act) (LinearMap.mul' k H) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k M H H H).toLinearMap ∘ₗ
    (TensorProduct.map (antipode k) (antipode k) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap).lTensor (M ⊗[k] H)

lemma Φ_tmul (m : M) (a b c : H) :
    X.Φ ((m ⊗ₜ a) ⊗ₜ (b ⊗ₜ c)) = X.act m (antipode k c) ⊗ₜ (a * antipode k b) := by
  simp [Φ]

lemma coact_act_antipode (m : M) (h : H) :
    X.coact (X.act m (antipode k h)) = X.Φ (X.coact m ⊗ₜ comul h) := by
  rw [X.coact_act, Antipode.comul_antipode_rev (ℛ k h)]
  conv_rhs => rw [← (ℛ k h).eq]
  simp [Φ]

/-- The inner part of step 1: `∑ m S(h₃) ⊗ h₁ S(h₂) = m S(h) ⊗ 1`. -/
lemma inner (m : M) (h : H) :
    ∑ i ∈ (ℛ k h).index, X.Φ ((m ⊗ₜ (ℛ k h).left i) ⊗ₜ comul ((ℛ k h).right i)) =
      X.act m (antipode k h) ⊗ₜ 1 := by
  have h1 := HopfModule.regroup (X.Φ ∘ₗ (TensorProduct.mk k M H m).rTensor (H ⊗[k] H)) (ℛ k h)
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.mk_apply] at h1
  rw [h1]
  have key : ∀ (t : H ⊗[k] H) (c : H),
      X.Φ ((TensorProduct.mk k M H m).rTensor (H ⊗[k] H) (TensorProduct.assoc k H H H (t ⊗ₜ c))) =
        X.act m (antipode k c) ⊗ₜ LinearMap.mul' k H ((antipode k).lTensor H t) := by
    intro t c
    induction t with
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy, tmul_add]
    | tmul a b => simp [Φ_tmul]
  simp only [key, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, tmul_smul,
    smul_tmul']
  rw [← TensorProduct.sum_tmul]
  simp only [← map_smul, ← map_sum, sum_counit_smul]

/-- Step 1: `P(m)` is coinvariant. -/
lemma P_mem (m : M) : X.P m ∈ X.coinv := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (X.coact m)
  rw [mem_coinv, X.P_eq hS, map_sum, TensorProduct.sum_tmul]
  simp only [coact_act_antipode]
  let G : M ⊗[k] (H ⊗[k] H) →ₗ[k] M ⊗[k] H :=
    X.Φ ∘ₗ (comul (R := k)).lTensor (M ⊗[k] H) ∘ₗ (TensorProduct.assoc k M H H).symm.toLinearMap
  have h1 := X.regroup G hS
  simp only [G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.lTensor_tmul] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← X.inner i.1 i.2]
  conv_lhs => rw [← (ℛ k i.2).eq]
  simp [tmul_sum]

/-- `P` with values in the coinvariants. -/
def P' : M →ₗ[k] X.coinv := X.P.codRestrict _ X.P_mem

/-- `α(n ⊗ h) = nh`. -/
def α : X.coinv ⊗[k] H →ₗ[k] M := TensorProduct.lift (X.act ∘ₗ X.coinv.subtype)

lemma α_tmul (n : X.coinv) (h : H) : X.α (n ⊗ₜ h) = X.act n h := rfl

/-- `β(m) = ∑ P(m₀) ⊗ m₁`. -/
def β : M →ₗ[k] X.coinv ⊗[k] H := X.P'.rTensor H ∘ₗ X.coact

/-- Step 2: `∑ m₀ S(m₁) m₂ = m`. -/
lemma α_β (m : M) : X.α (X.β m) = m := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (X.coact m)
  let G : M ⊗[k] (H ⊗[k] H) →ₗ[k] M :=
    TensorProduct.lift X.act ∘ₗ (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).lTensor M
  have h0 : ∀ (t : M ⊗[k] H) (b : H), X.act (TensorProduct.lift X.act ((antipode k).lTensor M t)) b
      = G (TensorProduct.assoc k M H H (t ⊗ₜ b)) := by
    intro t b
    induction t with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_tmul, hx, hy]
    | tmul m a => simp [G, X.act_mul]
  calc X.α (X.β m) = ∑ i ∈ S, X.act (X.P i.1) i.2 := by simp [β, hS, α_tmul, P']
    _ = ∑ i ∈ S, G (TensorProduct.assoc k M H H (X.coact i.1 ⊗ₜ i.2)) :=
        Finset.sum_congr rfl fun i _ ↦ h0 _ _
    _ = ∑ i ∈ S, G (i.1 ⊗ₜ comul i.2) := X.regroup G hS
    _ = ∑ i ∈ S, Coalgebra.counit (R := k) i.2 • i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [G, Algebra.algebraMap_eq_smul_one, X.act_one]
    _ = m := X.sum_counit hS

/-- For a coinvariant `n`: `ρ(nh) = ∑ nh₁ ⊗ h₂`. -/
lemma coact_act_coinv (n : X.coinv) (h : H) :
    X.coact (X.act n h) = (X.act n).rTensor H (comul h) := by
  rw [X.coact_act, X.mem_coinv.1 n.2, ← (ℛ k h).eq]
  simp [tmul_sum]

/-- `P(nh) = ∑ nh₁ S(h₂) = ε(h) n`. -/
lemma P_act (n : X.coinv) (h : H) : X.P' (X.act n h) = Coalgebra.counit (R := k) h • n := by
  apply Subtype.ext
  change X.P (X.act n h) = Coalgebra.counit (R := k) h • (n : M)
  have : X.P (X.act n h) = X.act n (LinearMap.mul' k H ((antipode k).lTensor H (comul h))) := by
    rw [P, LinearMap.comp_apply, LinearMap.comp_apply, coact_act_coinv, ← (ℛ k h).eq]
    simp [X.act_mul]
  rw [this, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, X.act_one]

/-- Step 3: `β(nh) = ∑ n ⊗ ε(h₁)h₂ = n ⊗ h`. -/
lemma β_α (x : X.coinv ⊗[k] H) : X.β (X.α x) = x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul n h =>
    rw [α_tmul, β, LinearMap.comp_apply, coact_act_coinv, ← (ℛ k h).eq]
    simp only [map_sum, LinearMap.rTensor_tmul, P_act, smul_tmul]
    rw [← TensorProduct.tmul_sum, sum_counit_smul]

/-- The bijection `M^co ⊗ H ≃ M`. -/
def equiv : X.coinv ⊗[k] H ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap X.α X.β (LinearMap.ext X.α_β) (LinearMap.ext X.β_α)

/-- Step 4: `α` respects the action. -/
lemma α_act (x : X.coinv ⊗[k] H) (a : H) :
    X.α ((LinearMap.mulRight k a).lTensor X.coinv x) = X.act (X.α x) a := by
  induction x with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul n h => simp [α_tmul, X.act_mul]

/-- Step 4: `α` respects the coaction. -/
lemma α_coact (x : X.coinv ⊗[k] H) :
    X.coact (X.α x) = X.α.rTensor H
      ((TensorProduct.assoc k X.coinv H H).symm ((comul (R := k)).lTensor X.coinv x)) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n h =>
    rw [α_tmul, coact_act_coinv, LinearMap.lTensor_tmul, ← (ℛ k h).eq]
    simp [tmul_sum, α_tmul]

end RightHopfModule

/-- `ring.hopf.hopf-modules.proof`. For every right Hopf module `M` over `H` the map `n ⊗ h ↦ nh`
is a bijection `M^co ⊗ H → M` that respects the action and the coaction, `P(m) = ∑ m₀S(m₁)` is
coinvariant, the inverse is `m ↦ ∑ P(m₀) ⊗ m₁`, and a basis of `M^co` is a basis of `M` over `H`. -/
theorem hopf_modules {k H M : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] (X : RightHopfModule k H M) :
    ∃ (α : X.coinv ⊗[k] H ≃ₗ[k] M) (P : M →ₗ[k] X.coinv),
      (∀ (n : X.coinv) (h : H), α (n ⊗ₜ h) = X.act n h) ∧
      (∀ (x : X.coinv ⊗[k] H) (a : H),
        α ((LinearMap.mulRight k a).lTensor X.coinv x) = X.act (α x) a) ∧
      (∀ x : X.coinv ⊗[k] H, X.coact (α x) = α.toLinearMap.rTensor H
        ((TensorProduct.assoc k X.coinv H H).symm ((comul (R := k)).lTensor X.coinv x))) ∧
      (∀ m : M, (P m : M) = TensorProduct.lift X.act ((antipode k).lTensor M (X.coact m))) ∧
      (∀ m : M, α.symm m = P.rTensor H (X.coact m)) ∧
      (∀ {ι : Type*} (b : Module.Basis ι k X.coinv) (m : M),
        ∃! c : ι →₀ H, m = c.sum fun i h ↦ X.act (b i) h) := by
  refine ⟨X.equiv, X.P', X.α_tmul, X.α_act, X.α_coact, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro ι b m
  classical
  have key : ∀ c : ι →₀ H, X.equiv ((TensorProduct.equivFinsuppOfBasisLeft b).symm c) =
      c.sum fun i h ↦ X.act (b i) h := by
    intro c
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ X.α_tmul _ _
  refine ⟨TensorProduct.equivFinsuppOfBasisLeft b (X.equiv.symm m), ?_, fun c hc ↦ ?_⟩
  · simp [← key]
  · simp only [← key] at hc
    rw [hc, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end
end Arche.Lessons.HopfAlgebras.HopfModule
