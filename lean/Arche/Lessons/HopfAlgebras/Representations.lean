import Arche.Lessons.HopfAlgebras.Antipode
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # Tensor products and dual spaces of representations

A left module over the algebra `H` is a vector space `V` with a homomorphism of algebras
`H →ₐ[k] Module.End k V`. A linear map respects the action if it commutes with every `h`. -/

namespace Arche.Lessons.HopfAlgebras.Representations

open TensorProduct Coalgebra HopfAlgebra Shared

variable {k H U V W : Type*} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- `f` respects the actions `ρ` and `σ` of `H`. -/
def Respects (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (f : V →ₗ[k] W) : Prop :=
  ∀ h v, f (ρ h v) = σ h (f v)

/-- The action of `H ⊗ H` on `V ⊗ W`, pulled back along `Δ`. -/
noncomputable def tens (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) :
    H →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ σ)).comp (Bialgebra.comulAlgHom k H)

/-- The action of `H` on `k` by the counit. -/
noncomputable def triv (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    H →ₐ[k] Module.End k k :=
  (Algebra.lmul k k).comp (Bialgebra.counitAlgHom k H)

@[simp] lemma triv_apply (h : H) (r : k) : triv k H h r = counit (R := k) h * r := by
  simp [triv]

/-- `h(v ⊗ w) = ∑ h₁v ⊗ h₂w`, for every way to write `Δ(h)`. -/
lemma tens_repr {ι : Type*} (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) {h : H}
    (r : Coalgebra.Repr k h ι) (v : V) (w : W) :
    tens ρ σ h (v ⊗ₜ w) = ∑ i ∈ r.index, ρ (r.left i) v ⊗ₜ[k] σ (r.right i) w := by
  change Module.endTensorEndAlgHom (Algebra.TensorProduct.map ρ σ (comul h)) (v ⊗ₜ w) = _
  rw [← r.eq]
  simp [Module.endTensorEndAlgHom_apply]

/-- `a ⊗ (b ⊗ c) ↦ au ⊗ (bv ⊗ cw)`. -/
noncomputable def orbit3 (ρ : H →ₐ[k] Module.End k U) (σ : H →ₐ[k] Module.End k V)
    (τ : H →ₐ[k] Module.End k W) (u : U) (v : V) (w : W) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] U ⊗[k] (V ⊗[k] W) :=
  TensorProduct.map (LinearMap.flip ρ.toLinearMap u)
    (TensorProduct.map (LinearMap.flip σ.toLinearMap v) (LinearMap.flip τ.toLinearMap w))

lemma tens_tmul (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (h : H) (v : V) (w : W) :
    tens ρ σ h (v ⊗ₜ w) = TensorProduct.map (LinearMap.flip ρ.toLinearMap v)
      (LinearMap.flip σ.toLinearMap w) (comul h) := by
  rw [tens_repr _ _ (ℛ k h)]
  conv_rhs => rw [← (ℛ k h).eq]
  simp

/-- On both triple products `h` acts by `∑ h₁u ⊗ h₂v ⊗ h₃w`. -/
lemma assoc_respects (ρ : H →ₐ[k] Module.End k U) (σ : H →ₐ[k] Module.End k V)
    (τ : H →ₐ[k] Module.End k W) :
    Respects (tens (tens ρ σ) τ) (tens ρ (tens σ τ))
      (TensorProduct.assoc k U V W).toLinearMap := by
  intro h x
  suffices e : (TensorProduct.assoc k U V W).toLinearMap ∘ₗ tens (tens ρ σ) τ h
      = tens ρ (tens σ τ) h ∘ₗ (TensorProduct.assoc k U V W).toLinearMap from
    LinearMap.congr_fun e x
  refine TensorProduct.ext_threefold fun u v w => ?_
  have left : TensorProduct.assoc k U V W (tens (tens ρ σ) τ h ((u ⊗ₜ v) ⊗ₜ w))
      = orbit3 ρ σ τ u v w (TensorProduct.assoc k H H H (comul.rTensor H (comul h))) := by
    rw [tens_tmul]
    generalize (comul h : H ⊗[k] H) = t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply, tens_tmul]
      generalize (comul a : H ⊗[k] H) = s
      induction s with
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
      | tmul x y => simp [orbit3]
  have right : tens ρ (tens σ τ) h (u ⊗ₜ (v ⊗ₜ w))
      = orbit3 ρ σ τ u v w (comul.lTensor H (comul h)) := by
    rw [tens_tmul]
    generalize (comul h : H ⊗[k] H) = t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [orbit3, tens_tmul]
  have mid := congrArg (orbit3 ρ σ τ u v w) (coassoc_apply (R := k) h)
  exact left.trans (mid.trans right.symm)

/-- `∑ ε(h₁)λ ⊗ h₂v` corresponds to `λhv`. -/
lemma lid_respects (ρ : H →ₐ[k] Module.End k V) :
    Respects (tens (triv k H) ρ) ρ (TensorProduct.lid k V).toLinearMap := by
  intro h x
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    have e := congrArg (fun a => ρ a v) (sum_counit_smul (ℛ k h))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at e
    simp only [tens_repr _ _ (ℛ k h), triv_apply, LinearEquiv.coe_toLinearMap, map_sum,
      TensorProduct.lid_tmul, map_smul]
    rw [← e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]

/-- For `V ⊗ k` use `∑ h₁ε(h₂) = h`. -/
lemma rid_respects (ρ : H →ₐ[k] Module.End k V) :
    Respects (tens ρ (triv k H)) ρ (TensorProduct.rid k V).toLinearMap := by
  intro h x
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v r =>
    have e := congrArg (fun a => ρ a v) (sum_smul_counit (ℛ k h))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at e
    simp only [tens_repr _ _ (ℛ k h), triv_apply, LinearEquiv.coe_toLinearMap, map_sum,
      TensorProduct.rid_tmul, map_smul]
    rw [← e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]

/-- The space `V*` with the action `(hf)(v) = f(T(h)v)`, for a linear `T` that reverses products. -/
noncomputable def dualBy (T : H →ₗ[k] H) (hT : ∀ a b, T (a * b) = T b * T a) (h1 : T 1 = 1)
    (ρ : H →ₐ[k] Module.End k V) : H →ₐ[k] Module.End k (Module.Dual k V) :=
  AlgHom.ofLinearMap (Module.Dual.transpose (R := k) (M := V) (M' := V) ∘ₗ ρ.toLinearMap ∘ₗ T)
    (by ext f v; simp [h1, Module.Dual.transpose_apply])
    (fun a b => by ext f v; simp [hT, Module.Dual.transpose_apply])

@[simp] lemma dualBy_apply (T : H →ₗ[k] H) (hT : ∀ a b, T (a * b) = T b * T a) (h1 : T 1 = 1)
    (ρ : H →ₐ[k] Module.End k V) (h : H) (f : Module.Dual k V) (v : V) :
    dualBy T hT h1 ρ h f v = f (ρ (T h) v) := rfl

/-- The dual module `V*`. -/
noncomputable abbrev dual (ρ : H →ₐ[k] Module.End k V) : H →ₐ[k] Module.End k (Module.Dual k V) :=
  dualBy (antipode k) Antipode.antipode_mul_rev Antipode.antipode_unit ρ

/-- `∑ (h₁f)(h₂v) = ∑ f(S(h₁)h₂v) = ε(h)f(v)`. -/
lemma eval_respects (ρ : H →ₐ[k] Module.End k V) :
    Respects (tens (dual ρ) ρ) (triv k H) (contractLeft k V) := by
  intro h x
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v =>
    have e := congrArg (fun a => f (ρ a v)) (LinearMap.congr_fun (antipode_conv_id (k := k)) h)
    simp only [conv_repr _ _ (ℛ k h), map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp,
      LinearMap.id_apply, unit_apply, AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
      smul_eq_mul] at e
    simpa [tens_repr _ _ (ℛ k h)] using e

/-- The element `v ⊗ f` as the linear map `w ↦ f(w)v`. -/
noncomputable def asMap (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] Module.Dual k V →ₗ[k] Module.End k V :=
  dualTensorHom k V V ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap

@[simp] lemma asMap_tmul (v : V) (f : Module.Dual k V) (w : V) :
    asMap k V (v ⊗ₜ f) w = f w • v := by simp [asMap]

lemma asMap_injective [FiniteDimensional k V] : Function.Injective (asMap k V) := by
  have h := (dualTensorHomEquiv k V V).injective
  rw [show ⇑(dualTensorHomEquiv k V V) = dualTensorHom k V V from rfl] at h
  exact h.comp (TensorProduct.comm k V (Module.Dual k V)).injective

/-- `h` takes a linear map `A` to `w ↦ ∑ h₁A(S(h₂)w)`. -/
lemma asMap_act (ρ : H →ₐ[k] Module.End k V) (h : H) (x : V ⊗[k] Module.Dual k V) (w : V) :
    asMap k V (tens ρ (dual ρ) h x) w = ∑ i ∈ (ℛ k h).index,
      ρ ((ℛ k h).left i) (asMap k V x (ρ (antipode k ((ℛ k h).right i)) w)) := by
  induction x with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Finset.sum_add_distrib]
  | tmul v f => simp [tens_repr _ _ (ℛ k h)]

/-- The second map of part (b). -/
lemma coeval_respects {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : H →ₐ[k] Module.End k V)
    (b : Module.Basis ι k V) :
    Respects (triv k H) (tens ρ (dual ρ))
      (LinearMap.toSpanSingleton k _ (∑ i, b i ⊗ₜ[k] b.coord i)) := by
  have : FiniteDimensional k V := b.finiteDimensional_of_finite
  -- the element goes to the identity
  have hid : asMap k V (∑ i, b i ⊗ₜ[k] b.coord i) = LinearMap.id := by
    ext w
    simp [LinearMap.sum_apply]
  intro h r
  apply asMap_injective
  ext w
  have e := congrArg (fun a => ρ a w) (LinearMap.congr_fun (id_conv_antipode (k := k)) h)
  simp only [conv_repr _ _ (ℛ k h), map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp,
    LinearMap.id_apply, unit_apply, AlgHom.commutes, Module.algebraMap_end_apply] at e
  simp only [LinearMap.toSpanSingleton_apply, map_smul, LinearMap.smul_apply, asMap_act, hid,
    LinearMap.id_apply, e, triv_apply, mul_smul]
  exact smul_comm _ _ _

section Inverse
variable (hS : Function.Bijective (antipode k : H →ₗ[k] H))

/-- The inverse of the antipode. -/
noncomputable def inv : H →ₗ[k] H := (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap

lemma inv_antipode (h : H) : inv hS (antipode k h) = h :=
  (LinearEquiv.ofBijective (antipode k) hS).symm_apply_apply h

lemma antipode_inv (h : H) : antipode k (inv hS h) = h :=
  (LinearEquiv.ofBijective (antipode k) hS).apply_symm_apply h

/-- The inverse also reverses products. -/
lemma inv_mul_rev (a b : H) : inv hS (a * b) = inv hS b * inv hS a := by
  apply hS.1
  rw [Antipode.antipode_mul_rev, antipode_inv, antipode_inv, antipode_inv]

lemma inv_one' : inv hS (1 : H) = 1 := by
  conv_lhs => rw [← Antipode.antipode_unit (k := k) (H := H)]
  exact inv_antipode hS 1

/-- `∑ S⁻¹(h₂) h₁ = ε(h) 1`. -/
lemma sum_inv (h : H) : ∑ i ∈ (ℛ k h).index, inv hS ((ℛ k h).right i) * (ℛ k h).left i
    = algebraMap k H (counit h) := by
  have e := congrArg (inv hS) (LinearMap.congr_fun (antipode_conv_id (k := k)) h)
  simpa [conv_repr _ _ (ℛ k h), inv_mul_rev, inv_antipode, Algebra.algebraMap_eq_smul_one,
    inv_one'] using e

/-- The left dual `*V`. -/
noncomputable abbrev dual' (ρ : H →ₐ[k] Module.End k V) :
    H →ₐ[k] Module.End k (Module.Dual k V) :=
  dualBy (inv hS) (inv_mul_rev hS) (inv_one' hS) ρ

/-- `∑ (h₂f)(h₁v) = ∑ f(S⁻¹(h₂)h₁v) = ε(h)f(v)`. -/
lemma eval'_respects (ρ : H →ₐ[k] Module.End k V) :
    Respects (tens ρ (dual' hS ρ)) (triv k H) (contractRight k V) := by
  intro h x
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v f =>
    have e := congrArg (fun a => f (ρ a v)) (sum_inv hS h)
    simp only [map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp,
      AlgHom.commutes, Module.algebraMap_end_apply, map_smul, smul_eq_mul] at e
    simpa [tens_repr _ _ (ℛ k h)] using e
end Inverse

/-- Step 4: `(h v̂)(f) = f(S²(h)v)`. -/
lemma bidual_act (ρ : H →ₐ[k] Module.End k V) (h : H) (v : V) :
    dual (dual ρ) h (Module.Dual.eval k V v)
      = Module.Dual.eval k V (ρ (antipode k (antipode k h)) v) := by
  ext f; rfl

/-- Part (d). -/
lemma bidual_iff (ρ : H →ₐ[k] Module.End k V) :
    Respects ρ (dual (dual ρ)) (Module.Dual.eval k V)
      ↔ ∀ h v, ρ (antipode k (antipode k h)) v = ρ h v := by
  refine forall₂_congr fun h v => ?_
  rw [bidual_act, (Module.eval_apply_injective k (V := V)).eq_iff]
  exact eq_comm

/-- **ring.hopf.representations.proof.** For modules `ρ, σ, τ` over a Hopf algebra `H`:
(a) the tensor product and `k` are modules with the given actions, and the usual isomorphisms
respect the action; (b) so do the dual space, the evaluation and `1 ↦ ∑ vᵢ ⊗ vᵢ*`; (c) the other
dual, if `S` is bijective; (d) `V → V**` respects the action if and only if `S²` acts as the
identity. -/
theorem representations (ρ : H →ₐ[k] Module.End k U) (σ : H →ₐ[k] Module.End k V)
    (τ : H →ₐ[k] Module.End k W) :
    -- (a)
    (∃ (tVW : H →ₐ[k] Module.End k (V ⊗[k] W)) (tUV : H →ₐ[k] Module.End k (U ⊗[k] V))
        (tUV_W : H →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W))
        (tU_VW : H →ₐ[k] Module.End k (U ⊗[k] (V ⊗[k] W)))
        (e : H →ₐ[k] Module.End k k)
        (ekV : H →ₐ[k] Module.End k (k ⊗[k] V)) (eVk : H →ₐ[k] Module.End k (V ⊗[k] k)),
      (∀ h v w, tVW h (v ⊗ₜ w)
        = ∑ i ∈ (ℛ k h).index, σ ((ℛ k h).left i) v ⊗ₜ[k] τ ((ℛ k h).right i) w) ∧
      (∀ h u v, tUV h (u ⊗ₜ v)
        = ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) u ⊗ₜ[k] σ ((ℛ k h).right i) v) ∧
      (∀ h x w, tUV_W h (x ⊗ₜ w)
        = ∑ i ∈ (ℛ k h).index, tUV ((ℛ k h).left i) x ⊗ₜ[k] τ ((ℛ k h).right i) w) ∧
      (∀ h u y, tU_VW h (u ⊗ₜ y)
        = ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) u ⊗ₜ[k] tVW ((ℛ k h).right i) y) ∧
      (∀ h r, e h r = counit (R := k) h * r) ∧
      (∀ h r v, ekV h (r ⊗ₜ v)
        = ∑ i ∈ (ℛ k h).index, e ((ℛ k h).left i) r ⊗ₜ[k] σ ((ℛ k h).right i) v) ∧
      (∀ h v r, eVk h (v ⊗ₜ r)
        = ∑ i ∈ (ℛ k h).index, σ ((ℛ k h).left i) v ⊗ₜ[k] e ((ℛ k h).right i) r) ∧
      Respects tUV_W tU_VW (TensorProduct.assoc k U V W).toLinearMap ∧
      Respects ekV σ (TensorProduct.lid k V).toLinearMap ∧
      Respects eVk σ (TensorProduct.rid k V).toLinearMap) ∧
    -- (b)
    (∃ σd : H →ₐ[k] Module.End k (Module.Dual k V),
      (∀ h f v, σd h f v = f (σ (antipode k h) v)) ∧
      Respects (tens σd σ) (triv k H) (contractLeft k V) ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V),
        Respects (triv k H) (tens σ σd)
          (LinearMap.toSpanSingleton k _ (∑ i, b i ⊗ₜ[k] b.coord i))) ∧
      -- (d)
      (FiniteDimensional k V → ∃ σdd : H →ₐ[k] Module.End k (Module.Dual k (Module.Dual k V)),
        (∀ h F f, σdd h F f = F (σd (antipode k h) f)) ∧
        Function.Bijective (Module.Dual.eval k V) ∧
        (Respects σ σdd (Module.Dual.eval k V)
          ↔ ∀ h v, σ (antipode k (antipode k h)) v = σ h v))) ∧
    -- (c)
    (Function.Bijective (antipode k : H →ₗ[k] H) →
      ∃ (T : H → H) (σ' : H →ₐ[k] Module.End k (Module.Dual k V)),
        (∀ h, T (antipode k h) = h ∧ antipode k (T h) = h) ∧
        (∀ h f v, σ' h f v = f (σ (T h) v)) ∧
        Respects (tens σ σ') (triv k H) (contractRight k V)) := by
  refine ⟨⟨tens σ τ, tens ρ σ, tens (tens ρ σ) τ, tens ρ (tens σ τ), triv k H, tens (triv k H) σ,
      tens σ (triv k H), fun h v w => tens_repr _ _ _ v w, fun h u v => tens_repr _ _ _ u v,
      fun h x w => tens_repr _ _ _ x w, fun h u y => tens_repr _ _ _ u y, triv_apply,
      fun h r v => tens_repr _ _ _ r v, fun h v r => tens_repr _ _ _ v r,
      assoc_respects ρ σ τ, lid_respects σ, rid_respects σ⟩,
    ⟨dual σ, fun _ _ _ => rfl, eval_respects σ, fun ι _ _ b => coeval_respects σ b, fun _ =>
      ⟨dual (dual σ), fun _ _ _ => rfl, Module.bijective_dual_eval k V, bidual_iff σ⟩⟩,
    fun hS => ⟨inv hS, dual' hS σ, fun h => ⟨inv_antipode hS h, antipode_inv hS h⟩,
      fun _ _ _ => rfl, eval'_respects hS σ⟩⟩

/-- The remark on the group algebra: `g(v ⊗ w) = gv ⊗ gw`, `(gf)(v) = f(g⁻¹v)`, and `S² = id`. -/
theorem group_algebra {G : Type*} [Group G]
    (ρ : MonoidAlgebra k G →ₐ[k] Module.End k V) (σ : MonoidAlgebra k G →ₐ[k] Module.End k W) :
    (∀ (g : G) v w, tens ρ σ (MonoidAlgebra.single g 1) (v ⊗ₜ w)
      = ρ (MonoidAlgebra.single g 1) v ⊗ₜ σ (MonoidAlgebra.single g 1) w) ∧
    (∀ (g : G) f v, dual ρ (MonoidAlgebra.single g 1) f v
      = f (ρ (MonoidAlgebra.single g⁻¹ 1) v)) ∧
    ∀ h : MonoidAlgebra k G, antipode k (antipode k h) = h := by
  refine ⟨fun g v w => by simp [tens_tmul], fun g f v => by simp, fun h => ?_⟩
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp

end Arche.Lessons.HopfAlgebras.Representations
