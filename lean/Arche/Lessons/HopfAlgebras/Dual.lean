import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! The dual of a finite-dimensional Hopf algebra. The space `H →ₗ[k] k` carries the convolution
product through Mathlib's type synonym `WithConv`; the other operations are defined here. -/

namespace Arche.Lessons.HopfAlgebras.Dual

open TensorProduct Coalgebra WithConv HopfAlgebra

universe u v w

/-- The space `H*` of linear maps `H → k`, with the convolution product. -/
abbrev D (k : Type u) (H : Type v) [Field k] [AddCommGroup H] [Module k H] :=
  WithConv (H →ₗ[k] k)

noncomputable section

section Pairing
variable {k : Type u} {H : Type v} [Field k] [AddCommGroup H] [Module k H]
  [FiniteDimensional k H]

/-- `H* ⊗ H* ≃ (H ⊗ H)*`: an element of `H* ⊗ H*` is known by its values. -/
def ev2 : D k H ⊗[k] D k H ≃ₗ[k] (H ⊗[k] H →ₗ[k] k) :=
  TensorProduct.congr (WithConv.linearEquiv k _) (WithConv.linearEquiv k _) ≪≫ₗ
    dualDistribEquiv k H H

lemma ev2_tmul (f g : D k H) (a b : H) : ev2 (f ⊗ₜ[k] g) (a ⊗ₜ b) = f a * g b := by
  simp [ev2, mul_comm]

/-- The same for three factors. -/
def ev3 : D k H ⊗[k] (D k H ⊗[k] D k H) ≃ₗ[k] (H ⊗[k] (H ⊗[k] H) →ₗ[k] k) :=
  TensorProduct.congr (WithConv.linearEquiv k _) ev2 ≪≫ₗ dualDistribEquiv k H (H ⊗[k] H)

lemma ev3_tmul (f : D k H) (t : D k H ⊗[k] D k H) (a : H) (x : H ⊗[k] H) :
    ev3 (f ⊗ₜ[k] t) (a ⊗ₜ x) = f a * ev2 t x := by
  simp [ev3, mul_comm]

lemma ev2_ext {s t : D k H ⊗[k] D k H} (h : ∀ a b, ev2 s (a ⊗ₜ b) = ev2 t (a ⊗ₜ b)) : s = t :=
  ev2.injective (TensorProduct.ext' h)

lemma ev3_ext {s t : D k H ⊗[k] (D k H ⊗[k] D k H)}
    (h : ∀ a b c, ev3 s (a ⊗ₜ (b ⊗ₜ c)) = ev3 t (a ⊗ₜ (b ⊗ₜ c))) : s = t := by
  apply ev3.injective
  apply TensorProduct.ext
  ext a b c
  exact h a b c

end Pairing

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The comultiplication `f ↦ (a ⊗ b ↦ f (ab))` and the counit `f ↦ f 1`. -/
instance dualStruct : CoalgebraStruct k (D k H) where
  comul := ev2.symm.toLinearMap ∘ₗ LinearMap.lcomp k k (LinearMap.mul' k H) ∘ₗ
    (WithConv.linearEquiv k _).toLinearMap
  counit := LinearMap.applyₗ (1 : H) ∘ₗ (WithConv.linearEquiv k _).toLinearMap

lemma ev2_comul (f : D k H) (a b : H) : ev2 (comul (R := k) f) (a ⊗ₜ b) = f (a * b) := by
  simp [comul]

lemma counit_eq (f : D k H) : counit (R := k) f = f 1 := rfl

lemma ev3_assoc_tmul (s : D k H ⊗[k] D k H) (g : D k H) (a b c : H) :
    ev3 (TensorProduct.assoc k _ _ _ (s ⊗ₜ[k] g)) (a ⊗ₜ (b ⊗ₜ c)) = ev2 s (a ⊗ₜ b) * g c := by
  induction s with
  | add x y hx hy => simp [add_tmul, hx, hy, add_mul]
  | tmul f f' => simp [ev3_tmul, ev2_tmul, mul_assoc]

lemma ev3_left (t : D k H ⊗[k] D k H) (a b c : H) :
    ev3 (TensorProduct.assoc k _ _ _ (comul.rTensor _ t)) (a ⊗ₜ (b ⊗ₜ c)) =
      ev2 t ((a * b) ⊗ₜ c) := by
  induction t with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul f g => rw [LinearMap.rTensor_tmul, ev3_assoc_tmul, ev2_comul, ev2_tmul]

lemma ev3_right (t : D k H ⊗[k] D k H) (a b c : H) :
    ev3 (comul.lTensor _ t) (a ⊗ₜ (b ⊗ₜ c)) = ev2 t (a ⊗ₜ (b * c)) := by
  induction t with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul f g => rw [LinearMap.lTensor_tmul, ev3_tmul, ev2_comul, ev2_tmul]

/-- Both sides of coassociativity have the value `f (abc)`; the counit rules insert `1`. -/
instance dualCoalgebra : Coalgebra k (D k H) where
  coassoc := by
    ext1 f
    refine ev3_ext fun a b c ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ev3_left, ev3_right, ev2_comul, ev2_comul, mul_assoc]
  rTensor_counit_comp_comul := by
    ext1 f
    have key : ∀ (t : D k H ⊗[k] D k H) (b : H),
        (TensorProduct.lid k _ (counit.rTensor _ t)) b = ev2 t (1 ⊗ₜ b) := by
      intro t b
      induction t with
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, ← hx, ← hy]; rfl
      | tmul f g => simp [ev2_tmul, counit_eq]
    apply (TensorProduct.lid k _).injective
    apply WithConv.ext
    ext b
    refine (key _ b).trans ?_
    simp [ev2_comul]
  lTensor_counit_comp_comul := by
    ext1 f
    have key : ∀ (t : D k H ⊗[k] D k H) (b : H),
        (TensorProduct.rid k _ (counit.lTensor _ t)) b = ev2 t (b ⊗ₜ 1) := by
      intro t b
      induction t with
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, ← hx, ← hy]; rfl
      | tmul f g => simp [ev2_tmul, counit_eq, mul_comm]
    apply (TensorProduct.rid k _).injective
    apply WithConv.ext
    ext b
    refine (key _ b).trans ?_
    simp [ev2_comul]

omit [FiniteDimensional k H] in
lemma mul_apply {ι : Type*} (f g : D k H) {h : H} (r : Repr k h ι) :
    (f * g) h = ∑ i ∈ r.index, f (r.left i) * g (r.right i) := r.convMul_apply f g

/-- The product of `H* ⊗ H*` by values. -/
lemma ev2_mul {ι κ : Type*} (s t : D k H ⊗[k] D k H) {a b : H} (r : Repr k a ι) (q : Repr k b κ) :
    ev2 (s * t) (a ⊗ₜ b) = ∑ i ∈ r.index, ∑ j ∈ q.index,
      ev2 s (r.left i ⊗ₜ q.left j) * ev2 t (r.right i ⊗ₜ q.right j) := by
  induction s with
  | add x y hx hy =>
    rw [show (x + y) * t = x * t + y * t from map_add (LinearMap.mulRight k t) x y]
    simp only [add_mul, map_add, LinearMap.add_apply, hx, hy, Finset.sum_add_distrib]
  | tmul f g =>
    induction t with
    | add x y hx hy =>
      rw [show f ⊗ₜ[k] g * (x + y) = f ⊗ₜ[k] g * x + f ⊗ₜ[k] g * y from
        map_add (LinearMap.mulLeft k (f ⊗ₜ[k] g)) x y]
      simp only [mul_add, map_add, LinearMap.add_apply, hx, hy, Finset.sum_add_distrib]
    | tmul f' g' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ev2_tmul, mul_apply f f' r, mul_apply g g' q,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ev2_tmul, ev2_tmul]; ring

omit [FiniteDimensional k H] in
/-- `(fg)(ab) = ∑ f(a₁b₁) g(a₂b₂)`. -/
lemma mul_apply_mul {ι κ : Type*} (f g : D k H) {a b : H} (r : Repr k a ι) (q : Repr k b κ) :
    (f * g) (a * b) = ∑ i ∈ r.index, ∑ j ∈ q.index,
      f (r.left i * q.left j) * g (r.right i * q.right j) := by
  rw [LinearMap.convMul_apply, Bialgebra.comul_mul, ← r.eq, ← q.eq, Finset.sum_mul_sum]
  simp

instance dualBialgebra : Bialgebra k (D k H) :=
  Bialgebra.mk' k (D k H)
    (by simp [counit_eq])
    (by
      intro f g
      simp only [counit_eq, LinearMap.convMul_apply, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def]
      simp)
    (by
      refine ev2_ext fun a b ↦ ?_
      rw [ev2_comul, Algebra.TensorProduct.one_def, ev2_tmul]
      simp)
    (by
      intro f g
      refine ev2_ext fun a b ↦ ?_
      rw [ev2_comul, mul_apply_mul f g (ℛ k a) (ℛ k b), ev2_mul _ _ (ℛ k a) (ℛ k b)]
      simp only [ev2_comul])

/-- The antipode `f ↦ f ∘ S`. -/
instance dualHopfStruct : HopfAlgebraStruct k (D k H) where
  antipode := (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ
    LinearMap.lcomp k k (antipode k) ∘ₗ (WithConv.linearEquiv k _).toLinearMap

lemma antipode_apply (f : D k H) (h : H) : antipode k f h = f (antipode k h) := rfl

instance dualHopf : HopfAlgebra k (D k H) where
  mul_antipode_rTensor_comul := by
    ext1 f
    have key : ∀ (t : D k H ⊗[k] D k H) (h : H),
        (LinearMap.mul' k _ ((antipode k).rTensor _ t)) h =
          ∑ i ∈ (ℛ k h).index, ev2 t (antipode k ((ℛ k h).left i) ⊗ₜ (ℛ k h).right i) := by
      intro t h
      induction t with
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, ← hx, ← hy]; rfl
      | tmul f g =>
        rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_apply _ _ (ℛ k h)]
        simp only [ev2_tmul, antipode_apply]
    apply WithConv.ext
    ext h
    refine (key _ h).trans ?_
    simp only [ev2_comul]
    rw [← map_sum, sum_antipode_mul_eq_smul]
    simp [counit_eq, mul_comm]
  mul_antipode_lTensor_comul := by
    ext1 f
    have key : ∀ (t : D k H ⊗[k] D k H) (h : H),
        (LinearMap.mul' k _ ((antipode k).lTensor _ t)) h =
          ∑ i ∈ (ℛ k h).index, ev2 t ((ℛ k h).left i ⊗ₜ antipode k ((ℛ k h).right i)) := by
      intro t h
      induction t with
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, ← hx, ← hy]; rfl
      | tmul f g =>
        rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_apply _ _ (ℛ k h)]
        simp only [ev2_tmul, antipode_apply]
    apply WithConv.ext
    ext h
    refine (key _ h).trans ?_
    simp only [ev2_comul]
    rw [← map_sum, sum_mul_antipode_eq_smul]
    simp [counit_eq, mul_comm]

/-! ### The double dual -/

instance dualFinite : FiniteDimensional k (D k H) :=
  Module.Finite.equiv (WithConv.linearEquiv k (H →ₗ[k] k)).symm

/-- The map `h ↦ (f ↦ f h)`, as a linear isomorphism `H ≃ H**`. -/
def hat : H ≃ₗ[k] D k (D k H) :=
  Module.evalEquiv k H ≪≫ₗ (WithConv.linearEquiv k (H →ₗ[k] k)).dualMap ≪≫ₗ
    (WithConv.linearEquiv k _).symm

lemma hat_apply (h : H) (f : D k H) : hat h f = f h := rfl

/-- `f ⊗ g` evaluated at `Δ h` is `(fg) h`. -/
lemma ev2_hat_comul (h : H) (f g : D k H) :
    ev2 (TensorProduct.map (hat (k := k)).toLinearMap (hat (k := k)).toLinearMap (comul h))
      (f ⊗ₜ g) = (f * g) h := by
  rw [mul_apply f g (ℛ k h), ← (ℛ k h).eq]
  simp [ev2_tmul, hat_apply]

/-- Step 2: `H → H**` respects unit and products. -/
def hatAlg : H →ₐ[k] D k (D k H) :=
  AlgHom.ofLinearMap (hat (k := k) (H := H)).toLinearMap
    (by
      apply WithConv.ext
      refine LinearMap.ext fun f ↦ ?_
      rfl)
    (by
      intro a b
      apply WithConv.ext
      refine LinearMap.ext fun f ↦ ?_
      change f (a * b) = (hat (k := k) a * hat (k := k) b) f
      rw [mul_apply _ _ (ℛ k f), ← ev2_comul, ← (ℛ k f).eq]
      simp [ev2_tmul, hat_apply])

/-- It also respects comultiplication and counit. -/
def hatHom : H →ₐc[k] D k (D k H) :=
  BialgHom.ofAlgHom (R := k) (A := H) (B := D k (D k H)) hatAlg
    (by
      refine AlgHom.ext fun h ↦ ?_
      change (1 : D k H) h = _
      simp)
    (by
      refine AlgHom.ext fun h ↦ ?_
      refine ev2_ext fun f g ↦ ?_
      change ev2 (TensorProduct.map (hat (k := k)).toLinearMap (hat (k := k)).toLinearMap
        (comul h)) (f ⊗ₜ g) = ev2 (comul (hat h)) (f ⊗ₜ g)
      rw [ev2_hat_comul, ev2_comul, hat_apply])

/-- The isomorphism `H ≃ H**` of bialgebras. -/
def hatBialg : H ≃ₐc[k] D k (D k H) :=
  BialgEquiv.ofBijective (R := k) (A := H) (B := D k (D k H)) hatHom (hat (k := k) (H := H)).bijective

lemma hatBialg_apply (h : H) (f : D k H) : (hatBialg (k := k) h) f = f h := rfl

/-! ### Functions on a finite group -/

section Group
variable {G : Type w} [Group G] [Finite G]

instance groupFinite : FiniteDimensional k (MonoidAlgebra k G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)

omit [Group G] [Finite G] in
lemma fun_ext {f g : D k (MonoidAlgebra k G)}
    (h : ∀ u : G, f (MonoidAlgebra.single u 1) = g (MonoidAlgebra.single u 1)) : f = g := by
  apply WithConv.ext
  apply (MonoidAlgebra.basis G k).ext
  intro u
  simpa using h u

/-- A linear map `k[G] → k` is given by its values on `G`. -/
def values : D k (MonoidAlgebra k G) ≃ₗ[k] (G → k) :=
  WithConv.linearEquiv k (MonoidAlgebra k G →ₗ[k] k) ≪≫ₗ
    ((MonoidAlgebra.basis G k).constr k).symm

omit [Group G] [Finite G] in
lemma values_apply (f : D k (MonoidAlgebra k G)) (g : G) :
    values f g = f (MonoidAlgebra.single g 1) := by
  simp [values, Module.Basis.constr]

/-- Step 3: `k[G]*` is the algebra of the functions `G → k`. -/
def functions : D k (MonoidAlgebra k G) ≃ₐ[k] (G → k) :=
  AlgEquiv.ofLinearEquiv (R := k) (A₁ := D k (MonoidAlgebra k G)) (A₂ := G → k) values
    (by
      intro f g
      ext u
      simp [values_apply, LinearMap.convMul_apply])

omit [Group G] [Finite G] in
lemma functions_apply (f : D k (MonoidAlgebra k G)) (g : G) :
    functions f g = f (MonoidAlgebra.single g 1) := by
  exact values_apply f g

/-- The function that is `1` at `g` and `0` elsewhere. -/
def e [DecidableEq G] (g : G) : D k (MonoidAlgebra k G) := functions.symm (Pi.single g 1)

omit [Group G] [Finite G] in
lemma e_apply [DecidableEq G] (g u : G) :
    (e g : D k (MonoidAlgebra k G)) (MonoidAlgebra.single u 1) = if u = g then 1 else 0 := by
  rw [← functions_apply, e, AlgEquiv.apply_symm_apply, Pi.single_apply]

lemma comul_e [DecidableEq G] [Fintype G] (g : G) :
    comul (R := k) (e g : D k (MonoidAlgebra k G)) =
      ∑ p : G × G with p.1 * p.2 = g, e p.1 ⊗ₜ[k] e p.2 := by
  apply ev2.injective
  apply ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).ext
  rintro ⟨u, v⟩
  simp only [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply]
  rw [ev2_comul, MonoidAlgebra.single_mul_single, mul_one, e_apply]
  simp only [map_sum, LinearMap.sum_apply, ev2_tmul, e_apply]
  rw [Finset.sum_filter, Finset.sum_eq_single (u, v)]
  · simp
  · rintro ⟨a, b⟩ - hab
    have : ¬ (u = a ∧ v = b) := fun h ↦ hab (by rw [h.1, h.2])
    by_cases h1 : u = a <;> by_cases h2 : v = b <;> simp_all
  · simp

end Group

/-- In infinite dimension the map `H* ⊗ H* → (H ⊗ H)*` is not surjective: a value at `t` gives
a bilinear form of finite rank, and the form with `(bᵢ, bⱼ) ↦ δᵢⱼ` has infinite rank. -/
lemma not_surjective {V : Type v} [AddCommGroup V] [Module k V] (hV : ¬ FiniteDimensional k V) :
    ¬ Function.Surjective (dualDistrib k V V) := by
  classical
  intro hs
  let b := Module.Free.chooseBasis k V
  obtain ⟨t, ht⟩ := hs (TensorProduct.lift b.toDual)
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  have hle : LinearMap.range b.toDual ≤ Submodule.span k (Prod.snd '' (S : Set (Module.Dual k V × Module.Dual k V))) := by
    rintro _ ⟨a, rfl⟩
    have : b.toDual a = ∑ i ∈ S, i.1 a • i.2 := by
      ext c
      have := congrArg (fun F ↦ F (a ⊗ₜ[k] c)) ht
      simp only [TensorProduct.lift.tmul] at this
      rw [← this, hS]
      simp
    rw [this]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)
  have : FiniteDimensional k (Submodule.span k (Prod.snd '' (S : Set (Module.Dual k V × Module.Dual k V)))) :=
    FiniteDimensional.span_of_finite k (S.finite_toSet.image _)
  have := Submodule.finiteDimensional_of_le hle
  exact hV (Module.Finite.equiv (LinearEquiv.ofInjective _ b.toDual_injective).symm)

/-- `ring.hopf.function-algebras.proof`. The operations on `H*` by their values, the double dual,
and the functions on a finite group. -/
theorem function_algebras (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    -- the canonical map `H* ⊗ H* → (H ⊗ H)*`
    Function.Bijective (dualDistrib k H H) ∧
    -- (a) the Hopf algebra `D k H`: product, unit, comultiplication, counit, antipode
    ((∀ (f g : D k H) (h : H) (r : Repr k h (H × H)),
        (f * g) h = ∑ i ∈ r.index, f (r.left i) * g (r.right i)) ∧
      (∀ h : H, (1 : D k H) h = counit (R := k) h) ∧
      (∀ (f : D k H) (r : Repr k f (D k H × D k H)) (a b : H),
        ∑ i ∈ r.index, r.left i a * r.right i b = f (a * b)) ∧
      (∀ (f : D k H) (S : Finset (D k H × D k H)),
        (∀ a b : H, ∑ i ∈ S, i.1 a * i.2 b = f (a * b)) →
          ∑ i ∈ S, i.1 ⊗ₜ[k] i.2 = comul (R := k) f) ∧
      (∀ f : D k H, counit (R := k) f = f 1) ∧
      (∀ (f : D k H) (h : H), antipode k f h = f (antipode k h))) ∧
    -- (b) the double dual
    (∃ E : H ≃ₐc[k] D k (D k H), (∀ (h : H) (f : D k H), E h f = f h) ∧
      ∀ h : H, E (antipode k h) = antipode k (E h)) ∧
    -- (c) functions on a finite group
    (∀ (G : Type w) [Group G] [Fintype G] [DecidableEq G],
      ∃ F : D k (MonoidAlgebra k G) ≃ₐ[k] (G → k),
        (∀ f g, F f g = f (MonoidAlgebra.single g 1)) ∧
        ∀ g : G,
          comul (R := k) (F.symm (Pi.single g 1)) = ∑ p : G × G with p.1 * p.2 = g,
            F.symm (Pi.single p.1 1) ⊗ₜ[k] F.symm (Pi.single p.2 1) ∧
          counit (R := k) (F.symm (Pi.single g 1)) = (if g = 1 then 1 else 0) ∧
          antipode k (F.symm (Pi.single g 1)) = F.symm (Pi.single g⁻¹ 1)) ∧
    -- infinite dimension
    (∀ (V : Type v) [AddCommGroup V] [Module k V], ¬ FiniteDimensional k V →
      ¬ Function.Surjective (dualDistrib k V V)) := by
  refine ⟨?_, ⟨fun f g h r ↦ mul_apply f g r, fun h ↦ by simp, ?_, ?_, fun f ↦ rfl,
    fun f h ↦ rfl⟩, ⟨hatBialg, hatBialg_apply, ?_⟩, ?_, fun V _ _ ↦ not_surjective⟩
  · rw [← toLinearMap_dualDistribEquiv]
    exact (dualDistribEquiv k H H).bijective
  · intro f r a b
    rw [← ev2_comul, ← r.eq]
    simp [ev2_tmul]
  · intro f S hS
    refine ev2_ext fun a b ↦ ?_
    rw [ev2_comul, ← hS a b]
    simp [ev2_tmul]
  · intro h
    apply WithConv.ext
    ext f
    rfl
  · intro G _ _ _
    refine ⟨functions, functions_apply, fun g ↦ ⟨comul_e g, ?_, ?_⟩⟩
    · change (e g : D k (MonoidAlgebra k G)) (MonoidAlgebra.single 1 1) = _
      rw [e_apply]
      simp [eq_comm]
    · refine fun_ext fun u ↦ ?_
      change (e g : D k (MonoidAlgebra k G)) (antipode k (MonoidAlgebra.single u 1)) =
        (e g⁻¹ : D k (MonoidAlgebra k G)) (MonoidAlgebra.single u 1)
      rw [MonoidAlgebra.antipode_single]
      simp [e_apply, inv_eq_iff_eq_inv]

end
end Arche.Lessons.HopfAlgebras.Dual
