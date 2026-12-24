import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-! Galois descent for vector spaces. The action is a homomorphism `ρ` from the group to the additive
maps of `V`; it is semilinear if `ρ σ (a • v) = σ a • ρ σ v`. -/

open scoped TensorProduct

namespace Arche.Lessons.MissingAlgebra.Descent.VectorSpaces

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V V' : Type*} [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]
  [AddCommGroup V'] [Module L V'] [Module K V'] [IsScalarTower K L V']

/-- A semilinear action of the group of `L/K`. -/
def Semi (ρ : (L ≃ₐ[K] L) →* AddMonoid.End V) : Prop :=
  ∀ σ (a : L) (v : V), ρ σ (a • v) = σ a • ρ σ v

theorem Semi.base {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) (σ : L ≃ₐ[K] L) (a : K) (v : V) :
    ρ σ (a • v) = a • ρ σ v := by
  rw [← algebraMap_smul L a v, h, σ.commutes, algebraMap_smul]

/-- The space `V^G` of the fixed vectors, over the small field. -/
def fixed {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) : Submodule K V where
  carrier := {v | ∀ σ, ρ σ v = v}
  add_mem' := fun ha hb σ => by rw [map_add, ha σ, hb σ]
  zero_mem' := fun σ => map_zero _
  smul_mem' := fun c v hv σ => by rw [h.base, hv σ]

theorem mem_fixed {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) {v : V} :
    v ∈ fixed h ↔ ∀ σ, ρ σ v = v := Iff.rfl

/-- The action of the group on `L ⊗ W` through the left factor. -/
noncomputable def natural (W : Type*) [AddCommGroup W] [Module K W] :
    (L ≃ₐ[K] L) →* AddMonoid.End (L ⊗[K] W) where
  toFun σ := (σ.toLinearMap.rTensor W).toAddMonoidHom
  map_one' := by
    ext x
    exact LinearMap.congr_fun (LinearMap.rTensor_id W L) x
  map_mul' σ τ := by
    ext x
    exact LinearMap.congr_fun (LinearMap.rTensor_comp W σ.toLinearMap τ.toLinearMap) x

@[simp] theorem natural_tmul {W : Type*} [AddCommGroup W] [Module K W] (σ : L ≃ₐ[K] L) (a : L) (w : W) :
    natural W σ (a ⊗ₜ[K] w) = σ a ⊗ₜ[K] w := rfl

theorem semi_natural (W : Type*) [AddCommGroup W] [Module K W] :
    Semi (natural (K := K) (L := L) W) := by
  intro σ a x
  induction x with
  | tmul b w => simp [TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable [FiniteDimensional K L] [IsGalois K L]

/-- Step 1: fixed vectors that are independent over `K` are independent over `L`. -/
theorem independent {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) {ι : Type*} (v : ι → V)
    (hf : ∀ i σ, ρ σ (v i) = v i) (hv : LinearIndependent K v) : LinearIndependent L v := by
  classical
  by_contra hn
  -- A nontrivial relation with the least number of terms.
  have hne : ∃ m, ∃ a : ι →₀ L, a ≠ 0 ∧ Finsupp.linearCombination L v a = 0 ∧ a.support.card = m := by
    rw [linearIndependent_iff] at hn
    push Not at hn
    obtain ⟨a, h0, h1⟩ := hn
    exact ⟨_, a, h1, h0, rfl⟩
  obtain ⟨a, ha, hr, hm⟩ := Nat.find_spec hne
  have hmin : ∀ b : ι →₀ L, Finsupp.linearCombination L v b = 0 → b.support.card < a.support.card →
      b = 0 := by
    intro b hb hlt
    by_contra h0
    exact Nat.find_min hne (hm ▸ hlt) ⟨b, h0, hb, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (Finsupp.ext hc)
  -- Divide by one coefficient.
  let c : ι →₀ L := (a i₀)⁻¹ • a
  have hc1 : c i₀ = 1 := by simp [c, hi₀]
  have hcr : Finsupp.linearCombination L v c = 0 := by simp [c, hr]
  have hcs : c.support ⊆ a.support := Finsupp.support_smul
  -- The difference with a conjugate relation is shorter.
  have hfix : ∀ σ : L ≃ₐ[K] L, ∀ i, σ (c i) = c i := by
    intro σ
    let d : ι →₀ L := c.mapRange σ (map_zero σ) - c
    have hσ : Finsupp.linearCombination L v (c.mapRange σ (map_zero σ)) = 0 := by
      have h1 := congrArg (ρ σ) hcr
      rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum, ← h1]
      exact Finset.sum_congr rfl fun i _ => by rw [h, hf]
    have hd : Finsupp.linearCombination L v d = 0 := by rw [map_sub, hσ, hcr, sub_zero]
    have hlt : d.support.card < a.support.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => hcs ?_, fun he => ?_⟩)
      · rw [Finsupp.mem_support_iff] at hi ⊢
        intro h0
        exact hi (by simp [d, h0])
      · have : i₀ ∈ d.support := he ▸ Finsupp.mem_support_iff.2 hi₀
        exact Finsupp.mem_support_iff.1 this (by simp [d, hc1])
    intro i
    have := DFunLike.congr_fun (hmin d hd hlt) i
    simpa [d, sub_eq_zero] using this
  -- So the coefficients lie in `K`.
  have hK : ∀ i, ∃ k : K, algebraMap K L k = c i := fun i =>
    IsGalois.mem_range_algebraMap_iff_fixed (F := K) (c i) |>.2 fun σ => hfix σ i
  choose k hk using hK
  have := linearIndependent_iff'.1 hv c.support k (by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcr
    rw [← hcr]
    exact Finset.sum_congr rfl fun i _ => by rw [← hk, algebraMap_smul]) i₀
    (Finsupp.mem_support_iff.2 (by rw [hc1]; exact one_ne_zero))
  exact one_ne_zero (hc1.symm.trans (by rw [← hk, this, map_zero]))

omit [IsGalois K L] in
open Classical in
/-- Step 2: the matrix of the conjugates of a basis is invertible. -/
theorem conjugates (b : Module.Basis (L ≃ₐ[K] L) K L) :
    IsUnit (Matrix.of fun i σ : L ≃ₐ[K] L => σ (b i)).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨c, hc, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hli : LinearIndependent L fun σ : L ≃ₐ[K] L => ((σ : L →* L) : L → L) :=
    (linearIndependent_monoidHom L L).comp (fun σ : L ≃ₐ[K] L => (σ : L →* L)) fun σ τ h =>
      AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hz : ∀ x : L, ∑ σ : L ≃ₐ[K] L, c σ * σ x = 0 := by
    intro x
    let f : L →ₗ[K] L := ∑ σ : L ≃ₐ[K] L, c σ • σ.toLinearMap
    have hf : f = 0 := b.ext fun i => by
      have := congrFun he i
      simpa [f, Matrix.mulVec, dotProduct, mul_comm] using this
    simpa [f] using LinearMap.congr_fun hf x
  exact hc (funext fun σ => Fintype.linearIndependent_iff.1 hli c (funext fun x => by
    simpa using hz x) σ)

/-- Step 2: the fixed vectors span. -/
theorem spans {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) :
    Submodule.span L (fixed h : Set V) = ⊤ := by
  classical
  have hcard : Fintype.card (Fin (Module.finrank K L)) = Fintype.card (L ≃ₐ[K] L) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let b := (Module.finBasis K L).reindex (Fintype.equivOfCardEq hcard)
  let M : Matrix (L ≃ₐ[K] L) (L ≃ₐ[K] L) L := Matrix.of fun i σ => σ (b i)
  have hM : IsUnit M.det := conjugates b
  rw [eq_top_iff]
  intro v _
  let w : (L ≃ₐ[K] L) → V := fun i => ∑ σ, ρ σ (b i • v)
  have hw : ∀ i, w i ∈ fixed h := fun i τ => by
    simp only [w, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
      rw [Equiv.coe_mulLeft, map_mul]; rfl
  have he : v = ∑ i, M⁻¹ 1 i • w i := by
    simp only [w, h _ _ v, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have : ∀ σ, ∑ i, M⁻¹ 1 i * σ (b i) = (1 : Matrix (L ≃ₐ[K] L) (L ≃ₐ[K] L) L) 1 σ := fun σ => by
      rw [← Matrix.nonsing_inv_mul M hM]; rfl
    simp only [this, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_one]; rfl
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hw i))

/-- Step 3: a basis of the fixed space is a basis of the whole space. -/
noncomputable def basis {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) {ι : Type*}
    (b : Module.Basis ι K (fixed h)) : Module.Basis ι L V :=
  Module.Basis.mk (independent h (fun i => (b i : V)) (fun i => (b i).2)
    (b.linearIndependent.map' (fixed h).subtype (Submodule.ker_subtype _))) (by
      rw [← spans h, Submodule.span_le]
      intro v hv
      have := b.mem_span ⟨v, hv⟩
      have h2 : v ∈ Submodule.span K (Set.range fun i => (b i : V)) := by
        have h3 := Submodule.mem_map_of_mem (f := (fixed h).subtype) this
        rwa [Submodule.map_span, ← Set.range_comp] at h3
      exact Submodule.span_le_restrictScalars K L _ h2)

@[simp] theorem basis_apply {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) {ι : Type*}
    (b : Module.Basis ι K (fixed h)) (i : ι) : basis h b i = b i := by simp [basis]

/-- Step 3, part (a): `a ⊗ v ↦ a v` is a bijection `L ⊗ V^G → V`. -/
theorem extend_bijective {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) :
    Function.Bijective ((fixed h).subtype.liftBaseChange L) := by
  let b := Module.Basis.ofVectorSpace K (fixed h)
  have he : (fixed h).subtype.liftBaseChange L =
      ((b.baseChange L).equiv (basis h b) (Equiv.refl _)).toLinearMap :=
    (b.baseChange L).ext fun i => by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp
  rw [he]
  exact LinearEquiv.bijective _

/-- Step 3, part (b): the fixed elements of `L ⊗ W` are the `1 ⊗ w`. -/
theorem fixed_natural {W : Type*} [AddCommGroup W] [Module K W] (x : L ⊗[K] W) :
    (∀ σ, natural W σ x = x) ↔ ∃ w : W, x = 1 ⊗ₜ[K] w := by
  constructor
  · intro hx
    let b := Module.Basis.ofVectorSpace K W
    let B := b.baseChange L
    have hB : ∀ σ : L ≃ₐ[K] L, ∀ y i, B.repr (natural W σ y) i = σ (B.repr y i) := by
      intro σ y i
      induction y with
      | tmul a w => simp [B, Algebra.smul_def]
      | add y z hy hz => simp only [map_add, add_apply, hy, hz]
    have hK : ∀ i, ∃ k : K, algebraMap K L k = B.repr x i := fun i =>
      IsGalois.mem_range_algebraMap_iff_fixed (F := K) _ |>.2 fun σ => by rw [← hB, hx]
    choose k hk using hK
    refine ⟨∑ i ∈ (B.repr x).support, k i • b i, ?_⟩
    conv_lhs => rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hk, Module.Basis.baseChange_apply, algebraMap_smul, TensorProduct.tmul_smul]
  · rintro ⟨w, rfl⟩ σ
    simp

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Step 4: a map that commutes with the group sends fixed vectors to fixed vectors. -/
theorem maps_fixed {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ)
    {ρ' : (L ≃ₐ[K] L) →* AddMonoid.End V'} (h' : Semi ρ') (f : V →ₗ[L] V')
    (hf : ∀ σ v, f (ρ σ v) = ρ' σ (f v)) {v : V} (hv : v ∈ fixed h) : f v ∈ fixed h' :=
  fun σ => by rw [← hf, hv σ]

/-- Step 4, part (c): a map of the fixed spaces has exactly one extension that commutes with `G`. -/
theorem extends_map {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ)
    {ρ' : (L ≃ₐ[K] L) →* AddMonoid.End V'} (h' : Semi ρ') (g : fixed h →ₗ[K] fixed h') :
    ∃! f : V →ₗ[L] V', (∀ σ v, f (ρ σ v) = ρ' σ (f v)) ∧ ∀ v : fixed h, f v = g v := by
  let b := Module.Basis.ofVectorSpace K (fixed h)
  let f : V →ₗ[L] V' := (basis h b).constr L fun i => (g (b i) : V')
  have hfg : ∀ v : fixed h, f v = g v := by
    have : (f.restrictScalars K).comp (fixed h).subtype = (fixed h').subtype.comp g :=
      b.ext fun i => by
        have := (basis h b).constr_basis L (fun i => (g (b i) : V')) i
        simpa using this
    exact fun v => LinearMap.congr_fun this v
  have hspan := spans h
  refine ⟨f, ⟨fun σ v => ?_, hfg⟩, fun f' hf' => ?_⟩
  · have hv : v ∈ Submodule.span L (fixed h : Set V) := hspan ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => rw [hx σ, hfg ⟨x, hx⟩, (g ⟨x, hx⟩).2 σ]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx => rw [h, map_smul, hx, map_smul, h']
  · refine LinearMap.ext_on hspan fun x hx => ?_
    rw [hf'.2 ⟨x, hx⟩, hfg ⟨x, hx⟩]

/-- `fld.descent.vector-spaces.proof`. (a) `L ⊗ V^G → V` is bijective, and a basis of `V^G` is a
basis of `V`; (b) the fixed elements of `L ⊗ W`; (c) restriction is a bijection from the maps that
commute with the group to the maps of the fixed spaces. -/
theorem vectorSpaces :
    (∀ {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ),
      Function.Bijective ((fixed h).subtype.liftBaseChange L) ∧
      (∀ (a : L) (v : fixed h), (fixed h).subtype.liftBaseChange L (a ⊗ₜ[K] v) = a • (v : V)) ∧
      ∀ {ι : Type*} (b : Module.Basis ι K (fixed h)), ∃ c : Module.Basis ι L V, ∀ i, c i = b i) ∧
    (∀ {W : Type*} [AddCommGroup W] [Module K W] (x : L ⊗[K] W),
      (∀ σ, natural W σ x = x) ↔ ∃ w : W, x = 1 ⊗ₜ[K] w) ∧
    ∀ {ρ : (L ≃ₐ[K] L) →* AddMonoid.End V} (h : Semi ρ) {ρ' : (L ≃ₐ[K] L) →* AddMonoid.End V'}
      (h' : Semi ρ'),
      (∀ f : V →ₗ[L] V', (∀ σ v, f (ρ σ v) = ρ' σ (f v)) → ∀ v ∈ fixed h, f v ∈ fixed h') ∧
      ∀ g : fixed h →ₗ[K] fixed h',
        ∃! f : V →ₗ[L] V', (∀ σ v, f (ρ σ v) = ρ' σ (f v)) ∧ ∀ v : fixed h, f v = g v :=
  ⟨fun h => ⟨extend_bijective h, fun _ _ => by simp, fun b => ⟨basis h b, basis_apply h b⟩⟩,
    fun x => fixed_natural x,
    fun h _ h' => ⟨fun f hf _ hv => maps_fixed h h' f hf hv, extends_map h h'⟩⟩

end Arche.Lessons.MissingAlgebra.Descent.VectorSpaces
