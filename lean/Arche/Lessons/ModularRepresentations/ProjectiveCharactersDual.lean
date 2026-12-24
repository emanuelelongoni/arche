import Arche.Lessons.ModularRepresentations.ProjectiveCharactersFixed

/-! The module `P* ⊗ M`: its fixed vectors, its Brauer character, and that it is projective.
Auxiliary to ProjectiveCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveCharactersDual

open Module IsLocalRing MonoidAlgebra Shared BrauerCharactersLift BrauerCharactersBasic
  ProjectiveMaps ProjectiveCharactersFixed
open scoped TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Dual
variable (K : Type*) [Field K] {G : Type*} [Group G]
  (P : Type*) [AddCommGroup P] [Module K P] [Module K[G] P] [IsScalarTower K K[G] P]
  (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]

/-- The module of a representation, as a vector space. -/
def un {V : Type*} [AddCommGroup V] [Module K V] (ρ : Representation K G V) : ρ.asModule ≃ₗ[K] V where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem un_smul {V : Type*} [AddCommGroup V] [Module K V] (ρ : Representation K G V) (g : G)
    (x : ρ.asModule) : un K ρ ((single g (1 : K) : K[G]) • x : ρ.asModule) = ρ g (un K ρ x) := by
  rw [ρ.single_smul, one_smul]; rfl

/-- The space `P*` with the action `(g f)(x) = f(g⁻¹ x)`. -/
def DualMod := ((rep K (G := G) P).dual).asModule

instance : AddCommGroup (DualMod K (G := G) P) := inferInstanceAs (AddCommGroup (Dual K P))
instance : Module K (DualMod K (G := G) P) := inferInstanceAs (Module K (Dual K P))
instance : Module K[G] (DualMod K (G := G) P) :=
  inferInstanceAs (Module K[G] ((rep K (G := G) P).dual).asModule)
instance : IsScalarTower K K[G] (DualMod K (G := G) P) :=
  inferInstanceAs (IsScalarTower K K[G] ((rep K (G := G) P).dual).asModule)
instance [FiniteDimensional K P] : FiniteDimensional K (DualMod K (G := G) P) :=
  inferInstanceAs (FiniteDimensional K (Dual K P))

/-- An element of `P*` as a function. -/
def toFun : DualMod K (G := G) P ≃ₗ[K] Dual K P := un K (rep K (G := G) P).dual

theorem dual_smul (g : G) (f : DualMod K (G := G) P) (x : P) :
    toFun K P ((single g (1 : K) : K[G]) • f) x = toFun K P f (act K P g⁻¹ x) :=
  LinearMap.congr_fun (un_smul K (rep K (G := G) P).dual g f) x

section Tensors
variable (N : Type*) [AddCommGroup N] [Module K N] [Module K[G] N] [IsScalarTower K K[G] N]

/-- `f ⊗ m`, as a bilinear map. -/
def tm : N →ₗ[K] M →ₗ[K] Tens K N M (G := G) :=
  (TensorProduct.mk K N M).compr₂ (un K ((rep K (G := G) N).tprod (rep K M))).symm.toLinearMap

/-- An element of the tensor product as a tensor. -/
def unT : Tens K N M (G := G) ≃ₗ[K] N ⊗[K] M := un K ((rep K (G := G) N).tprod (rep K M))

theorem un_tm (f : N) (m : M) :
    unT K (G := G) M N (tm K M N f m) = f ⊗ₜ[K] m := rfl

theorem tm_smul (g : G) (f : N) (m : M) : (single g (1 : K) : K[G]) • tm K (G := G) M N f m =
    tm K M N ((single g (1 : K) : K[G]) • f) ((single g (1 : K) : K[G]) • m) :=
  (unT K (G := G) M N).injective (un_smul K ((rep K (G := G) N).tprod (rep K M)) g _)

variable {K M N} in
theorem tens_induction {C : Tens K N M (G := G) → Prop} (t : Tens K N M (G := G)) (h0 : C 0)
    (h1 : ∀ f m, C (tm K M N f m)) (h2 : ∀ a b, C a → C b → C (a + b)) : C t :=
  TensorProduct.inductionOn (motive := fun z => C ((unT K M N).symm z)) (unT K M N t) h1
    fun a b ha hb => h2 _ _ ha hb

end Tensors

/-! ### `Hom_{K[G]}(P, M)` is the space of fixed vectors of `P* ⊗ M` -/
variable [FiniteDimensional K P] [FiniteDimensional K M]

/-- `P* ⊗ M ≅ Hom_K(P, M)`. -/
def homEquiv : Tens K (DualMod K (G := G) P) M (G := G) ≃ₗ[K] (P →ₗ[K] M) :=
  (unT K M _).trans ((TensorProduct.congr (toFun K P) (LinearEquiv.refl K M)).trans
    (dualTensorHomEquiv (R := K) (M := P) (N := M)))

theorem homEquiv_tm (f : DualMod K (G := G) P) (m : M) (x : P) :
    homEquiv K P M (tm K M _ f m) x = toFun K P f x • m := by
  rw [homEquiv, LinearEquiv.trans_apply, un_tm, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact dualTensorHom_apply (R := K) (toFun K P f) x m

theorem homEquiv_smul (g : G) (t : Tens K (DualMod K (G := G) P) M (G := G)) (x : P) :
    homEquiv K P M ((single g (1 : K) : K[G]) • t) x = act K M g (homEquiv K P M t (act K P g⁻¹ x)) := by
  induction t using tens_induction with
  | h0 => rw [smul_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | h1 f m => rw [tm_smul, homEquiv_tm, homEquiv_tm, dual_smul, (act K M g).map_smul, act_apply K M]
  | h2 a b ha hb =>
    rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, map_add]

variable {K P M} in
/-- The linear maps that commute with `G` are the fixed vectors, for any module `X` that is
identified with `Hom_K(P, M)`. -/
theorem homDim_of_equiv {X : Type*} [AddCommGroup X] [Module K X] [Module K[G] X]
    [IsScalarTower K K[G] X] (e : X ≃ₗ[K] (P →ₗ[K] M))
    (he : ∀ (g : G) t x, e ((single g (1 : K) : K[G]) • t) x = act K M g (e t (act K P g⁻¹ x))) :
    homDim K K[G] P M = finrank K (fixed K G X) := by
  have fix (f : P →ₗ[K[G]] M) : e.symm (f.restrictScalars K) ∈ fixed K G (X) := by
    refine mem_fixed.mpr fun g => e.injective (LinearMap.ext fun x => ?_)
    rw [he, e.apply_symm_apply]
    change single g (1 : K) • f (single g⁻¹ (1 : K) • x) = f x
    rw [← map_smul, smul_smul, single_mul_single, mul_inv_cancel, one_mul]
    exact congrArg f (one_smul K[G] x)
  let T : (P →ₗ[K[G]] M) →ₗ[K] fixed K G (X) :=
    { toFun := fun f => ⟨e.symm (f.restrictScalars K), fix f⟩
      map_add' := fun f g => Subtype.ext ((congrArg e.symm (LinearMap.ext fun _ => rfl)).trans
        (e.symm.map_add (f.restrictScalars K) (g.restrictScalars K)))
      map_smul' := fun c f => Subtype.ext
        ((congrArg e.symm (LinearMap.ext fun _ => rfl)).trans (e.symm.map_smul c (f.restrictScalars K))) }
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective T ⟨fun f f' h => ?_, fun t => ?_⟩)
  · have := e.symm.injective (congrArg Subtype.val h)
    exact LinearMap.ext fun x => LinearMap.congr_fun this x
  · have comm (g : G) (x : P) : e t (single g (1 : K) • x) = single g (1 : K) • e t x := by
      have h := he g t (single g (1 : K) • x)
      rw [mem_fixed.mp t.2 g, act_apply, act_apply, smul_smul, single_mul_single, inv_mul_cancel,
        one_mul] at h
      rw [h]
      exact congrArg (fun y => single g (1 : K) • e t y) (one_smul K[G] x)
    refine ⟨equivariantOfLinearOfComm (e t) comm, Subtype.ext ?_⟩
    change e.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    rfl

theorem homDim_fixed : homDim K K[G] P M =
    finrank K (fixed K G (Tens K (DualMod K (G := G) P) M (G := G))) :=
  homDim_of_equiv (homEquiv K P M) (homEquiv_smul K P M)

/-! ### `P* ⊗ M` is projective -/
variable [Finite G]

/-- The case of a free module `Y`. With the basis `δ_{g,j}` of `Y*`, which `G` permutes, the vectors
`δ_{g,j} ⊗ g m_k` are a basis of `Y* ⊗ M`; so this module is free. -/
theorem free_tensor (n : ℕ) :
    Nonempty ((Fin n × Fin (finrank K M) → K[G]) ≃ₗ[K[G]]
      Tens K (DualMod K (G := G) (Fin n → K[G])) M (G := G)) := by
  classical
  let Y := Fin n → K[G]
  let m := finBasis K M
  let δ (g : G) (j : Fin n) : DualMod K (G := G) Y :=
    (toFun K Y).symm
      { toFun := fun y => (y j).coeff g
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hδ (h g : G) (j : Fin n) : (single h (1 : K) : K[G]) • δ g j = δ (h * g) j := by
    refine (toFun K Y).injective (LinearMap.ext fun y => ?_)
    rw [dual_smul]
    change ((single h⁻¹ (1 : K) : K[G]) * y j).coeff g = (y j).coeff (h * g)
    rw [coeff_single_mul_apply, inv_inv, one_mul]
  have spanδ (f : DualMod K (G := G) Y) : f ∈ Submodule.span K (Set.range fun i : G × Fin n => δ i.1 i.2) := by
    have := Fintype.ofFinite G
    have : f = ∑ i : G × Fin n, toFun K Y f (Pi.single i.2 (single i.1 1)) • δ i.1 i.2 := by
      refine (toFun K Y).injective (LinearMap.ext fun y => ?_)
      rw [map_sum, LinearMap.sum_apply]
      have hy : y = ∑ i : G × Fin n, (y i.2).coeff i.1 • (Pi.single i.2 (single i.1 1) : Y) := by
        funext j
        ext g
        rw [Finset.sum_apply, coeff_sum, sum_apply, Finset.sum_eq_single (g, j)]
        · simp
        · rintro ⟨g', j'⟩ - hne
          by_cases hj : j = j'
          · subst hj
            have : g ≠ g' := fun h => hne (by rw [h])
            simp [coeff_single, Finsupp.single_eq_of_ne this]
          · simp [Pi.single_eq_of_ne hj]
        · simp
      conv_lhs => rw [hy, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let v (i : Fin n × Fin (finrank K M)) := tm K (G := G) M (DualMod K (G := G) Y) (δ 1 i.1) (m i.2)
  let T := Fintype.linearCombination K[G] v
  have hT (g : G) (i : Fin n × Fin (finrank K M)) : tm K M (DualMod K (G := G) Y) (δ g i.1) ((single g (1 : K) : K[G]) • m i.2) ∈
      LinearMap.range (T.restrictScalars K) := by
    refine ⟨Pi.single i (single g 1), ?_⟩
    change T _ = _
    rw [Fintype.linearCombination_apply_single]
    rw [tm_smul, hδ, mul_one]
  have sur : Function.Surjective (T.restrictScalars K) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro t -
    -- it is enough to have `δ_{g,j} ⊗ x` for all `x`, and `x = g (g⁻¹ x)`
    have one (g : G) (j : Fin n) (x : M) : tm K M (DualMod K (G := G) Y) (δ g j) x ∈ LinearMap.range (T.restrictScalars K) := by
      have hx : x = ∑ k, m.repr ((single g⁻¹ (1 : K) : K[G]) • x) k • ((single g (1 : K) : K[G]) • m k) := by
        have h1 := congrArg (act K M g) (m.sum_repr ((single g⁻¹ (1 : K) : K[G]) • x))
        rw [map_sum, act_apply K M g (_ • x), smul_smul, single_mul_single, mul_inv_cancel, one_mul,
          show (single (1 : G) (1 : K) : K[G]) • x = x from one_smul K[G] x] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, h1]; rfl
      rw [hx, map_sum]
      refine sum_mem fun k _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hT g (j, k))
    induction t using tens_induction with
    | h0 => exact zero_mem _
    | h2 a b ha hb => exact add_mem ha hb
    | h1 f x =>
      induction spanδ f using Submodule.span_induction with
      | mem f hf => obtain ⟨i, rfl⟩ := hf; exact one i.1 i.2 x
      | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
  have dim : finrank K (Fin n × Fin (finrank K M) → K[G]) =
      finrank K (Tens K (DualMod K (G := G) Y) M (G := G)) := by
    rw [(homEquiv K Y M).finrank_eq, finrank_linearMap, finrank_pi_fintype, finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  have : FiniteDimensional K (Tens K (DualMod K (G := G) Y) M (G := G)) :=
    (homEquiv K Y M).symm.finiteDimensional
  exact ⟨LinearEquiv.ofBijective T
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur, sur⟩⟩

variable {P} in
/-- A `K[G]`-linear map `u : P → Y` gives a map `P* ⊗ M ← Y* ⊗ M`. -/
def dualMap {Y : Type*} [AddCommGroup Y] [Module K Y] [Module K[G] Y] [IsScalarTower K K[G] Y]
    (u : P →ₗ[K[G]] Y) : Tens K (DualMod K (G := G) Y) M (G := G) →ₗ[K[G]]
      Tens K (DualMod K (G := G) P) M (G := G) :=
  equivariantOfLinearOfComm ((unT K M _).symm.toLinearMap ∘ₗ TensorProduct.map
    ((toFun K P).symm.toLinearMap ∘ₗ Dual.transpose (u.restrictScalars K) ∘ₗ
      (toFun K Y).toLinearMap) LinearMap.id ∘ₗ (unT K M _).toLinearMap) fun g t => by
    induction t using tens_induction with
    | h0 => rw [smul_zero, map_zero, smul_zero]
    | h2 a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
    | h1 f m =>
      rw [tm_smul]
      change tm K M _ ((toFun K P).symm _) _ = (single g (1 : K) : K[G]) • tm K M _ ((toFun K P).symm _) m
      rw [tm_smul]
      congr 2
      refine (toFun K P).injective (LinearMap.ext fun x => ?_)
      rw [dual_smul]
      change toFun K Y (single g (1 : K) • f) (u x) = toFun K Y f (u (act K P g⁻¹ x))
      rw [dual_smul, act_apply, act_apply, u.map_smul]

variable {P} in
theorem dualMap_tm {Y : Type*} [AddCommGroup Y] [Module K Y] [Module K[G] Y] [IsScalarTower K K[G] Y]
    (u : P →ₗ[K[G]] Y) (f : DualMod K (G := G) Y) (m : M) : dualMap K M u (tm K M _ f m) =
      tm K M _ ((toFun K P).symm (toFun K Y f ∘ₗ u.restrictScalars K)) m := rfl

/-- The general case: a direct summand. -/
theorem projective_tensor [Module.Projective K[G] P] :
    Module.Projective K[G] (Tens K (DualMod K (G := G) P) M (G := G)) := by
  have : Module.Finite K[G] P := Module.Finite.of_restrictScalars_finite K K[G] P
  obtain ⟨n, hn⟩ := (Projective.projective_iff (A := K[G]) P).mp inferInstance
  obtain ⟨i, s, hsi⟩ := isSummand_iff.mp hn
  let Y := Fin n → K[G]
  obtain ⟨e⟩ := free_tensor K (G := G) M n
  have : Module.Projective K[G] (Tens K (DualMod K (G := G) Y) M (G := G)) :=
    Module.Projective.of_equiv e
  -- the maps `f ⊗ m ↦ (f ∘ s) ⊗ m` and `f ⊗ m ↦ (f ∘ i) ⊗ m`
  refine Module.Projective.of_split (dualMap K M s) (dualMap K M i) (LinearMap.ext fun t => ?_)
  induction t using tens_induction with
  | h0 => rw [map_zero, map_zero]
  | h2 a b ha hb => rw [map_add, map_add, ha, hb]
  | h1 f m =>
    rw [LinearMap.comp_apply, dualMap_tm, dualMap_tm, LinearMap.id_apply]
    congr 2
    refine (toFun K P).injective (LinearMap.ext fun x => ?_)
    exact congrArg (toFun K P f) (LinearMap.congr_fun hsi x)

end Dual
end
end Arche.Lessons.ModularRepresentations.ProjectiveCharactersDual
