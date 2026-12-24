import Arche.Lessons.MissingAlgebra.Descent.LargerField
import TauCeti.Algebra.CrossedProduct.Splitting.Class
import TauCeti.Algebra.CentralSimple.FiniteGalois
import Mathlib.FieldTheory.SeparableClosure

/-! The Brauer group as a group of classes of continuous cocycles. -/

open Module TauCeti

namespace Arche.Lessons.MissingAlgebra.Descent.BrauerCohomology

set_option autoImplicit false

universe u
variable (K : Type u) [Field K]

/-- The separable closure `K_s`. -/
abbrev S := SeparableClosure K
/-- The group `Γ`. -/
abbrev Gam := S K ≃ₐ[K] S K

variable {K}

/-! ### Continuous cocycles -/

/-- The automorphisms have the same restriction to `L`. -/
def Agree (L : IntermediateField K (S K)) (σ σ' : Gam K) : Prop := ∀ x ∈ L, σ x = σ' x

/-- `L/K` is finite and Galois. -/
def FG (L : IntermediateField K (S K)) : Prop := FiniteDimensional K L ∧ IsGalois K L

/-- A continuous map `Γ → K_sˣ`. -/
def Cont1 (b : Gam K → (S K)ˣ) : Prop := ∃ L, FG L ∧ ∀ σ σ', Agree L σ σ' → b σ = b σ'

/-- A continuous map `Γ × Γ → K_sˣ`. -/
def Cont2 (f : Gam K → Gam K → (S K)ˣ) : Prop :=
  ∃ L, FG L ∧ ∀ σ σ' τ τ', Agree L σ σ' → Agree L τ τ' → f σ τ = f σ' τ'

/-- Each finite extension in `K_s` lies in a finite Galois extension. -/
theorem big (E : IntermediateField K (S K)) [FiniteDimensional K E] : ∃ L, E ≤ L ∧ FG L :=
  ⟨IntermediateField.normalClosure K E (S K), IntermediateField.le_normalClosure E, inferInstance,
    inferInstance⟩

theorem big2 {L₁ L₂ : IntermediateField K (S K)} (h₁ : FG L₁) (h₂ : FG L₂) :
    ∃ L, L₁ ≤ L ∧ L₂ ≤ L ∧ FG L := by
  have := h₁.1
  have := h₂.1
  obtain ⟨L, h, h'⟩ := big (L₁ ⊔ L₂)
  exact ⟨L, le_sup_left.trans h, le_sup_right.trans h, h'⟩

theorem fg_bot : FG (⊥ : IntermediateField K (S K)) := ⟨inferInstance, inferInstance⟩

theorem Cont2.mul {f g : Gam K → Gam K → (S K)ˣ} (hf : Cont2 f) (hg : Cont2 g) : Cont2 (f * g) := by
  obtain ⟨L₁, h₁, hf⟩ := hf
  obtain ⟨L₂, h₂, hg⟩ := hg
  obtain ⟨L, h, h', hL⟩ := big2 h₁ h₂
  exact ⟨L, hL, fun σ σ' τ τ' hσ hτ => congrArg₂ (· * ·)
    (hf _ _ _ _ (fun x hx => hσ x (h hx)) fun x hx => hτ x (h hx))
    (hg _ _ _ _ (fun x hx => hσ x (h' hx)) fun x hx => hτ x (h' hx))⟩

variable (K) in
/-- The group of the continuous cocycles of degree two. -/
def Z2 : Subgroup (Gam K → Gam K → (S K)ˣ) where
  carrier := {f | Cont2 f ∧ ∀ σ τ ρ, f (σ * τ) ρ * f σ τ = σ • f τ ρ * f σ (τ * ρ)}
  one_mem' := ⟨⟨⊥, fg_bot, fun _ _ _ _ _ _ => rfl⟩, fun σ τ ρ => by simp⟩
  mul_mem' := fun {f g} hf hg => ⟨hf.1.mul hg.1, fun σ τ ρ => by
    simp only [Pi.mul_apply, smul_mul']
    rw [mul_mul_mul_comm, hf.2, hg.2, mul_mul_mul_comm]⟩
  inv_mem' := fun {f} hf => ⟨hf.1.imp fun L h => ⟨h.1, fun σ σ' τ τ' hσ hτ =>
      congrArg Inv.inv (h.2 _ _ _ _ hσ hτ)⟩, fun σ τ ρ => by
    simp only [Pi.inv_apply, smul_inv']
    rw [← mul_inv, hf.2, mul_inv]⟩

variable (K) in
/-- The group of the coboundaries of continuous maps. -/
def B2 : Subgroup (Gam K → Gam K → (S K)ˣ) where
  carrier := {f | ∃ b, Cont1 b ∧ ∀ σ τ, f σ τ = σ • b τ * (b (σ * τ))⁻¹ * b σ}
  one_mem' := ⟨1, ⟨⊥, fg_bot, fun _ _ _ => rfl⟩, fun σ τ => by simp⟩
  mul_mem' := by
    rintro f g ⟨b, ⟨L₁, h₁, hb⟩, hf⟩ ⟨c, ⟨L₂, h₂, hc⟩, hg⟩
    obtain ⟨L, h, h', hL⟩ := big2 h₁ h₂
    refine ⟨b * c, ⟨L, hL, fun σ σ' hσ => congrArg₂ (· * ·) (hb _ _ fun x hx => hσ x (h hx))
      (hc _ _ fun x hx => hσ x (h' hx))⟩, fun σ τ => ?_⟩
    simp only [Pi.mul_apply, hf, hg, smul_mul', mul_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  inv_mem' := by
    rintro f ⟨b, ⟨L, h, hb⟩, hf⟩
    refine ⟨b⁻¹, ⟨L, h, fun σ σ' hσ => congrArg Inv.inv (hb _ _ hσ)⟩, fun σ τ => ?_⟩
    simp only [Pi.inv_apply, hf, smul_inv', mul_inv]

variable (K) in
/-- The group `H²(Γ, K_sˣ)`. -/
abbrev H2 := Z2 K ⧸ (B2 K).subgroupOf (Z2 K)

/-! ### Factor sets of finite extensions -/

section Finite
variable (L : IntermediateField K (S K)) [IsGalois K L]

/-- The restriction to `L`. -/
noncomputable def res : Gam K →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L

theorem res_coe (σ : Gam K) (x : L) : (res L σ x : S K) = σ x := AlgEquiv.restrictNormal_commutes σ L x

theorem res_surjective : Function.Surjective (res L) := AlgEquiv.restrictNormalHom_surjective (S K)

theorem res_eq {σ σ' : Gam K} : res L σ = res L σ' ↔ Agree L σ σ' := by
  constructor
  · intro h x hx
    rw [← res_coe L σ ⟨x, hx⟩, h, res_coe]
  · intro h
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [res_coe, res_coe]; exact h x x.2

/-- The cocycle `f` comes from the factor set `c` of `L`. -/
def Comes (f : Gam K → Gam K → (S K)ˣ) (c : TwoCocycle K L) : Prop :=
  ∀ σ τ, (f σ τ : S K) = ((c.toFun (res L σ) (res L τ) : Lˣ) : L)

variable {L}

theorem Comes.unique {f : Gam K → Gam K → (S K)ˣ} {c c' : TwoCocycle K L} (h : Comes L f c)
    (h' : Comes L f c') : c = c' := by
  refine TwoCocycle.ext (funext₂ fun σ τ => Units.ext (Subtype.ext ?_))
  obtain ⟨σ, rfl⟩ := res_surjective L σ
  obtain ⟨τ, rfl⟩ := res_surjective L τ
  exact (h σ τ).symm.trans (h' σ τ)

/-- Each factor set gives a continuous cocycle. -/
theorem exists_comes [FiniteDimensional K L] (c : TwoCocycle K L) : ∃ f : Z2 K, Comes L f.1 c := by
  refine ⟨⟨fun σ τ => Units.map (algebraMap L (S K)).toMonoidHom (c.toFun (res L σ) (res L τ)),
    ⟨L, ⟨inferInstance, inferInstance⟩, fun σ σ' τ τ' hσ hτ => ?_⟩, fun σ τ ρ => Units.ext ?_⟩, fun _ _ => rfl⟩
  · change Units.map _ _ = Units.map _ _
    rw [(res_eq L).2 hσ, (res_eq L).2 hτ]
  · have h := congrArg (algebraMap L (S K)) (c.map_toFun_mul_toFun (res L σ) (res L τ) (res L ρ))
    rw [map_mul, map_mul] at h
    change algebraMap L (S K) _ * algebraMap L (S K) _ = σ (algebraMap L (S K) _) * algebraMap L (S K) _
    rw [map_mul, map_mul, mul_comm, ← h]
    exact congrArg (· * _) (res_coe L σ _)

variable [FiniteDimensional K L]

/-- The passage to a larger field, by part (a). -/
theorem Comes.up {L' : IntermediateField K (S K)} [IsGalois K L'] [FiniteDimensional K L'] (hL : L ≤ L')
    {f : Gam K → Gam K → (S K)ˣ} {c : TwoCocycle K L} (h : Comes L f c) :
    ∃ c' : TwoCocycle K L', Comes L' f c' ∧
      BrauerGroup.crossedProductClass c' = BrauerGroup.crossedProductClass c := by
  let : Algebra L L' := (IntermediateField.inclusion hL).toRingHom.toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨LargerField.inflate c, fun σ τ => ?_, LargerField.same_class c⟩
  have hr : ∀ σ, AlgEquiv.restrictNormalHom L (res L' σ) = res L σ := fun σ => by
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [res_coe]
    have := congrArg (algebraMap L' (S K)) (AlgEquiv.restrictNormal_commutes (res L' σ) L x)
    exact this.trans (res_coe L' σ _)
  rw [h]
  change _ = ((algebraMap L L' (c.toFun (AlgEquiv.restrictNormalHom L (res L' σ))
    (AlgEquiv.restrictNormalHom L (res L' τ)) : Lˣ) : L') : S K)
  rw [hr, hr]
  rfl

/-- Step 3: the class does not depend on the choice of the field. -/
theorem Comes.class_eq {L₂ : IntermediateField K (S K)} [IsGalois K L₂] [FiniteDimensional K L₂]
    {f : Gam K → Gam K → (S K)ˣ} {c : TwoCocycle K L} {c₂ : TwoCocycle K L₂} (h : Comes L f c)
    (h₂ : Comes L₂ f c₂) : BrauerGroup.crossedProductClass c = BrauerGroup.crossedProductClass c₂ := by
  obtain ⟨L', h1, h2, h3, h4⟩ := big2 (L₁ := L) (L₂ := L₂) ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance⟩
  obtain ⟨c', hc, e⟩ := h.up h1
  obtain ⟨c'', hc', e'⟩ := h₂.up h2
  rw [← e, ← e', hc.unique hc']

end Finite

/-! ### Step 2 -/

/-- A finite Galois extension that contains a given one and finitely many elements. -/
theorem big_values {L₁ : IntermediateField K (S K)} (h₁ : FG L₁) {ι : Type*} [Finite ι] (v : ι → S K) :
    ∃ L, L₁ ≤ L ∧ (∀ i, v i ∈ L) ∧ FG L := by
  have : FiniteDimensional K (IntermediateField.adjoin K (Set.range v)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := h₁.1
  obtain ⟨L, h, h'⟩ := big (L₁ ⊔ IntermediateField.adjoin K (Set.range v))
  exact ⟨L, le_sup_left.trans h, fun i => h (le_sup_right (a := L₁)
    (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)), h'⟩

/-- An element of `K_sˣ` that lies in `L`. -/
noncomputable def low (L : IntermediateField K (S K)) (x : (S K)ˣ) (h : (x : S K) ∈ L) : Lˣ :=
  Units.mk0 ⟨x, h⟩ fun h0 => x.ne_zero (congrArg Subtype.val h0)

/-- Every continuous cocycle comes from a factor set of a finite Galois extension. -/
theorem exists_factor_set (f : Z2 K) : ∃ (L : IntermediateField K (S K)) (_ : FiniteDimensional K L)
    (_ : IsGalois K L) (c : TwoCocycle K L), Comes L f.1 c := by
  obtain ⟨f, ⟨L₁, h₁, hf⟩, hc⟩ := f
  have := h₁.1
  have := h₁.2
  choose s hs using res_surjective L₁
  -- The finitely many values.
  obtain ⟨L, hL, hv, h2, h3⟩ := big_values h₁ fun p : (L₁ ≃ₐ[K] L₁) × (L₁ ≃ₐ[K] L₁) =>
    (f (s p.1) (s p.2) : S K)
  have hval : ∀ σ τ, (f σ τ : S K) ∈ L := fun σ τ => by
    rw [hf σ (s (res L₁ σ)) τ (s (res L₁ τ)) ((res_eq L₁).1 (hs _).symm) ((res_eq L₁).1 (hs _).symm)]
    exact hv (_, _)
  choose t ht using res_surjective L
  have hres : ∀ σ τ σ' τ', res L σ = res L σ' → res L τ = res L τ' → f σ τ = f σ' τ' :=
    fun σ τ σ' τ' hσ hτ => hf _ _ _ _ (fun x hx => (res_eq L).1 hσ x (hL hx))
      fun x hx => (res_eq L).1 hτ x (hL hx)
  refine ⟨L, h2, h3, ⟨fun σ τ => low L (f (t σ) (t τ)) (hval _ _), fun σ τ ρ => ?_⟩, fun σ τ => ?_⟩
  · refine Units.ext (Subtype.ext ?_)
    have h := congrArg Units.val (hc (t σ) (t τ) (t ρ))
    have e1 : f (t (σ * τ)) (t ρ) = f (t σ * t τ) (t ρ) :=
      hres _ _ _ _ (by rw [map_mul, ht, ht, ht]) rfl
    have e2 : f (t σ) (t (τ * ρ)) = f (t σ) (t τ * t ρ) :=
      hres _ _ _ _ rfl (by rw [map_mul, ht, ht, ht])
    change (f (t (σ * τ)) (t ρ) : S K) * f (t σ) (t τ) =
      ((σ (low L (f (t τ) (t ρ)) (hval _ _) : L) : L) : S K) * f (t σ) (t (τ * ρ))
    rw [e1, e2]
    refine h.trans (congrArg (· * _) ?_)
    have := res_coe L (t σ) (low L (f (t τ) (t ρ)) (hval _ _) : L)
    rw [ht] at this
    exact this.symm
  · exact congrArg Units.val (hres _ _ _ _ (ht _).symm (ht _).symm)

/-- Every continuous map `Γ → K_sˣ` comes from a finite Galois extension that contains a given one. -/
theorem exists_map {b : Gam K → (S K)ˣ} (hb : Cont1 b) {L₂ : IntermediateField K (S K)} (h₂ : FG L₂) :
    ∃ L, L₂ ≤ L ∧ ∃ (_ : FiniteDimensional K L) (_ : IsGalois K L) (b' : (L ≃ₐ[K] L) → Lˣ),
      ∀ σ, (b σ : S K) = (b' (res L σ) : L) := by
  obtain ⟨L₁, h₁, hb⟩ := hb
  have := h₁.1
  have := h₁.2
  choose s hs using res_surjective L₁
  obtain ⟨L₃, h13, h23, h₃⟩ := big2 h₁ h₂
  obtain ⟨L, hL, hv, h2, h3⟩ := big_values h₃ fun p : L₁ ≃ₐ[K] L₁ => (b (s p) : S K)
  have hval : ∀ σ, (b σ : S K) ∈ L := fun σ => by
    rw [hb σ (s (res L₁ σ)) ((res_eq L₁).1 (hs _).symm)]
    exact hv _
  choose t ht using res_surjective L
  exact ⟨L, h23.trans hL, h2, h3, fun σ => low L (b (t σ)) (hval _), fun σ => congrArg Units.val
    (hb _ _ fun x hx => (res_eq L).1 (ht (res L σ)).symm x (hL (h13 hx)))⟩

/-- The coboundaries of continuous maps are continuous cocycles. -/
theorem B2_le : B2 K ≤ Z2 K := by
  rintro f ⟨b, hb, hf⟩
  obtain ⟨L, -, h2, h3, b', hb'⟩ := exists_map hb fg_bot
  refine ⟨⟨L, ⟨h2, h3⟩, fun σ σ' τ τ' hσ hτ => ?_⟩, fun σ τ ρ => ?_⟩
  · have e1 := (res_eq L).2 hσ
    have e2 := (res_eq L).2 hτ
    have hr : ∀ {ρ ρ'}, res L ρ = res L ρ' → b ρ = b ρ' := fun h => Units.ext (by rw [hb', hb', h])
    have h1 : σ • b τ = σ' • b τ := Units.ext (by
      change σ (b τ : S K) = σ' (b τ : S K)
      rw [hb']; exact hσ _ (Subtype.property _))
    rw [hf, hf, hr e1, hr (show res L (σ * τ) = res L (σ' * τ') by rw [map_mul, map_mul, e1, e2]), h1, hr e2]
  · rw [hf, hf, hf, hf]
    simp only [smul_mul', smul_inv', mul_smul, mul_assoc]
    generalize σ • τ • b ρ = x
    generalize σ • b τ = y
    generalize σ • b (τ * ρ) = z
    generalize b (σ * τ) = w
    generalize b (σ * (τ * ρ)) = t
    generalize b σ = r
    calc x * (t⁻¹ * (w * (y * (w⁻¹ * r)))) = (w * w⁻¹) * (x * (y * (t⁻¹ * r))) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = (z * z⁻¹) * (x * (y * (t⁻¹ * r))) := by rw [mul_inv_cancel, mul_inv_cancel]
      _ = _ := by simp only [mul_comm, mul_left_comm, mul_assoc]

/-! ### Step 3 -/

/-- The class of the crossed product of a factor set from which the cocycle comes. -/
noncomputable def cls (f : Z2 K) : BrauerGroup.{u, u} K :=
  haveI := (exists_factor_set f).choose_spec.choose
  haveI := (exists_factor_set f).choose_spec.choose_spec.choose
  BrauerGroup.crossedProductClass (exists_factor_set f).choose_spec.choose_spec.choose_spec.choose

theorem cls_eq {f : Z2 K} {L : IntermediateField K (S K)} [IsGalois K L] [FiniteDimensional K L]
    {c : TwoCocycle K L} (h : Comes L f.1 c) : cls f = BrauerGroup.crossedProductClass c := by
  have := (exists_factor_set f).choose_spec.choose
  have := (exists_factor_set f).choose_spec.choose_spec.choose
  exact (exists_factor_set f).choose_spec.choose_spec.choose_spec.choose_spec.class_eq h

/-- One field serves for two cocycles, and the map is a homomorphism. -/
noncomputable def clsHom : Z2 K →* BrauerGroup.{u, u} K := MonoidHom.mk' cls fun f g => by
  obtain ⟨L₁, _, _, c, hc⟩ := exists_factor_set f
  obtain ⟨L₂, _, _, d, hd⟩ := exists_factor_set g
  obtain ⟨L, h1, h2, h3, h4⟩ := big2 (L₁ := L₁) (L₂ := L₂) ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance⟩
  obtain ⟨c', hc', -⟩ := hc.up h1
  obtain ⟨d', hd', -⟩ := hd.up h2
  have h : Comes L (f * g).1 (c' * d') := fun σ τ => by
    change (f.1 σ τ : S K) * g.1 σ τ = _
    rw [hc' σ τ, hd' σ τ]; rfl
  rw [cls_eq hc', cls_eq hd', cls_eq h, BrauerGroup.crossedProductClass_mul]

/-- The kernel consists of the coboundaries of continuous maps. -/
theorem ker_clsHom : (clsHom (K := K)).ker = (B2 K).subgroupOf (Z2 K) := by
  ext f
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change cls f = 1 ↔ _
  constructor
  · intro h
    obtain ⟨L, _, _, c, hc⟩ := exists_factor_set f
    rw [cls_eq hc, BrauerGroup.crossedProductClass_eq_one_iff, TwoCocycle.cohomologous_iff] at h
    obtain ⟨b, hb⟩ := h
    refine ⟨fun σ => Units.map (algebraMap L (S K)).toMonoidHom (b (res L σ)),
      ⟨L, ⟨inferInstance, inferInstance⟩, fun σ σ' h => by dsimp only; rw [(res_eq L).2 h]⟩,
      fun σ τ => Units.ext ?_⟩
    have h1 : (σ (b (res L τ) : L) : S K) = ((res L σ (b (res L τ)) : L) : S K) := (res_coe L σ _).symm
    change (f.1 σ τ : S K) = σ (b (res L τ) : L) *
      (Units.map (algebraMap L (S K)).toMonoidHom (b (res L (σ * τ))))⁻¹.1 * (b (res L σ) : L)
    rw [hc σ τ, hb, ← map_mul (res L), h1, ← map_inv, TwoCocycle.toFun_one, Units.val_one, one_mul]
    rfl
  · rintro ⟨b, hb, hf⟩
    obtain ⟨L₁, _, _, c, hc⟩ := exists_factor_set f
    obtain ⟨L, h1, _, _, b', hb'⟩ := exists_map hb (L₂ := L₁) ⟨inferInstance, inferInstance⟩
    obtain ⟨c', hc', -⟩ := hc.up h1
    rw [cls_eq hc', BrauerGroup.crossedProductClass_eq_one_iff, TwoCocycle.cohomologous_iff]
    refine ⟨b', fun σ τ => Subtype.ext ?_⟩
    obtain ⟨σ, rfl⟩ := res_surjective L σ
    obtain ⟨τ, rfl⟩ := res_surjective L τ
    have h1 : (b (σ * τ))⁻¹ = Units.map (algebraMap L (S K)).toMonoidHom (b' (res L (σ * τ)))⁻¹ := by
      rw [map_inv]; exact congrArg Inv.inv (Units.ext (hb' _))
    have h2 : σ (b τ : S K) = ((res L σ (b' (res L τ)) : L) : S K) := by rw [res_coe, hb']
    rw [← hc' σ τ, hf, ← map_mul (res L), TwoCocycle.toFun_one, Units.val_one, one_mul, h1]
    change σ (b τ : S K) * _ * (b σ : S K) = _
    rw [h2, hb']
    rfl

/-- Each class is the class of a crossed product. -/
theorem clsHom_surjective : Function.Surjective (clsHom (K := K)) := fun x => by
  induction x using Quotient.inductionOn with
  | _ A =>
  obtain ⟨L, _, _, h⟩ := Algebra.exists_finiteGalois_splittingField K A
  obtain ⟨c, hc⟩ := BrauerGroup.exists_crossedProductClass_eq_of_isSplittingField h
  obtain ⟨f, hf⟩ := exists_comes c
  exact ⟨f, (cls_eq hf).trans hc⟩

/-- `fld.descent.brauer-cohomology.proof`. (a) The crossed products of a factor set and of its extension
to a larger field have the same class. (b) `H²(Γ, K_sˣ)` is isomorphic to `Br(K)`. -/
theorem brauerCohomology :
    (∀ (L L' : Type u) [Field L] [Algebra K L] [Field L'] [Algebra K L'] [Algebra L L']
      [IsScalarTower K L L'] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
      [IsGalois K L'] (c : TwoCocycle K L) (c' : TwoCocycle K L'),
      (∀ σ τ, (c'.toFun σ τ : L') = algebraMap L L' (c.toFun (σ.restrictNormal L) (τ.restrictNormal L))) →
      BrauerGroup.crossedProductClass c' = BrauerGroup.crossedProductClass c) ∧
    ∃ e : H2 K ≃* BrauerGroup.{u, u} K, ∀ (L : IntermediateField K (S K)) [FiniteDimensional K L]
      [IsGalois K L] (c : TwoCocycle K L), (∃ f : Z2 K, Comes L f.1 c) ∧
        ∀ f : Z2 K, Comes L f.1 c → e (f : H2 K) = BrauerGroup.crossedProductClass c := by
  constructor
  · intro L L' _ _ _ _ _ _ _ _ _ _ c c' h
    have : c' = LargerField.inflate c := TwoCocycle.ext (funext₂ fun σ τ => Units.ext (h σ τ))
    rw [this, LargerField.same_class]
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq ker_clsHom.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective clsHom clsHom_surjective),
      fun L _ _ c => ⟨exists_comes c, fun f hf => cls_eq hf⟩⟩

end Arche.Lessons.MissingAlgebra.Descent.BrauerCohomology
