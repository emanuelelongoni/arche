import Arche.Lessons.MissingAlgebra.Descent.TensorPowers

/-! Forms of a structure and the first cohomology of the Galois group. -/

open scoped TensorProduct
open Module PiTensorProduct

namespace Arche.Lessons.MissingAlgebra.Descent.Forms

set_option autoImplicit false

open VectorSpaces TensorPowers

/-! ### Cohomology -/

section Cohomology
variable (G A : Type*) [Group G] [Group A] [MulDistribMulAction G A]

/-- A cocycle: `a_{στ} = a_σ σ(a_τ)`. -/
def Cocycle := {a : G → A // ∀ σ τ, a (σ * τ) = a σ * σ • a τ}

variable {G A} in
/-- Equivalent cocycles: `a'_σ = b⁻¹ a_σ σ(b)`. -/
def Equivalent (a a' : Cocycle G A) : Prop := ∃ b : A, ∀ σ, a'.1 σ = b⁻¹ * a.1 σ * σ • b

instance cocycleSetoid : Setoid (Cocycle G A) where
  r := Equivalent
  iseqv :=
    { refl := fun a => ⟨1, fun σ => by simp⟩
      symm := by
        rintro a a' ⟨b, h⟩
        exact ⟨b⁻¹, fun σ => by rw [h, smul_inv']; group⟩
      trans := by
        rintro a a' a'' ⟨b, h⟩ ⟨c, h'⟩
        exact ⟨b * c, fun σ => by rw [h', h, smul_mul']; group⟩ }

/-- The set `H¹(G, A)`. -/
def H1 := Quotient (cocycleSetoid G A)

/-- The cocycle `1`. -/
def trivialCocycle : Cocycle G A := ⟨fun _ => 1, fun _ _ => by simp⟩

end Cohomology

/-! ### Structures -/

section Structures
variable {J : Type*} (p q : J → ℕ)

/-- A structure on `V`: linear maps `t_j : V^{⊗p_j} → V^{⊗q_j}`. -/
abbrev Str (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  ∀ j, TP F (p j) V →ₗ[F] TP F (q j) V

/-- The map of the tensor powers. -/
noncomputable abbrev mapTP {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
    [Module F V'] (e : V →ₗ[F] V') (n : ℕ) : TP F n V →ₗ[F] TP F n V' := PiTensorProduct.map fun _ => e

variable {p q}

/-- `e` carries the maps `t_j` to the maps `t'_j`. -/
def IsIso {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (t : Str p q F V) (t' : Str p q F V') (e : V ≃ₗ[F] V') : Prop :=
  ∀ j x, mapTP e.toLinearMap (q j) (t j x) = t' j (mapTP e.toLinearMap (p j) x)

section Iso
variable {F V V' V'' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
  [AddCommGroup V''] [Module F V'']

theorem mapTP_trans (e : V ≃ₗ[F] V') (e' : V' ≃ₗ[F] V'') (n : ℕ) (x : TP F n V) :
    mapTP (e.trans e').toLinearMap n x = mapTP e'.toLinearMap n (mapTP e.toLinearMap n x) :=
  LinearMap.congr_fun (PiTensorProduct.map_comp (fun _ => e'.toLinearMap) fun _ => e.toLinearMap) x

theorem mapTP_refl (n : ℕ) (x : TP F n V) : mapTP (LinearEquiv.refl F V).toLinearMap n x = x :=
  LinearMap.congr_fun PiTensorProduct.map_id x

theorem IsIso.refl (t : Str p q F V) : IsIso t t (LinearEquiv.refl F V) := fun j x => by
  rw [mapTP_refl, mapTP_refl]

theorem IsIso.trans {t : Str p q F V} {t' : Str p q F V'} {t'' : Str p q F V''} {e : V ≃ₗ[F] V'}
    {e' : V' ≃ₗ[F] V''} (h : IsIso t t' e) (h' : IsIso t' t'' e') : IsIso t t'' (e.trans e') :=
  fun j x => by rw [mapTP_trans, h, h', ← mapTP_trans]

theorem IsIso.symm {t : Str p q F V} {t' : Str p q F V'} {e : V ≃ₗ[F] V'} (h : IsIso t t' e) :
    IsIso t' t e.symm := fun j x => by
  have hx : mapTP e.toLinearMap (p j) (mapTP e.symm.toLinearMap (p j) x) = x := by
    rw [← mapTP_trans, LinearEquiv.symm_trans_self, mapTP_refl]
  conv_lhs => rw [← hx, ← h, ← mapTP_trans, LinearEquiv.self_trans_symm, mapTP_refl]

/-- The group of the automorphisms of a structure. -/
def Aut (t : Str p q F V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {e | IsIso t t e}
  one_mem' := IsIso.refl t
  mul_mem' h h' := h'.trans h
  inv_mem' h := h.symm

end Iso
end Structures

/-! ### Extension of the scalars -/

section Extension
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V W W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']
variable {J : Type*} {p q : J → ℕ}

variable (K L V) in
/-- The map `v ↦ 1 ⊗ v`. -/
noncomputable def one : V →ₗ[K] L ⊗[K] V := TensorProduct.mk K L V 1

theorem one_apply (v : V) : one K L V v = 1 ⊗ₜ[K] v := rfl
theorem one_base : IsBaseChange L (one K L V) := TensorProduct.isBaseChange K V L

/-- The extension of one map `t_j`. -/
noncomputable def extOne {m n : ℕ} (t : TP K m V →ₗ[K] TP K n V) :
    TP L m (L ⊗[K] V) →ₗ[L] TP L n (L ⊗[K] V) :=
  extPow (K := K) (L := L) (V := V) (U := L ⊗[K] V) (f := one K L V)
    (one_base (K := K) (L := L) (V := V)) t

theorem extOne_emb {m n : ℕ} (t : TP K m V →ₗ[K] TP K n V) (x : TP K m V) :
    extOne (L := L) t (emb (L := L) (one K L V) m x) = emb (L := L) (one K L V) n (t x) :=
  extPow_emb (K := K) (L := L) (V := V) (U := L ⊗[K] V) (f := one K L V)
    (one_base (K := K) (L := L) (V := V)) t x

/-- The structure `V_L`. -/
noncomputable def extS (t : Str p q K V) : Str p q L (L ⊗[K] V) := fun j =>
  extOne (t j)

theorem extS_emb (t : Str p q K V) (j : J) (x : TP K (p j) V) :
    extS (L := L) t j (emb (L := L) (one K L V) (p j) x) = emb (L := L) (one K L V) (q j) (t j x) :=
  extOne_emb (t j) x

/-- Naturality of the maps of the tensor powers. -/
theorem mapTP_emb {U U' : Type*} [AddCommGroup U] [Module L U] [Module K U] [IsScalarTower K L U]
    [AddCommGroup U'] [Module L U'] [Module K U'] [IsScalarTower K L U'] {f : V →ₗ[K] U}
    {f' : W →ₗ[K] U'} {ψ : U →ₗ[L] U'} {g : V →ₗ[K] W} (h : ∀ v, ψ (f v) = f' (g v)) (n : ℕ)
    (x : TP K n V) : mapTP ψ n (emb (L := L) f n x) = emb (L := L) f' n (mapTP g n x) := by
  induction x using tp_induction with
  | h r v =>
    simp only [map_smul, emb_tprod, PiTensorProduct.map_tprod]
    rw [LinearMap.map_smul_of_tower, PiTensorProduct.map_tprod]
    simp only [h]
  | ha x y hx hy => simp only [map_add, hx, hy]

theorem mapTP_powAct {U U' : Type*} [AddCommGroup U] [Module L U] [AddCommGroup U'] [Module L U']
    {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) {ρ' : (L ≃ₐ[K] L) →* AddMonoid.End U'}
    (h' : Semi ρ') (σ : L ≃ₐ[K] L) {ψ φ : U →ₗ[L] U'} (hc : ∀ u, ψ (ρ σ u) = ρ' σ (φ u)) (n : ℕ)
    (x : TP L n U) : mapTP ψ n (powAct h n σ x) = powAct h' n σ (mapTP φ n x) := by
  induction x using tp_induction with
  | h r v =>
    rw [semi_powAct h n, powAct_tprod, map_smul, map_smul, semi_powAct h' n]
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, powAct_tprod]
    simp only [hc]
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- The maps `t_j` are defined over `K`, so they commute with the group. -/
theorem extS_powAct (t : Str p q K V) (σ : L ≃ₐ[K] L) (j : J) (x : TP L (p j) (L ⊗[K] V)) :
    powAct (semi_natural V) (q j) σ (extS t j x) = extS t j (powAct (semi_natural V) (p j) σ x) := by
  have hfix : ∀ (σ : L ≃ₐ[K] L) v, natural V σ (one K L V v) = one K L V v := fun σ v => by
    simp [one_apply]
  induction x using (baseChange_emb (one_base (K := K) (L := L) (V := V)) (p j)).inductionOn with
  | tmul v => rw [extS_emb, powAct_emb _ hfix, powAct_emb _ hfix, extS_emb]
  | smul a y hy => rw [map_smul, semi_powAct, hy, semi_powAct, map_smul]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The map `σφσ⁻¹`. -/
noncomputable def tw (σ : L ≃ₐ[K] L) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) : L ⊗[K] V ≃ₗ[L] L ⊗[K] W where
  toFun x := natural W σ (φ (natural V σ⁻¹ x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    rw [semi_natural, map_smul, semi_natural]
    exact congrArg (· • _) (σ.apply_symm_apply a)
  invFun x := natural V σ (φ.symm (natural W σ⁻¹ x))
  left_inv x := by
    have h1 : ∀ y, natural W σ⁻¹ (natural W σ y) = y := fun y => by
      exact act_inv _ σ _
    have h2 : ∀ y, natural V σ (natural V σ⁻¹ y) = y := fun y => by
      exact act_inv' _ σ _
    change natural V σ (φ.symm (natural W σ⁻¹ (natural W σ (φ (natural V σ⁻¹ x))))) = x
    rw [h1, φ.symm_apply_apply, h2]
  right_inv x := by
    have h1 : ∀ y, natural V σ⁻¹ (natural V σ y) = y := fun y => by
      exact act_inv _ σ _
    have h2 : ∀ y, natural W σ (natural W σ⁻¹ y) = y := fun y => by
      exact act_inv' _ σ _
    change natural W σ (φ (natural V σ⁻¹ (natural V σ (φ.symm (natural W σ⁻¹ x))))) = x
    rw [h1, φ.apply_symm_apply, h2]

theorem tw_apply (σ : L ≃ₐ[K] L) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) (x : L ⊗[K] V) :
    tw σ φ x = natural W σ (φ (natural V σ⁻¹ x)) := rfl

theorem nat_inv (σ : L ≃ₐ[K] L) (x : L ⊗[K] V) : natural V σ⁻¹ (natural V σ x) = x := by
  exact act_inv _ σ _

theorem nat_inv' (σ : L ≃ₐ[K] L) (x : L ⊗[K] V) : natural V σ (natural V σ⁻¹ x) = x := by
  exact act_inv' _ σ _

theorem tw_natural (σ : L ≃ₐ[K] L) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) (x : L ⊗[K] V) :
    tw σ φ (natural V σ x) = natural W σ (φ x) := by rw [tw_apply, nat_inv]

theorem tw_trans (σ : L ≃ₐ[K] L) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) (ψ : L ⊗[K] W ≃ₗ[L] L ⊗[K] W') :
    tw σ (φ.trans ψ) = (tw σ φ).trans (tw σ ψ) := LinearEquiv.ext fun x => by
  rw [LinearEquiv.trans_apply, tw_apply, tw_apply σ φ, tw_natural, LinearEquiv.trans_apply]

theorem tw_symm (σ : L ≃ₐ[K] L) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) : tw σ φ.symm = (tw σ φ).symm := rfl

theorem tw_mul (σ τ : L ≃ₐ[K] L) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) : tw (σ * τ) φ = tw σ (tw τ φ) :=
  LinearEquiv.ext fun x => by
    rw [tw_apply, tw_apply, tw_apply, act_mul, mul_inv_rev, act_mul]

theorem tw_one (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) : tw 1 φ = φ := LinearEquiv.ext fun x => by
  rw [tw_apply, inv_one, map_one, map_one]; rfl

/-- `σφσ⁻¹` is an isomorphism of structures if `φ` is one. -/
theorem tw_isIso {t : Str p q K V} {s : Str p q K W} {φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W}
    (h : IsIso (extS t) (extS s) φ) (σ : L ≃ₐ[K] L) : IsIso (extS t) (extS s) (tw σ φ) := fun j x => by
  obtain ⟨y, rfl⟩ : ∃ y, powAct (semi_natural V) (p j) σ y = x :=
    ⟨powAct (semi_natural V) (p j) σ⁻¹ x, by
      exact act_inv' _ σ _⟩
  have hc : ∀ n z, mapTP (tw σ φ).toLinearMap n (powAct (semi_natural V) n σ z) =
      powAct (semi_natural W) n σ (mapTP φ.toLinearMap n z) := fun n z =>
    mapTP_powAct _ _ σ (tw_natural σ φ) n z
  rw [← extS_powAct, hc, h, extS_powAct, hc]

/-- The action of the group on the automorphisms of `V_L`. -/
noncomputable instance (t : Str p q K V) :
    MulDistribMulAction (L ≃ₐ[K] L) (Aut (extS (L := L) t)) where
  smul σ α := ⟨tw σ α.1, tw_isIso α.2 σ⟩
  one_smul _ := Subtype.ext (tw_one _)
  mul_smul _ _ _ := Subtype.ext (tw_mul _ _ _)
  smul_mul σ α β := Subtype.ext (tw_trans σ β.1 α.1)
  smul_one σ := Subtype.ext (LinearEquiv.ext fun x => nat_inv' σ x)

theorem smul_coe (t : Str p q K V) (σ : L ≃ₐ[K] L) (α : Aut (extS (L := L) t)) :
    (σ • α).1 = tw σ α.1 := rfl

theorem mapTP_one (ψ : L ⊗[K] W →ₗ[L] L ⊗[K] W') (g : W →ₗ[K] W')
    (h : ∀ w, ψ (one K L W w) = one K L W' (g w)) (n : ℕ) (x : TP K n W) :
    mapTP ψ n (emb (L := L) (one K L W) n x) = emb (L := L) (one K L W') n (mapTP g n x) :=
  mapTP_emb (K := K) (L := L) (U := L ⊗[K] W) (U' := L ⊗[K] W') (f := one K L W) (f' := one K L W')
    (ψ := ψ) (g := g) h n x

/-- Linear maps over `L` are determined by the tensor powers of `W`. -/
theorem one_ext {m n : ℕ} (g₁ g₂ : TP L m (L ⊗[K] W) →ₗ[L] TP L n (L ⊗[K] W'))
    (h : ∀ x, g₁ (emb (L := L) (one K L W) m x) = g₂ (emb (L := L) (one K L W) m x)) : g₁ = g₂ :=
  (baseChange_emb (K := K) (L := L) (U := L ⊗[K] W) (one_base (K := K) (L := L) (V := W)) m).algHom_ext
    g₁ g₂ h

theorem emb_one_injective (n : ℕ) :
    Function.Injective (emb (K := K) (L := L) (one K L W) n) :=
  emb_injective (K := K) (L := L) (U := L ⊗[K] W) (one_base (K := K) (L := L) (V := W)) n

/-- The extension of a map over `K`. -/
noncomputable def up (g : W ≃ₗ[K] W') : L ⊗[K] W ≃ₗ[L] L ⊗[K] W' := g.baseChange K L W W'

theorem up_one (g : W ≃ₗ[K] W') (w : W) : up (L := L) g (one K L W w) = one K L W' (g w) := by
  simp [up, one_apply]

theorem up_isIso {s : Str p q K W} {s' : Str p q K W'} {g : W ≃ₗ[K] W'} (h : IsIso s s' g) :
    IsIso (extS (L := L) s) (extS s') (up g) := fun j x => by
  have he := mapTP_one (up (L := L) g).toLinearMap g.toLinearMap (up_one g)
  refine LinearMap.congr_fun (one_ext
    ((mapTP (up (L := L) g).toLinearMap (q j)) ∘ₗ extS s j)
    (extS s' j ∘ₗ mapTP (up (L := L) g).toLinearMap (p j)) fun z => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extS_emb, he, he, extS_emb, h]

theorem tw_up (σ : L ≃ₐ[K] L) (g : W ≃ₗ[K] W') : tw σ (up (L := L) g) = up g :=
  LinearEquiv.ext fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, natural W σ y = x := ⟨_, nat_inv' σ x⟩
    rw [tw_natural]
    induction y with
    | tmul a w => simp [up]
    | add y z hy hz => simp only [map_add, hy, hz]

/-! ### Step 1 -/

/-- The cocycle `a_σ = φ⁻¹ σφσ⁻¹` of an isomorphism `φ : V_L → W_L`. -/
noncomputable def cocycle {t : Str p q K V} {s : Str p q K W} (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W)
    (h : IsIso (extS t) (extS s) φ) : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t)) :=
  ⟨fun σ => ⟨(tw σ φ).trans φ.symm, (tw_isIso h σ).trans h.symm⟩, fun σ τ => Subtype.ext (by
    change (tw (σ * τ) φ).trans φ.symm =
      (tw σ ((tw τ φ).trans φ.symm)).trans ((tw σ φ).trans φ.symm)
    rw [tw_trans, tw_symm, tw_mul]
    ext x
    simp)⟩

theorem cocycle_apply {t : Str p q K V} {s : Str p q K W} (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W)
    (h : IsIso (extS t) (extS s) φ) (σ : L ≃ₐ[K] L) (x : L ⊗[K] V) :
    ((cocycle φ h).1 σ).1 x = φ.symm (natural W σ (φ (natural V σ⁻¹ x))) := rfl

/-- Step 1: isomorphic forms, with any choice of the isomorphisms over `L`, give the same class. -/
theorem same_class {t : Str p q K V} {s : Str p q K W} {s' : Str p q K W'}
    (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) (h : IsIso (extS t) (extS s) φ)
    (φ' : L ⊗[K] V ≃ₗ[L] L ⊗[K] W') (h' : IsIso (extS t) (extS s') φ') (g : W ≃ₗ[K] W')
    (hg : IsIso s s' g) : Equivalent (cocycle φ h) (cocycle φ' h') := by
  -- `φ' = ψφb` with `b ∈ A`.
  let b : Aut (extS (L := L) t) :=
    ⟨φ'.trans ((up g).symm.trans φ.symm), h'.trans ((up_isIso hg).symm.trans h.symm)⟩
  refine ⟨b, fun σ => Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  change φ'.symm (tw σ φ' x) =
    (φ'.trans ((up g).symm.trans φ.symm)).symm (φ.symm (tw σ φ
      (tw σ (φ'.trans ((up g).symm.trans φ.symm)) x)))
  rw [tw_trans, tw_trans, tw_symm, tw_symm, tw_up]
  simp

/-! ### Step 2 -/

variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem one_injective : Function.Injective (one K L V) := baseChange_injective one_base

theorem fixed_one (x : L ⊗[K] V) : (∀ σ : L ≃ₐ[K] L, natural V σ x = x) ↔ ∃ v, one K L V v = x := by
  rw [fixed_natural]
  exact ⟨fun ⟨w, h⟩ => ⟨w, h.symm⟩, fun ⟨w, h⟩ => ⟨w, h.symm⟩⟩

/-- Step 2: an isomorphism over `L` that commutes with the group comes from one over `K`. -/
theorem descend {s : Str p q K W} {s' : Str p q K W'} (ψ : L ⊗[K] W ≃ₗ[L] L ⊗[K] W')
    (hψ : IsIso (extS s) (extS s') ψ) (hc : ∀ (σ : L ≃ₐ[K] L) x, ψ (natural W σ x) = natural W' σ (ψ x)) :
    ∃ g : W ≃ₗ[K] W', IsIso s s' g := by
  have h1 : ∀ w, ∃ w', one K L W' w' = ψ (one K L W w) := fun w => (fixed_one _).1 fun σ => by
    rw [← hc, (fixed_one (one K L W w)).2 ⟨w, rfl⟩]
  have h2 : ∀ w', ∃ w, one K L W w = ψ.symm (one K L W' w') := fun w' => (fixed_one _).1 fun σ => by
    apply ψ.injective
    rw [hc, ψ.apply_symm_apply, (fixed_one (one K L W' w')).2 ⟨w', rfl⟩]
  choose g hg using h1
  choose g' hg' using h2
  let e : W ≃ₗ[K] W' :=
    { toFun := g
      map_add' := fun x y => one_injective (K := K) (L := L) (by rw [hg]; simp only [map_add, hg])
      map_smul' := fun c x => one_injective (K := K) (L := L) (by
        rw [hg, RingHom.id_apply]
        simp only [map_smul, hg]
        exact LinearMap.map_smul_of_tower ψ.toLinearMap c _)
      invFun := g'
      left_inv := fun x => one_injective (K := K) (L := L) (by rw [hg', hg, ψ.symm_apply_apply])
      right_inv := fun x => one_injective (K := K) (L := L) (by rw [hg, hg', ψ.apply_symm_apply]) }
  have he := mapTP_one ψ.toLinearMap e.toLinearMap fun w => (hg w).symm
  refine ⟨e, fun j x => emb_one_injective (L := L) (q j) ?_⟩
  rw [← he, ← extS_emb, hψ, he, extS_emb]

/-- Step 2: forms with the same class are isomorphic over `K`. -/
theorem iso_of_class {t : Str p q K V} {s : Str p q K W} {s' : Str p q K W'}
    (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W) (h : IsIso (extS t) (extS s) φ)
    (φ' : L ⊗[K] V ≃ₗ[L] L ⊗[K] W') (h' : IsIso (extS t) (extS s') φ')
    (he : Equivalent (cocycle φ h) (cocycle φ' h')) : ∃ g : W ≃ₗ[K] W', IsIso s s' g := by
  obtain ⟨b, hb⟩ := he
  -- After changing `φ` to `φb` the cocycles are equal.
  let φ₁ := b.1.trans φ
  have h₁ : IsIso (extS t) (extS s) φ₁ := b.2.trans h
  have hab : ∀ σ x, φ'.symm (tw σ φ' x) = φ₁.symm (tw σ φ₁ x) := fun σ x => by
    have := LinearEquiv.congr_fun (congrArg Subtype.val (hb σ)) x
    refine this.trans ?_
    change b.1.symm (φ.symm (tw σ φ (tw σ b.1 x))) = b.1.symm (φ.symm (tw σ (b.1.trans φ) x))
    rw [tw_trans]; rfl
  refine descend (φ₁.symm.trans φ') (h₁.symm.trans h') fun σ x => ?_
  obtain ⟨y, rfl⟩ := φ₁.surjective x
  have h3 := hab σ (natural V σ y)
  rw [tw_natural, tw_natural] at h3
  change φ' (φ₁.symm (natural W σ (φ₁ y))) = natural W' σ (φ' (φ₁.symm (φ₁ y)))
  rw [← h3, φ'.apply_symm_apply, φ₁.symm_apply_apply]

/-! ### Step 3 -/

/-- The new action `σ * v = a_σ(σ(v))`. -/
noncomputable def newAct {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t))) :
    (L ≃ₐ[K] L) →* AddMonoid.End (L ⊗[K] V) where
  toFun σ := ((a.1 σ).1.toLinearMap.toAddMonoidHom).comp (natural V σ)
  map_one' := by
    have h1 : a.1 1 = 1 := by
      have := a.2 1 1
      rwa [one_mul, one_smul, left_eq_mul] at this
    rw [h1, map_one]; rfl
  map_mul' σ τ := AddMonoidHom.ext fun v => by
    change (a.1 (σ * τ)).1 (natural V (σ * τ) v) =
      (a.1 σ).1 (natural V σ ((a.1 τ).1 (natural V τ v)))
    rw [a.2, map_mul]
    change (a.1 σ).1 (tw σ (a.1 τ).1 (natural V σ (natural V τ v))) = _
    rw [tw_natural]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem newAct_apply {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t)))
    (σ : L ≃ₐ[K] L) (v : L ⊗[K] V) : newAct a σ v = (a.1 σ).1 (natural V σ v) := rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem semi_newAct {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t))) :
    Semi (newAct a) := fun σ c v => by
  rw [newAct_apply, semi_natural, map_smul]; rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The maps `t_j` commute with the new action. -/
theorem extS_newAct {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t)))
    (σ : L ≃ₐ[K] L) (j : J) (x : TP L (p j) (L ⊗[K] V)) :
    powAct (semi_newAct a) (q j) σ (extS t j x) = extS t j (powAct (semi_newAct a) (p j) σ x) := by
  have hn : ∀ n (z : TP L n (L ⊗[K] V)), powAct (semi_newAct a) n σ z =
      mapTP (a.1 σ).1.toLinearMap n (powAct (semi_natural V) n σ z) := fun n z => by
    have h1 := mapTP_powAct (semi_natural V) (semi_newAct a) σ (ψ := (a.1 σ).1.toLinearMap)
      (φ := LinearMap.id) (fun u => rfl) n z
    rw [h1]
    exact congrArg _ (LinearMap.congr_fun PiTensorProduct.map_id z).symm
  rw [hn, hn, extS_powAct, (a.1 σ).2]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- If `W ⊆ V_L` has the structure induced by `V_L`, then `W_L ≅ V_L` as structures. -/
theorem iso_of_induced {t : Str p q K V} {s : Str p q K W} (f : W →ₗ[K] L ⊗[K] V)
    (hs : ∀ j x, emb (L := L) f (q j) (s j x) = extS t j (emb (L := L) f (p j) x))
    (ι : L ⊗[K] W ≃ₗ[L] L ⊗[K] V) (hι : ∀ w, ι (one K L W w) = f w) :
    IsIso (extS s) (extS t) ι := fun j x => by
  have hιe : ∀ n (z : TP K n W), mapTP ι.toLinearMap n (emb (L := L) (one K L W) n z) =
      emb (L := L) f n z := fun n z => by
    have h1 := mapTP_emb (K := K) (L := L) (U := L ⊗[K] W) (U' := L ⊗[K] V) (f := one K L W)
      (f' := f) (ψ := ι.toLinearMap) (g := LinearMap.id) hι n z
    rw [h1]
    exact congrArg _ (LinearMap.congr_fun PiTensorProduct.map_id z)
  refine LinearMap.congr_fun (one_ext ((mapTP ι.toLinearMap (q j)) ∘ₗ extS s j)
    (extS t j ∘ₗ mapTP ι.toLinearMap (p j)) fun z => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extS_emb, hιe, hιe]
  exact hs j z

/-- The isomorphism `ι : W_L → V_L` for the space `W` of the vectors fixed by the new action. -/
noncomputable def iota {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t))) :
    L ⊗[K] fixed (semi_newAct a) ≃ₗ[L] L ⊗[K] V :=
  LinearEquiv.ofBijective _ (extend_bijective (semi_newAct a))

theorem iota_tmul {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t))) (c : L)
    (w : fixed (semi_newAct a)) : iota a (c ⊗ₜ[K] w) = c • (w : L ⊗[K] V) := by
  change (fixed (semi_newAct a)).subtype.liftBaseChange L (c ⊗ₜ[K] w) = _
  simp

/-- The action on `W_L` corresponds to the new action. -/
theorem iota_natural {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t)))
    (σ : L ≃ₐ[K] L) (x : L ⊗[K] fixed (semi_newAct a)) :
    iota a (natural (fixed (semi_newAct a)) σ x) = newAct a σ (iota a x) := by
  induction x with
  | tmul c w => rw [natural_tmul, iota_tmul, iota_tmul, semi_newAct, w.2 σ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Step 3: the maps `t_j` give a structure on the space `W` of the fixed vectors. -/
theorem exists_structure {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t))) :
    ∃ s : Str p q K (fixed (semi_newAct a)), IsIso (extS t) (extS s) (iota a).symm := by
  have hf : IsBaseChange L (fixed (semi_newAct a)).subtype :=
    IsBaseChange.of_equiv (iota a) fun w => by rw [iota_tmul, one_smul]; rfl
  choose s hs using fun j => descend_map (K := K) (L := L) (U := L ⊗[K] V) hf (semi_newAct a)
    (fun σ w => w.2 σ) (extS (L := L) t j) (fun σ x => extS_newAct a σ j x)
  have h1 := iso_of_induced (t := t) (s := s) (fixed (semi_newAct a)).subtype hs (iota a) fun w => by
    rw [one_apply, iota_tmul, one_smul]; rfl
  exact ⟨s, h1.symm⟩

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Step 3: the cocycle of this structure is the given one. -/
theorem cocycle_eq {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t)))
    {s : Str p q K W} (ι : L ⊗[K] W ≃ₗ[L] L ⊗[K] V) (hs : IsIso (extS t) (extS s) ι.symm)
    (hact : ∀ σ x, ι (natural W σ x) = newAct a σ (ι x)) : cocycle ι.symm hs = a := by
  refine Subtype.ext (funext fun σ => Subtype.ext (LinearEquiv.ext fun x => ?_))
  rw [cocycle_apply, LinearEquiv.symm_symm, hact, ι.apply_symm_apply, newAct_apply, nat_inv']

end Extension

/-! ### The claim -/

universe u v
variable {K : Type v} {L V : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
variable {J : Type*} {p q : J → ℕ}

variable (L) in
/-- A form of `V` that is split by `L`. -/
structure Form (t : Str p q K V) where
  W : Type u
  [group : AddCommGroup W]
  [module : Module K W]
  [finite : FiniteDimensional K W]
  s : Str p q K W
  split : ∃ φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W, IsIso (extS t) (extS s) φ

attribute [instance] Form.group Form.module Form.finite

/-- Isomorphism of forms over `K`. -/
instance formSetoid (t : Str p q K V) : Setoid (Form L t) where
  r W W' := ∃ g : W.W ≃ₗ[K] W'.W, IsIso W.s W'.s g
  iseqv :=
    { refl := fun W => ⟨_, IsIso.refl W.s⟩
      symm := fun ⟨g, h⟩ => ⟨g.symm, h.symm⟩
      trans := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g.trans g', h.trans h'⟩ }

/-- `V` itself as a form. -/
def self (t : Str p q K V) : Form L t := ⟨V, t, LinearEquiv.refl _ _, IsIso.refl _⟩

/-- The class of a form. -/
noncomputable def classOf (t : Str p q K V) :
    Quotient (formSetoid (L := L) t) → H1 (L ≃ₐ[K] L) (Aut (extS (L := L) t)) :=
  Quotient.lift (fun W => Quotient.mk _ (cocycle W.split.choose W.split.choose_spec))
    fun _ _ ⟨g, hg⟩ => Quotient.sound (same_class _ _ _ _ g hg)

omit [FiniteDimensional K V] in
theorem classOf_eq (t : Str p q K V) (W : Form L t) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W.W)
    (h : IsIso (extS t) (extS W.s) φ) : classOf t (Quotient.mk _ W) = Quotient.mk _ (cocycle φ h) :=
  Quotient.sound (same_class _ _ _ _ (LinearEquiv.refl _ _) (IsIso.refl _))

/-- The form given by a structure and an isomorphism. -/
def Form.of {t : Str p q K V} {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (s : Str p q K W) (h : ∃ φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W, IsIso (extS t) (extS s) φ) : Form L t :=
  Form.mk W s h

omit [FiniteDimensional K V] in
/-- Step 3: the class of a form that corresponds to the new action. -/
theorem classOf_iota {t : Str p q K V} (a : Cocycle (L ≃ₐ[K] L) (Aut (extS (L := L) t))) {W : Type u}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {s : Str p q K W}
    (ι : L ⊗[K] W ≃ₗ[L] L ⊗[K] V) (hs : IsIso (extS t) (extS s) ι.symm)
    (hact : ∀ σ x, ι (natural W σ x) = newAct a σ (ι x)) :
    ∃ x : Quotient (formSetoid (L := L) t), classOf t x = Quotient.mk _ a :=
  ⟨Quotient.mk (formSetoid t) (Form.of s (Exists.intro ι.symm hs)),
    (classOf_eq t (Form.of s (Exists.intro ι.symm hs)) ι.symm hs).trans
      (congrArg _ (cocycle_eq a ι hs hact))⟩

theorem classOf_surjective [FiniteDimensional K L] [IsGalois K L] (t : Str p q K V) :
    Function.Surjective (classOf (L := L) t) := fun c => by
  induction c using Quotient.inductionOn with
  | _ a =>
  have hfin : FiniteDimensional K (fixed (semi_newAct a)) := by
    let b := Basis.ofVectorSpace K (fixed (semi_newAct a))
    have := Module.Finite.finite_basis (basis (semi_newAct a) b)
    exact b.finiteDimensional_of_finite
  have key : ∀ s : Str p q K (fixed (semi_newAct a)), IsIso (extS t) (extS s) (iota a).symm →
      ∃ x : Quotient (formSetoid (L := L) t), classOf t x = Quotient.mk _ a := fun s hs =>
    classOf_iota (W := fixed (semi_newAct a)) (s := s) a (iota a) hs (iota_natural a)
  exact (exists_structure a).elim key

/-- `fld.descent.forms.proof`. The map that sends a form `W` with an isomorphism `φ : V_L → W_L` to
the class of `φ⁻¹σφσ⁻¹` is a bijection from the isomorphism classes of forms to `H¹(G, Aut V_L)`,
and `V` corresponds to the class of `1`. -/
theorem forms [FiniteDimensional K L] [IsGalois K L] (t : Str p q K V) :
    Function.Bijective (classOf (L := L) t) ∧
    (∀ (W : Form L t) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W.W) (h : IsIso (extS t) (extS W.s) φ),
      classOf t (Quotient.mk _ W) = Quotient.mk _ (cocycle φ h)) ∧
    (∀ (W : Form L t) (φ : L ⊗[K] V ≃ₗ[L] L ⊗[K] W.W) (h : IsIso (extS t) (extS W.s) φ) σ x,
      ((cocycle φ h).1 σ).1 x = φ.symm (natural W.W σ (φ (natural V σ⁻¹ x)))) ∧
    classOf (L := L) t (Quotient.mk _ (self t)) = Quotient.mk _ (trivialCocycle _ _) := by
  refine ⟨⟨fun x y => ?_, classOf_surjective t⟩, classOf_eq t, fun W φ h => cocycle_apply φ h, ?_⟩
  · induction x using Quotient.inductionOn with
    | _ W =>
    induction y using Quotient.inductionOn with
    | _ W' =>
    exact fun h => Quotient.sound (iso_of_class _ _ _ _ (Quotient.exact h))
  · rw [classOf_eq t (self t) (LinearEquiv.refl _ _) (IsIso.refl _)]
    refine congrArg _ (Subtype.ext (funext fun σ => Subtype.ext (LinearEquiv.ext fun x => ?_)))
    exact nat_inv' σ x

end Arche.Lessons.MissingAlgebra.Descent.Forms
