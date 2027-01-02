import Arche.Lessons.ExactSequences.Hom
import Arche.Lessons.Next.N9Extensions.Corner

/-! `mod.glue.fits.proof`: if the middle module of an exact sequence `0 → A → E → C → 0` is
isomorphic to `A ⊕ C`, and the maps from `C` can be counted, the sequence splits. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Fits

open Function Matrix Polynomial Module Corner
open Arche.Lessons.ExactSequences

section Count

variable {R : Type*} [Ring R] {A : Type*} [AddCommGroup A] [Module R A]
variable {E : Type*} [AddCommGroup E] [Module R E] {C : Type*} [AddCommGroup C] [Module R C]

/-- The maps to `E ≅ A ⊕ C` are the pairs of maps to `A` and to `C`. -/
def pairs (e : E ≃ₗ[R] A × C) : (C →ₗ[R] E) ≃+ (C →ₗ[R] A) × (C →ₗ[R] C) where
  toFun f := (LinearMap.fst R A C ∘ₗ e.toLinearMap ∘ₗ f, LinearMap.snd R A C ∘ₗ e.toLinearMap ∘ₗ f)
  invFun f := e.symm.toLinearMap ∘ₗ f.1.prod f.2
  left_inv f := LinearMap.ext fun x => e.symm_apply_eq.mpr rfl
  right_inv f := by
    refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    · change (e (e.symm (f.1 x, f.2 x))).1 = _; rw [e.apply_symm_apply]
    · change (e (e.symm (f.1 x, f.2 x))).2 = _; rw [e.apply_symm_apply]
  map_add' f g := by
    refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    · change (e (f x + g x)).1 = _; rw [map_add]; rfl
    · change (e (f x + g x)).2 = _; rw [map_add]; rfl

variable (i : A →ₗ[R] E) (p : E →ₗ[R] C)

/-- `f ↦ p f`, the map `g` of the prose. -/
def after : (C →ₗ[R] E) →+ (C →ₗ[R] C) where
  toFun f := p ∘ₗ f
  map_zero' := p.comp_zero
  map_add' f g := LinearMap.comp_add f g p

/-- `f ↦ i f`, as a map from `Hom(C,A)` to the kernel of `g`. -/
def toKernel (hi : Injective i) (ex : Exact i p) : (C →ₗ[R] A) →+ (after p : (C →ₗ[R] E) →+ _).ker where
  toFun f := ⟨i ∘ₗ f, (((Hom.homExact (M := C) i p ex).1 hi).2 _).mpr ⟨f, rfl⟩⟩
  map_zero' := Subtype.ext i.comp_zero
  map_add' f g := Subtype.ext (LinearMap.comp_add f g i)

/-- `Hom(C,A)` is the kernel of `g`, since `0 → Hom(C,A) → Hom(C,E) → Hom(C,C)` is exact. -/
def kernel (hi : Injective i) (ex : Exact i p) :
    (C →ₗ[R] A) ≃+ (after p : (C →ₗ[R] E) →+ _).ker :=
  .ofBijective (toKernel i p hi ex)
    ⟨fun f g h => ((Hom.homExact (M := C) i p ex).1 hi).1 (congrArg Subtype.val h), by
      rintro ⟨f, hf⟩
      obtain ⟨u, hu⟩ := (((Hom.homExact (M := C) i p ex).1 hi).2 f).mp hf
      exact ⟨u, Subtype.ext hu⟩⟩

/-- A lift of the identity is a section. -/
theorem section_of_surjective (h : Surjective (after p)) : ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c := by
  obtain ⟨s, hs⟩ := h LinearMap.id
  exact ⟨s, fun c => DFunLike.congr_fun hs c⟩

/-- Step 1 for finite groups of maps. -/
theorem splits_finite (hi : Injective i) (ex : Exact i p) (e : E ≃ₗ[R] A × C)
    [Finite (C →ₗ[R] A)] [Finite (C →ₗ[R] C)] : ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c := by
  apply section_of_surjective
  have : Finite (C →ₗ[R] E) := .of_equiv _ (pairs e).symm.toEquiv
  have h₁ : Nat.card (C →ₗ[R] E) = Nat.card (C →ₗ[R] A) * Nat.card (C →ₗ[R] C) := by
    rw [Nat.card_congr (pairs e).toEquiv, Nat.card_prod]
  have h₂ : Nat.card (C →ₗ[R] E) = Nat.card (after p).range * Nat.card (C →ₗ[R] A) := by
    rw [Nat.card_congr (kernel i p hi ex).toEquiv,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (after p)).toEquiv]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have h₃ : Nat.card (after p).range = Nat.card (C →ₗ[R] C) :=
    Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C →ₗ[R] A)) (by rw [← h₂, h₁, mul_comm])
  exact AddMonoidHom.range_eq_top.mp (AddSubgroup.eq_top_of_card_eq _ h₃)

/-- Step 1 for spaces of maps of finite dimension. -/
theorem splits_dimension {F : Type*} [Field F] [Algebra F R] [Module F A] [IsScalarTower F R A]
    [Module F E] [IsScalarTower F R E] [Module F C] [IsScalarTower F R C] (hi : Injective i)
    (ex : Exact i p) (e : E ≃ₗ[R] A × C) [Module.Finite F (C →ₗ[R] A)]
    [Module.Finite F (C →ₗ[R] C)] : ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c := by
  apply section_of_surjective
  let g : (C →ₗ[R] E) →ₗ[F] (C →ₗ[R] C) :=
    { after p with
      map_smul' := fun c f => LinearMap.ext fun x => by
        change p (c • f x) = c • p (f x)
        rw [← algebraMap_smul R c (f x), map_smul, algebraMap_smul] }
  let e₁ : (C →ₗ[R] E) ≃ₗ[F] (C →ₗ[R] A) × (C →ₗ[R] C) :=
    { pairs e with
      map_smul' := fun c f => by
        have h (x : C) : e (c • f x) = c • e (f x) := by
          rw [← algebraMap_smul R c (f x), map_smul, algebraMap_smul]
        exact Prod.ext (LinearMap.ext fun x => congrArg Prod.fst (h x))
          (LinearMap.ext fun x => congrArg Prod.snd (h x)) }
  let e₂ : (C →ₗ[R] A) ≃ₗ[F] LinearMap.ker g :=
    { kernel i p hi ex with
      map_smul' := fun c f => Subtype.ext (LinearMap.ext fun x => by
        change i (c • f x) = c • i (f x)
        rw [← algebraMap_smul R c (f x), map_smul, algebraMap_smul]) }
  have : Module.Finite F (C →ₗ[R] E) := .equiv e₁.symm
  have h₁ := e₁.finrank_eq
  rw [finrank_prod] at h₁
  have h₂ := g.finrank_range_add_finrank_ker
  rw [← e₂.finrank_eq] at h₂
  have h₃ : LinearMap.range g = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  exact LinearMap.range_eq_top.mp h₃

end Count

/-! ### Step 2 -/

variable {K : Type*} [Field K] {m n : ℕ}
  (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)

/-- The maps between two modules of finite dimension form a space of finite dimension. -/
theorem maps_finite {M N : Type*} [AddCommGroup M] [Module K[X] M] [Module K M]
    [IsScalarTower K K[X] M] [AddCommGroup N] [Module K[X] N] [Module K N] [IsScalarTower K K[X] N]
    [Module.Finite K M] [Module.Finite K N] : Module.Finite K (M →ₗ[K[X]] N) :=
  .of_injective (LinearMap.restrictScalarsₗ K K[X] M N K) (LinearMap.restrictScalars_injective K)

/-- The module with the corner `0` is the direct sum. -/
def directSum : Mod (block A B 0) ≃ₗ[K[X]] Mod A × Mod B :=
  .ofAEval _ (join.symm.trans ((Corner.vec A).prodCongr (Corner.vec B))) fun v => by
    obtain ⟨⟨a, c⟩, rfl⟩ := join.surjective v
    change ((Corner.vec A).prodCongr (Corner.vec B)) (join.symm (block A B 0 *ᵥ join (a, c))) =
      (X : K[X]) • ((Corner.vec A).prodCongr (Corner.vec B)) (join.symm (join (a, c)))
    rw [block_join, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, zero_mulVec,
      add_zero]
    exact (Prod.ext (t_smul A a) (t_smul B c)).symm

/-- Similar matrices give isomorphic modules. -/
def similar {ι : Type} [Fintype ι] [DecidableEq ι] {M N S T : Matrix ι ι K} (h₁ : S * T = 1)
    (h₂ : T * S = 1) (h : S * M = N * S) : Mod M ≃ₗ[K[X]] Mod N :=
  .ofAEval _ ((toLin'OfInv h₂ h₁).trans (Corner.vec N)) fun v => by
    change Corner.vec N (S *ᵥ (M *ᵥ v)) = (X : K[X]) • Corner.vec N (S *ᵥ v)
    rw [t_smul, mulVec_mulVec, h, mulVec_mulVec]

/-- Step 2. -/
theorem roth (Z : Matrix (Fin m) (Fin n) K)
    (h : ∃ S T : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K, S * T = 1 ∧ T * S = 1 ∧
      S * fromBlocks A Z 0 B * T = fromBlocks A 0 0 B) :
    ∃ Y : Matrix (Fin m) (Fin n) K, Z = A * Y - Y * B := by
  obtain ⟨S, T, h₁, h₂, h⟩ := h
  have e : Mod (block A B Z) ≃ₗ[K[X]] Mod A × Mod B :=
    (similar h₁ h₂ (by
      change S * fromBlocks A Z 0 B = fromBlocks A 0 0 B * S
      rw [← h, Matrix.mul_assoc, h₂, Matrix.mul_one])).trans (directSum A B)
  have : Module.Finite K (Mod B →ₗ[K[X]] Mod A) :=
    have : Module.Finite K (Mod A) := .equiv (Corner.vec A)
    have : Module.Finite K (Mod B) := .equiv (Corner.vec B)
    maps_finite
  have : Module.Finite K (Mod B →ₗ[K[X]] Mod B) :=
    have : Module.Finite K (Mod B) := .equiv (Corner.vec B)
    maps_finite
  obtain ⟨s, hs⟩ := splits_dimension (F := K) (incl A B Z) (proj A B Z) (ext A B Z).inj
    (ext A B Z).exact e
  -- So `E_Z` is equivalent to `E_0`, by `(a, c) ↦ a + s c`.
  let f : Mod (block A B 0) →ₗ[K[X]] Mod (block A B Z) :=
    (incl A B Z).coprod s ∘ₗ (directSum A B).toLinearMap
  have hf (a c) : f (pt A B 0 a c) = incl A B Z (Corner.vec A a) + s (Corner.vec B c) := by
    change (incl A B Z).coprod s (((Corner.vec A).prodCongr (Corner.vec B)) (join.symm (join (a, c)))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have l (a) : f (incl A B 0 a) = incl A B Z a := by
    obtain ⟨a, rfl⟩ := (Corner.vec A).surjective a
    rw [incl_vec, hf, map_zero, map_zero, add_zero]
  have r (z) : proj A B Z (f z) = proj A B 0 z := by
    obtain ⟨a, c, rfl⟩ := exists_pt A B z
    rw [hf, map_add, hs, proj_pt, incl_vec, proj_pt, map_zero, zero_add]
  have eq : (ext A B 0).Equivalent (ext A B Z) :=
    ⟨.ofBijective f (bijective (ext A B 0).exact (ext A B 0).surj (ext A B Z).inj
      (ext A B Z).exact f l r), l, r⟩
  obtain ⟨Y, hY⟩ := (equivalent_iff A B 0 Z).mp eq
  refine ⟨-Y, ?_⟩
  rw [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← hY, zero_sub,
    neg_neg]

/-- `mod.glue.fits.proof`. Let `0 → A → E → C → 0` be an exact sequence of modules over a ring `R`
with `E ≅ A ⊕ C`. The sequence splits (a) if `Hom(C,A)` and `Hom(C,C)` are finite, and (b) if `R` is
an algebra over a field `F` and the two have finite dimension over `F`. In particular, if the block
matrices with the corners `X` and `0` are similar, then `X = AY - YB` for some `Y`. -/
theorem fits :
    (∀ {R A E C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E]
      [AddCommGroup C] [Module R C] (i : A →ₗ[R] E) (p : E →ₗ[R] C),
      Injective i → Exact i p → Surjective p → Nonempty (E ≃ₗ[R] A × C) →
      (Finite (C →ₗ[R] A) → Finite (C →ₗ[R] C) → ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c) ∧
      ∀ (F : Type*) [Field F] [Algebra F R] [Module F A] [IsScalarTower F R A] [Module F C]
        [IsScalarTower F R C], Module.Finite F (C →ₗ[R] A) → Module.Finite F (C →ₗ[R] C) →
        ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c) ∧
    ∀ {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
      (B : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin m) (Fin n) K),
      (∃ S T : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K, S * T = 1 ∧ T * S = 1 ∧
        S * fromBlocks A X 0 B * T = fromBlocks A 0 0 B) →
      ∃ Y : Matrix (Fin m) (Fin n) K, X = A * Y - Y * B := by
  refine ⟨fun {R A E C} _ _ _ _ _ _ _ i p hi ex _ ⟨e⟩ => ⟨fun _ _ => splits_finite i p hi ex e,
    fun F _ _ _ _ _ _ _ _ => ?_⟩, fun A B X => roth A B X⟩
  let _ : Module F E := Module.compHom E (algebraMap F R)
  have : IsScalarTower F R E := .of_algebraMap_smul fun _ _ => rfl
  exact splits_dimension (F := F) i p hi ex e

end Arche.Lessons.Next.N9Extensions.Fits
