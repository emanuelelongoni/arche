import Arche.Lessons.MissingAlgebra.Descent.SplitAlgebras
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The Galois correspondence by split algebras: a field between `K` and `L` is a quotient of the
group as a set with an action. -/

open scoped TensorProduct
open Module

namespace Arche.Lessons.MissingAlgebra.Descent.Correspondence

open SplitAlgebras

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ### Step 1 -/

variable (K L) in
/-- Step 1: `f ↦ f(1)` is an isomorphism `A(G) ≅ L`. -/
noncomputable def atOne : Fun K L (L ≃ₐ[K] L) ≃ₐ[K] L :=
  AlgEquiv.ofBijective ((Pi.evalAlgHom K (fun _ => L) 1).comp (Fun K L (L ≃ₐ[K] L)).val) (by
    have key : ∀ (f : Fun K L (L ≃ₐ[K] L)) σ, f.1 σ = σ (f.1 1) := fun f σ => by
      rw [← fun_prop, smul_eq_mul, mul_one]
    constructor
    · intro f g h
      exact Subtype.ext (funext fun σ => by rw [key f, key g]; exact congrArg σ h)
    · exact fun a => ⟨⟨fun σ => σ a, fun _ _ => rfl⟩, rfl⟩)

theorem atOne_apply (f : Fun K L (L ≃ₐ[K] L)) (σ : L ≃ₐ[K] L) : f.1 σ = σ (atOne K L f) := by
  change _ = σ (f.1 1)
  rw [← fun_prop, smul_eq_mul, mul_one]

theorem split_congr {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B)
    (h : Split K L A) : Split K L B := by
  obtain ⟨q⟩ := h
  exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl e.symm).trans
    (q.trans (AlgEquiv.piCongrLeft' L (fun _ => L) (finCongr e.toLinearEquiv.finrank_eq)))⟩

variable (K L) in
/-- The element `σ` of the group as a point of `X(L)`. -/
def pt (σ : L ≃ₐ[K] L) : Pts K L L := (σ : L →ₐ[K] L)

theorem pt_apply (σ : L ≃ₐ[K] L) (a : L) : pt K L σ a = σ a := rfl
theorem pt_mul (σ τ : L ≃ₐ[K] L) : pt K L (σ * τ) = σ • pt K L τ := rfl

variable [FiniteDimensional K L] [IsGalois K L]

variable (K L) in
/-- Step 1: `L` is split by `L`. -/
theorem split_self : Split K L L := split_congr (atOne K L) (split_fun K L _)

variable (K L) in
/-- Step 1: `X(L) = G`. -/
theorem pt_bijective : Function.Bijective (pt K L) := by
  constructor
  · exact fun σ τ h => AlgEquiv.ext fun a => DFunLike.congr_fun h a
  · intro x
    obtain ⟨σ, hσ⟩ := (point_bijective K L (L ≃ₐ[K] L)).2
      (AlgHom.comp (x : L →ₐ[K] L) (atOne K L).toAlgHom)
    refine ⟨σ, pts_ext fun a => ?_⟩
    obtain ⟨f, rfl⟩ := (atOne K L).surjective a
    rw [pt_apply, ← atOne_apply, ← point_apply, hσ]; rfl

/-! ### Step 2 -/

section
omit [FiniteDimensional K L] [IsGalois K L]

/-- Two points are equivalent if all functions in `B` agree on them. -/
def same {X : Type*} (B : Subalgebra L (X → L)) : Setoid X where
  r i j := ∀ b ∈ B, b i = b j
  iseqv := ⟨fun _ _ _ => rfl, fun h b hb => (h b hb).symm, fun h h' b hb => (h b hb).trans (h' b hb)⟩

/-- Step 2: a subalgebra of `L^X` consists of all functions that are constant on the classes. -/
theorem mem_iff_constant {X : Type*} [Finite X] (B : Subalgebra L (X → L)) (f : X → L) :
    f ∈ B ↔ ∀ i j, same B i j → f i = f j := by
  classical
  cases nonempty_fintype X
  refine ⟨fun hf i j h => h f hf, fun hf => ?_⟩
  -- A function that is `1` at `i` and `0` at `j`.
  have h1 : ∀ i j, ∃ g ∈ B, g i = 1 ∧ (¬ same B i j → g j = 0) := by
    intro i j
    by_cases hij : same B i j
    · exact ⟨1, B.one_mem, rfl, fun h => absurd hij h⟩
    · have : ∃ b ∈ B, b i ≠ b j := by
        by_contra hc
        push Not at hc
        exact hij hc
      obtain ⟨b, hb, hne⟩ := this
      refine ⟨(b i - b j)⁻¹ • (b - algebraMap L (X → L) (b j)),
        B.smul_mem (B.sub_mem hb (B.algebraMap_mem _)) _, ?_, fun _ => ?_⟩
      · simp [sub_ne_zero.2 hne]
      · simp
  choose g hg hg1 hg0 using h1
  -- The product is `1` on the class of `i` and `0` on the other classes.
  let e : X → X → L := fun i => ∏ j, g i j
  have he : ∀ i, e i ∈ B := fun i => B.prod_mem fun j _ => hg i j
  have he1 : ∀ i j, same B i j → e i j = 1 := fun i j h => by
    rw [← h _ (he i)]
    simp only [e, Finset.prod_apply, hg1, Finset.prod_const_one]
  have he0 : ∀ i j, ¬ same B i j → e i j = 0 := fun i j h => by
    simp only [e, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hg0 i j h)
  have hsum : f = ∑ c : Quotient (same B), f c.out • e c.out := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (Quotient.mk (same B) x)]
    · have hx : same B (Quotient.mk (same B) x).out x := Quotient.mk_out x
      rw [Pi.smul_apply, he1 _ _ hx, smul_eq_mul, mul_one]
      exact (hf _ _ hx).symm
    · intro c _ hc
      rw [Pi.smul_apply, he0, smul_zero]
      intro h
      exact hc (by rw [← Quotient.out_eq c]; exact Quotient.sound h)
    · simp
  rw [hsum]
  exact B.sum_mem fun c _ => B.smul_mem (he _) _

/-- Step 2: so `B ≅ L^r`. -/
noncomputable def classesEquiv {X : Type*} [Finite X] (B : Subalgebra L (X → L)) :
    (Quotient (same B) → L) ≃ₐ[L] B :=
  AlgEquiv.ofBijective
    { toFun := fun f => ⟨fun x => f (Quotient.mk _ x),
        (mem_iff_constant B _).2 fun _ _ h => congrArg f (Quotient.sound h)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    ⟨fun f g h => funext fun c => by
        induction c using Quotient.inductionOn with
        | _ x => exact congrFun (congrArg Subtype.val h) x,
      fun b => ⟨Quotient.lift b.1 fun i j h => h b.1 b.2, rfl⟩⟩

end

/-- Step 2: every subring between `K` and `L` is split by `L`. -/
theorem split_sub (M : Subalgebra K L) : Split K L M := by
  obtain ⟨q⟩ := split_self K L
  let φ : L ⊗[K] M →ₐ[L] (Fin (finrank K L) → L) :=
    q.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) M.val)
  have hφ : Function.Injective φ :=
    q.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := L) M.val.toLinearMap
      Subtype.val_injective)
  let e : L ⊗[K] M ≃ₐ[L] (Quotient (same φ.range) → L) :=
    (AlgEquiv.ofInjective φ hφ).trans (classesEquiv φ.range).symm
  have hcard : Nat.card (Quotient (same φ.range)) = finrank K M := by
    cases nonempty_fintype (Quotient (same φ.range))
    rw [Nat.card_eq_fintype_card, ← finrank_fintype_fun_eq_card L, ← e.toLinearEquiv.finrank_eq,
      finrank_baseChange]
  exact ⟨e.trans (AlgEquiv.piCongrLeft' L (fun _ => L)
    ((Finite.equivFin _).trans (finCongr hcard)))⟩

/-! ### Step 3 -/

/-- Preserved by multiplication from the left. -/
def Inv (r : Setoid (L ≃ₐ[K] L)) : Prop := ∀ ρ σ τ, r σ τ → r (ρ * σ) (ρ * τ)

omit [FiniteDimensional K L] [IsGalois K L] in
variable (L) in
/-- The surjection `G → X(M)`, `σ ↦ σ|_M`. -/
def res (M : Subalgebra K L) (σ : L ≃ₐ[K] L) : Pts K L M := pull L M.val (pt K L σ)

omit [FiniteDimensional K L] [IsGalois K L] in
theorem res_apply (M : Subalgebra K L) (σ : L ≃ₐ[K] L) (a : M) : res L M σ a = σ a := rfl

/-- Step 3: the restriction is surjective, because the inclusion is injective. -/
theorem res_surjective (M : Subalgebra K L) : Function.Surjective (res L M) :=
  ((pull_surjective (split_sub M) (split_self K L) M.val).1 Subtype.val_injective).comp
    (pt_bijective K L).2

/-- The classes of the map `G → X(M)`. -/
def rel (M : Subalgebra K L) : Setoid (L ≃ₐ[K] L) := Setoid.ker (res L M)

omit [FiniteDimensional K L] [IsGalois K L] in
theorem rel_iff (M : Subalgebra K L) (σ τ : L ≃ₐ[K] L) : rel M σ τ ↔ ∀ a ∈ M, σ a = τ a :=
  ⟨fun h a ha => DFunLike.congr_fun (show res L M σ = res L M τ from h) (⟨a, ha⟩ : M),
    fun h => pts_ext fun a => h a a.2⟩

omit [FiniteDimensional K L] [IsGalois K L] in
theorem rel_inv (M : Subalgebra K L) : Inv (rel M) := fun ρ σ τ h => by
  rw [rel_iff] at h ⊢
  exact fun a ha => congrArg ρ (h a ha)

/-- The action on the set of classes. -/
@[reducible] def actClasses {r : Setoid (L ≃ₐ[K] L)} (hr : Inv r) :
    MulAction (L ≃ₐ[K] L) (Quotient r) where
  smul ρ := Quotient.map (ρ * ·) fun σ τ h => hr ρ σ τ h
  one_smul c := by
    induction c using Quotient.inductionOn with
    | _ σ => exact congrArg (Quotient.mk r) (one_mul σ)
  mul_smul ρ ρ' c := by
    induction c using Quotient.inductionOn with
    | _ σ => exact congrArg (Quotient.mk r) (mul_assoc ρ ρ' σ)

/-- The subring for a relation: the values `f(1)` of the functions `f ∈ A(G)` that are constant on the
classes. For `f(σ) = σ(a)` this says `σ(a) = τ(a)` for equivalent `σ, τ`. -/
def sub (r : Setoid (L ≃ₐ[K] L)) : Subalgebra K L where
  carrier := {a | ∀ σ τ, r σ τ → σ a = τ a}
  mul_mem' ha hb σ τ h := by rw [map_mul, map_mul, ha σ τ h, hb σ τ h]
  add_mem' ha hb σ τ h := by rw [map_add, map_add, ha σ τ h, hb σ τ h]
  algebraMap_mem' c σ τ _ := by rw [σ.commutes, τ.commutes]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- This is the image of the injective homomorphism `A(G/r) → A(G) ≅ L`. -/
theorem mem_sub_iff {r : Setoid (L ≃ₐ[K] L)} (hr : Inv r) (a : L) :
    letI := actClasses hr
    a ∈ sub r ↔ ∃ f : Fun K L (Quotient r), f.1 (Quotient.mk r 1) = a := by
  let _ := actClasses hr
  constructor
  · intro ha
    exact ⟨⟨Quotient.lift (fun σ => σ a) fun σ τ h => ha σ τ h, fun ρ c => by
      induction c using Quotient.inductionOn with
      | _ σ => rfl⟩, rfl⟩
  · rintro ⟨f, rfl⟩ σ τ h
    have key : ∀ ρ : L ≃ₐ[K] L, ρ (f.1 (Quotient.mk r 1)) = f.1 (Quotient.mk r ρ) := fun ρ => by
      rw [← fun_prop]
      exact congrArg (fun ρ => f.1 (Quotient.mk r ρ)) (mul_one ρ)
    rw [key, key, Quotient.sound h]

/-- Step 3: from a subring to its relation and back. -/
theorem sub_rel (M : Subalgebra K L) : sub (rel M) = M := by
  refine le_antisymm (fun a ha => ?_) fun a ha σ τ h => (rel_iff M σ τ).1 h a ha
  -- `σ|_M ↦ σ(a)` is a function on `X(M)` that commutes with the group.
  choose s hs using res_surjective M
  have hval : ∀ σ, (s (res L M σ)) a = σ a := fun σ => ha _ _ (hs (res L M σ))
  let f : Fun K L (Pts K L M) := ⟨fun x => s x a, fun ρ x => by
    obtain ⟨σ, rfl⟩ := res_surjective M x
    change s (res L M (ρ * σ)) a = ρ (s (res L M σ) a)
    rw [hval, hval]; rfl⟩
  obtain ⟨m, hm⟩ := (toFun_bijective (split_sub M)).2 f
  have h1 : (toFun K L M m).1 (res L M 1) = f.1 (res L M 1) := by rw [hm]
  have h2 : (m : L) = a := h1.trans (hval 1)
  exact h2 ▸ m.2

/-- Step 3: from a relation to its subring and back. -/
theorem rel_sub {r : Setoid (L ≃ₐ[K] L)} (hr : Inv r) : rel (sub r) = r := by
  let _ := actClasses hr
  refine Setoid.ext fun σ τ => ?_
  rw [rel_iff]
  refine ⟨fun h => ?_, fun h a ha => ha σ τ h⟩
  have key : ∀ (f : Fun K L (Quotient r)) (ρ : L ≃ₐ[K] L),
      ρ (f.1 (Quotient.mk r 1)) = f.1 (Quotient.mk r ρ) := fun f ρ => by
    rw [← fun_prop]
    exact congrArg (fun ρ => f.1 (Quotient.mk r ρ)) (mul_one ρ)
  -- Different points of `G/r` are different homomorphisms.
  exact Quotient.exact ((point_bijective K L (Quotient r)).1 (pts_ext fun f => by
    rw [point_apply, point_apply]
    exact (key f σ).symm.trans ((h _ ((mem_sub_iff hr _).2 ⟨f, rfl⟩)).trans (key f τ))))

/-- Step 3: `X(M)` has one orbit, so the subring is a field. -/
theorem sub_isField (M : Subalgebra K L) : IsField M := by
  refine (AlgEquiv.ofBijective _ (toFun_bijective (split_sub M))).toMulEquiv.isField_congr.2
    (fun_isField.2 ⟨⟨res L M 1⟩, ⟨fun x y => ?_⟩⟩)
  obtain ⟨σ, rfl⟩ := res_surjective M x
  obtain ⟨τ, rfl⟩ := res_surjective M y
  exact ⟨τ * σ⁻¹, pts_ext fun a => by
    change (τ * σ⁻¹ * σ) (a : L) = τ a
    rw [inv_mul_cancel_right]⟩

/-! ### Step 4 -/

section
omit [FiniteDimensional K L] [IsGalois K L]

/-- The class of `1`. -/
def classOne {r : Setoid (L ≃ₐ[K] L)} (hr : Inv r) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | r 1 σ}
  one_mem' := r.refl 1
  mul_mem' {σ τ} hσ hτ := r.trans hσ (by simpa using hr σ 1 τ hτ)
  inv_mem' {σ} hσ := r.symm (by simpa using hr σ⁻¹ 1 σ hσ)

/-- Step 4: the class of `σ` is the coset `σH`. -/
theorem rel_iff_coset {r : Setoid (L ≃ₐ[K] L)} (hr : Inv r) (σ τ : L ≃ₐ[K] L) :
    r σ τ ↔ σ⁻¹ * τ ∈ classOne hr := by
  constructor
  · intro h
    have := hr σ⁻¹ σ τ h
    rwa [inv_mul_cancel] at this
  · intro h
    have := hr σ 1 (σ⁻¹ * τ) h
    rwa [mul_one, mul_inv_cancel_left] at this

/-- Step 4: the cosets of a subgroup are preserved. -/
theorem coset_inv (H : Subgroup (L ≃ₐ[K] L)) : Inv (QuotientGroup.leftRel H) := fun ρ σ τ h => by
  rw [QuotientGroup.leftRel_apply] at h ⊢
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem classOne_coset (H : Subgroup (L ≃ₐ[K] L)) : classOne (coset_inv H) = H := by
  ext σ
  change QuotientGroup.leftRel H 1 σ ↔ _
  rw [QuotientGroup.leftRel_apply, inv_one, one_mul]

theorem coset_classOne {r : Setoid (L ≃ₐ[K] L)} (hr : Inv r) :
    QuotientGroup.leftRel (classOne hr) = r :=
  Setoid.ext fun σ τ => by rw [QuotientGroup.leftRel_apply, rel_iff_coset hr]

/-! ### Step 5 -/

/-- The subgroup `Aut(L/M)` is the class of `1` for `M`. -/
theorem mem_classOne_rel (M : IntermediateField K L) (σ : L ≃ₐ[K] L) :
    σ ∈ classOne (rel_inv M.toSubalgebra) ↔ σ ∈ M.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  change rel M.toSubalgebra 1 σ ↔ _
  rw [rel_iff]
  exact ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩

/-- The field `L^H` belongs to the cosets of `H`. -/
theorem mem_sub_coset (H : Subgroup (L ≃ₐ[K] L)) (a : L) :
    a ∈ sub (QuotientGroup.leftRel H) ↔ a ∈ IntermediateField.fixedField H := by
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h τ hτ
    exact (h 1 τ (by rw [QuotientGroup.leftRel_apply]; simpa using hτ)).symm
  · intro h σ τ hστ
    rw [QuotientGroup.leftRel_apply] at hστ
    have := congrArg σ (h _ hστ)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    exact this.symm

theorem sub_coset (H : Subgroup (L ≃ₐ[K] L)) :
    sub (QuotientGroup.leftRel H) = (IntermediateField.fixedField H).toSubalgebra :=
  SetLike.ext fun a => mem_sub_coset H a

end

theorem fixing_fixed (H : Subgroup (L ≃ₐ[K] L)) :
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  ext σ
  rw [← mem_classOne_rel]
  change rel _ 1 σ ↔ _
  rw [← sub_coset, rel_sub (coset_inv H), QuotientGroup.leftRel_apply, inv_one, one_mul]

theorem fixed_fixing (M : IntermediateField K L) :
    IntermediateField.fixedField M.fixingSubgroup = M := by
  have h : classOne (rel_inv M.toSubalgebra) = M.fixingSubgroup :=
    Subgroup.ext (mem_classOne_rel M)
  apply IntermediateField.toSubalgebra_injective
  rw [← sub_coset, ← h, coset_classOne, sub_rel]

/-- `[M : K] = |X(M)| = |G/H|`. -/
theorem degree_below (H : Subgroup (L ≃ₐ[K] L)) :
    finrank K (IntermediateField.fixedField H) = H.index := by
  have h1 := (card_points (split_sub (IntermediateField.fixedField H).toSubalgebra)).2
  have h2 : Nat.card (Pts K L (IntermediateField.fixedField H).toSubalgebra) =
      Nat.card (Quotient (QuotientGroup.leftRel H)) := by
    have hker : rel (IntermediateField.fixedField H).toSubalgebra = QuotientGroup.leftRel H := by
      rw [← sub_coset, rel_sub (coset_inv H)]
    rw [← hker]
    exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (res_surjective _))).symm
  rw [Subgroup.index_eq_card]
  exact h1.symm.trans h2

/-- `[L : M] = |H|`. -/
theorem degree_above (H : Subgroup (L ≃ₐ[K] L)) :
    finrank (IntermediateField.fixedField H) L = Nat.card H := by
  have h1 : Nat.card (L ≃ₐ[K] L) = finrank K L :=
    (Nat.card_congr (Equiv.ofBijective _ (pt_bijective K L))).trans (card_points (split_self K L)).2
  have h2 := finrank_mul_finrank K (IntermediateField.fixedField H) L
  rw [degree_below, ← h1, ← H.index_mul_card] at h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) h2

/-- `L/L^H` is Galois: the elements that are fixed by all its automorphisms are those of `L^H`. -/
theorem galois_above (H : Subgroup (L ≃ₐ[K] L)) : IsGalois (IntermediateField.fixedField H) L := by
  refine IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.2 fun a ha => ?_)
  rw [IntermediateField.mem_fixedField_iff] at ha
  refine IntermediateField.mem_bot.2 ⟨⟨a, (IntermediateField.mem_fixedField_iff H a).2 fun σ hσ => ?_⟩, rfl⟩
  exact ha (IntermediateField.fixingSubgroupEquiv _ ⟨σ, (fixing_fixed H).symm ▸ hσ⟩) trivial

/-- `fld.galois.correspondence.proof-by-split-algebras`. The two maps are inverse to each other and
reverse inclusions, `L/L^H` is Galois with the group `H`, and the degrees. -/
theorem correspondence :
    (∀ H : Subgroup (L ≃ₐ[K] L), (IntermediateField.fixedField H).fixingSubgroup = H) ∧
    (∀ M : IntermediateField K L, IntermediateField.fixedField M.fixingSubgroup = M) ∧
    (∀ H H' : Subgroup (L ≃ₐ[K] L), H ≤ H' →
      IntermediateField.fixedField H' ≤ IntermediateField.fixedField H) ∧
    (∀ M M' : IntermediateField K L, M ≤ M' → M'.fixingSubgroup ≤ M.fixingSubgroup) ∧
    ∀ H : Subgroup (L ≃ₐ[K] L), IsGalois (IntermediateField.fixedField H) L ∧
      Nonempty (H ≃* (L ≃ₐ[IntermediateField.fixedField H] L)) ∧
      finrank (IntermediateField.fixedField H) L = Nat.card H ∧
      finrank K (IntermediateField.fixedField H) = H.index := by
  refine ⟨fixing_fixed, fixed_fixing, fun H H' h a ha => ?_, fun M M' h σ hσ => ?_,
    fun H => ⟨galois_above H, ⟨(MulEquiv.subgroupCongr (fixing_fixed H).symm).trans
      (IntermediateField.fixingSubgroupEquiv _)⟩, degree_above H, degree_below H⟩⟩
  · rw [IntermediateField.mem_fixedField_iff] at ha ⊢
    exact fun σ hσ => ha σ (h hσ)
  · rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    exact fun a ha => hσ a (h ha)

/-- The companion for subrings: every subring between `K` and `L` is split and a field, and the
subrings correspond to the relations on `G` that are preserved by multiplication from the left. -/
theorem subrings :
    (∀ M : Subalgebra K L, Split K L M ∧ IsField M ∧ Inv (rel M) ∧ sub (rel M) = M) ∧
    ∀ r : Setoid (L ≃ₐ[K] L), Inv r → rel (sub r) = r :=
  ⟨fun M => ⟨split_sub M, sub_isField M, rel_inv M, sub_rel M⟩, fun _ hr => rel_sub hr⟩

end Arche.Lessons.MissingAlgebra.Descent.Correspondence
