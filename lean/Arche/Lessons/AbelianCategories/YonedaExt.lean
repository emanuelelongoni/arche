import Arche.Lessons.AbelianCategories.Five
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Extensions and morphisms into a quotient

Certificate for `cat.abelian.yoneda-ext.proof`. An extension is a structure with a middle term and
two morphisms; the Baer sum is the cokernel written in the atom. Mathlib's `Ext` groups are not used.
-/

open CategoryTheory CategoryTheory.Limits ZeroObject
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.Elements

universe v u

namespace Arche.Lessons.AbelianCategories.YonedaExt

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The sequence `0 → A → E → D → 0` is exact. -/
structure IsExtension {A E D : C} (i : A ⟶ E) (p : E ⟶ D) : Prop where
  mono : Mono i
  epi : Epi p
  exact : ExactAt i p

/-- An extension of `D` by `A`. -/
structure Extension (A D : C) where
  E : C
  i : A ⟶ E
  p : E ⟶ D
  isExt : IsExtension i p

variable {A D : C}

instance (X : Extension A D) : Mono X.i := X.isExt.mono
instance (X : Extension A D) : Epi X.p := X.isExt.epi

@[reassoc (attr := simp)] lemma Extension.w (X : Extension A D) : X.i ≫ X.p = 0 := X.isExt.exact.1

/-- Equivalence of extensions. -/
def Equivalent (X Y : Extension A D) : Prop :=
  ∃ φ : X.E ⟶ Y.E, X.i ≫ φ = Y.i ∧ φ ≫ Y.p = X.p

/-! ### Step 1 -/

lemma isIso_of_morphism (X Y : Extension A D) (φ : X.E ⟶ Y.E) (h₁ : X.i ≫ φ = Y.i)
    (h₂ : φ ≫ Y.p = X.p) : IsIso φ := by
  have hl : ∀ Z : Extension A D, ExactAt (0 : (0 : C) ⟶ A) Z.i := fun Z =>
    (exactAt_iff_elements _ _).2 ⟨zero_comp, fun T b hb =>
      ⟨T, 𝟙 T, 0, inferInstance, by rw [zero_of_comp_mono Z.i hb, comp_zero, comp_zero]⟩⟩
  have hr : ∀ Z : Extension A D, ExactAt Z.p (0 : D ⟶ (0 : C)) := fun Z =>
    (exactAt_iff_elements _ _).2 ⟨comp_zero, fun T b _ => exists_lift_of_epi Z.p b⟩
  exact (Five.five (0 : (0 : C) ⟶ A) X.i X.p (0 : D ⟶ (0 : C)) (0 : (0 : C) ⟶ A) Y.i Y.p
    (0 : D ⟶ (0 : C)) (𝟙 _) (𝟙 A) φ (𝟙 D) (𝟙 _) (by simp) (by simp [h₁]) (by simp [h₂]) (by simp)
    (hl X) X.isExt.exact (hr X) (hl Y) Y.isExt.exact (hr Y)).2.2
    inferInstance inferInstance inferInstance inferInstance

lemma equivalence_equivalent : Equivalence (Equivalent (A := A) (D := D)) where
  refl X := ⟨𝟙 _, by simp, by simp⟩
  symm := by
    rintro X Y ⟨φ, h₁, h₂⟩
    have := isIso_of_morphism X Y φ h₁ h₂
    exact ⟨inv φ, by simp [← h₁], by simp [← h₂]⟩
  trans := by
    rintro X Y Z ⟨φ, h₁, h₂⟩ ⟨ψ, h₃, h₄⟩
    exact ⟨φ ≫ ψ, by rw [← Category.assoc, h₁, h₃], by rw [Category.assoc, h₄, h₂]⟩

instance setoid (A D : C) : Setoid (Extension A D) := ⟨Equivalent, equivalence_equivalent⟩

/-- The classes of extensions of `D` by `A`. -/
abbrev Classes (A D : C) := Quotient (setoid A D)

/-! ### The Baer sum -/

/-- The morphism `(i, -i')` from `A` to the pullback. -/
noncomputable def antidiag (X Y : Extension A D) : A ⟶ pullback X.p Y.p :=
  pullback.lift X.i (-Y.i) (by simp)

/-- The middle term of the Baer sum. -/
noncomputable def baerE (X Y : Extension A D) : C := cokernel (antidiag X Y)

/-- The projection of the pullback to the Baer sum. -/
noncomputable def baerπ (X Y : Extension A D) : pullback X.p Y.p ⟶ baerE X Y := cokernel.π _

/-- The morphism induced by `(i, 0)`. -/
noncomputable def baerI (X Y : Extension A D) : A ⟶ baerE X Y :=
  pullback.lift X.i 0 (by simp) ≫ baerπ X Y

/-- The morphism induced by the projection of the pullback to `D`. -/
noncomputable def baerP (X Y : Extension A D) : baerE X Y ⟶ D :=
  cokernel.desc _ (pullback.fst X.p Y.p ≫ X.p) (by simp [antidiag])

instance (X Y : Extension A D) : Epi (baerπ X Y) := (isCoker_cokernel _).epi

lemma isCoker_baer (X Y : Extension A D) : IsCoker (baerπ X Y) (antidiag X Y) :=
  isCoker_cokernel _

@[reassoc (attr := simp)] lemma baerπ_P (X Y : Extension A D) :
    baerπ X Y ≫ baerP X Y = pullback.fst X.p Y.p ≫ X.p := cokernel.π_desc _ _ _

/-- Equivalences induce a morphism of the Baer sums. -/
lemma baer_map {X X' Y Y' : Extension A D} (hX : Equivalent X X') (hY : Equivalent Y Y') :
    ∃ θ : baerE X Y ⟶ baerE X' Y', IsIso θ ∧ baerI X Y ≫ θ = baerI X' Y' ∧
      θ ≫ baerP X' Y' = baerP X Y := by
  obtain ⟨φ, h₁, h₂⟩ := hX
  obtain ⟨ψ, h₃, h₄⟩ := hY
  have := isIso_of_morphism X X' φ h₁ h₂
  have := isIso_of_morphism Y Y' ψ h₃ h₄
  let χ : pullback X.p Y.p ≅ pullback X'.p Y'.p :=
    asIso (pullback.map X.p Y.p X'.p Y'.p φ ψ (𝟙 D) (by simp [h₂]) (by simp [h₄]))
  have hχ₁ : χ.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ := by simp [χ]
  have hχ₂ : χ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ ψ := by simp [χ]
  have ha : antidiag X Y ≫ χ.hom = antidiag X' Y' := by
    apply pullback.hom_ext <;> simp [antidiag, hχ₁, hχ₂, h₁, h₃]
  have ha' : antidiag X' Y' ≫ χ.inv = antidiag X Y := by rw [← ha]; simp
  obtain ⟨θ, hθ, -⟩ := (isCoker_baer X Y).2 _ (χ.hom ≫ baerπ X' Y')
    (by rw [← Category.assoc, ha, (isCoker_baer X' Y').1])
  obtain ⟨η, hη, -⟩ := (isCoker_baer X' Y').2 _ (χ.inv ≫ baerπ X Y)
    (by rw [← Category.assoc, ha', (isCoker_baer X Y).1])
  refine ⟨θ, ⟨η, ?_, ?_⟩, ?_, ?_⟩
  · rw [← cancel_epi (baerπ X Y), ← Category.assoc, hθ, Category.assoc, hη]; simp
  · rw [← cancel_epi (baerπ X' Y'), ← Category.assoc, hη, Category.assoc, hθ]; simp
  · have : pullback.lift X.i 0 (by simp) ≫ χ.hom = pullback.lift X'.i 0 (by simp) := by
      apply pullback.hom_ext <;> simp [hχ₁, hχ₂, h₁]
    rw [baerI, Category.assoc, hθ, ← Category.assoc, this, baerI]
  · rw [← cancel_epi (baerπ X Y), ← Category.assoc, hθ, Category.assoc, baerπ_P, baerπ_P,
      ← Category.assoc, hχ₁, Category.assoc, h₂]

/-- An extension splits if its second morphism has a section. -/
def Splits (X : Extension A D) : Prop := ∃ s : D ⟶ X.E, s ≫ X.p = 𝟙 D

/-- The extension with the middle term `A ⊕ D`. -/
noncomputable def sumExt (A D : C) : Extension A D where
  E := A ⊞ D
  i := biprod.inl
  p := biprod.snd
  isExt := ⟨inferInstance, inferInstance, (exactAt_iff_elements _ _).2 ⟨by simp, fun T b hb =>
    ⟨T, 𝟙 T, b ≫ biprod.fst, inferInstance, by apply biprod.hom_ext <;> simp [hb]⟩⟩⟩

lemma splits_iff (X : Extension A D) : Splits X ↔ Equivalent (sumExt A D) X := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨biprod.desc X.i s, biprod.inl_desc _ _, by
      apply biprod.hom_ext' <;> simp [sumExt, hs]⟩
  · rintro ⟨φ, -, h⟩
    let r : D ⟶ (sumExt A D).E := biprod.inr
    have hr : r ≫ (sumExt A D).p = 𝟙 D := biprod.inr_snd
    exact ⟨r ≫ φ, by rw [Category.assoc, h, hr]⟩

/-! ### Step 2 -/

section Injective

variable {I Q : C} {j : A ⟶ I} {π : I ⟶ Q} (hI : IsExtension j π)

/-- The extension `E_u`: the pullback of `π` and `u`, with `(j, 0)` and the projection. -/
noncomputable def pull (u : D ⟶ Q) : Extension A D where
  E := pullback π u
  i := pullback.lift j 0 (by rw [hI.exact.1, zero_comp])
  p := pullback.snd π u
  isExt := by
    have := hI.mono
    have := hI.epi
    refine ⟨?_, epi_of_isPullback (IsPullback.of_hasPullback π u), (exactAt_iff_elements _ _).2
      ⟨pullback.lift_snd _ _ _, fun T b hb => ?_⟩⟩
    · have : Mono (pullback.lift j 0 (by rw [hI.exact.1, zero_comp]) ≫ pullback.fst π u) := by
        rw [pullback.lift_fst]; infer_instance
      exact mono_of_mono _ (pullback.fst π u)
    · have h0 : (b ≫ pullback.fst π u) ≫ π = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hb, zero_comp]
      obtain ⟨a, ha, -⟩ := (isKer_of_exactAt hI.exact).2 _ _ h0
      exact ⟨T, 𝟙 T, a, inferInstance, by apply pullback.hom_ext <;> simp [ha, hb]⟩

/-- The projection of `E_u` to `I`. -/
noncomputable def pr (u : D ⟶ Q) : (pull hI u).E ⟶ I := pullback.fst π u

/-- The generalised element `(x, c)` of `E_u`. -/
noncomputable def pair {T : C} {u : D ⟶ Q} (x : T ⟶ I) (c : T ⟶ D) (h : x ≫ π = c ≫ u) :
    T ⟶ (pull hI u).E := pullback.lift x c h

@[reassoc (attr := simp)] lemma pair_pr {T : C} {u : D ⟶ Q} (x : T ⟶ I) (c : T ⟶ D)
    (h : x ≫ π = c ≫ u) : pair hI x c h ≫ pr hI u = x := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma pair_p {T : C} {u : D ⟶ Q} (x : T ⟶ I) (c : T ⟶ D)
    (h : x ≫ π = c ≫ u) : pair hI x c h ≫ (pull hI u).p = c := pullback.lift_snd _ _ _

@[reassoc (attr := simp)] lemma i_pr (u : D ⟶ Q) : (pull hI u).i ≫ pr hI u = j :=
  pullback.lift_fst _ _ _

@[reassoc] lemma pr_π (u : D ⟶ Q) : pr hI u ≫ π = (pull hI u).p ≫ u := pullback.condition

lemma pull_ext {T : C} {u : D ⟶ Q} {a b : T ⟶ (pull hI u).E} (h₁ : a ≫ pr hI u = b ≫ pr hI u)
    (h₂ : a ≫ (pull hI u).p = b ≫ (pull hI u).p) : a = b := pullback.hom_ext h₁ h₂

/-! ### Step 3 -/

lemma exists_pull [Injective I] (X : Extension A D) : ∃ u : D ⟶ Q, Equivalent X (pull hI u) := by
  let e := Injective.factorThru j X.i
  have he : X.i ≫ e = j := Injective.comp_factorThru j X.i
  obtain ⟨u, hu, -⟩ := (isCoker_of_exactAt X.isExt.exact).2 _ (e ≫ π)
    (by rw [← Category.assoc, he, hI.exact.1])
  exact ⟨u, pair hI e X.p hu.symm, by apply pull_ext <;> simp [he], by simp⟩

/-! ### Step 4 -/

lemma equivalent_iff (u w : D ⟶ Q) :
    Equivalent (pull hI u) (pull hI w) ↔ ∃ h : D ⟶ I, w - u = h ≫ π := by
  constructor
  · rintro ⟨φ, h₁, h₂⟩
    obtain ⟨h, hh, -⟩ := (isCoker_of_exactAt (pull hI u).isExt.exact).2 _
      (φ ≫ pr hI w - pr hI u) (by rw [Preadditive.comp_sub, ← Category.assoc, h₁]; simp)
    refine ⟨h, ?_⟩
    rw [← cancel_epi (pull hI u).p, ← Category.assoc, hh, Preadditive.sub_comp, Category.assoc,
      pr_π, pr_π, ← Category.assoc, h₂, Preadditive.comp_sub]
  · rintro ⟨h, hh⟩
    refine ⟨pair hI (pr hI u + (pull hI u).p ≫ h) (pull hI u).p ?_, ?_, pair_p hI _ _ _⟩
    · rw [Preadditive.add_comp, pr_π, Category.assoc, ← hh, ← Preadditive.comp_add,
        add_sub_cancel]
    · apply pull_ext <;> simp

/-! ### Step 5 -/

/-- The morphism `(x, y, c) ↦ (x + y, c)`. -/
noncomputable def sigma (u w : D ⟶ Q) :
    pullback (pull hI u).p (pull hI w).p ⟶ (pull hI (u + w)).E :=
  pair hI (pullback.fst _ _ ≫ pr hI u + pullback.snd _ _ ≫ pr hI w)
    (pullback.fst _ _ ≫ (pull hI u).p) (by
      simp only [Preadditive.add_comp, Category.assoc, pr_π, Preadditive.comp_add,
        pullback.condition_assoc])

lemma epi_sigma (u w : D ⟶ Q) : Epi (sigma hI u w) := by
  have := hI.epi
  rw [epi_iff_elements]
  intro T y
  obtain ⟨S, q, x, hq, hx⟩ := exists_lift_of_epi π ((y ≫ (pull hI (u + w)).p) ≫ u)
  have h₂ : (q ≫ y ≫ pr hI (u + w) - x) ≫ π = (q ≫ y ≫ (pull hI (u + w)).p) ≫ w := by
    rw [Preadditive.sub_comp, hx]
    simp only [Category.assoc, pr_π, Preadditive.comp_add]
    abel
  refine ⟨S, q, pullback.lift (pair hI x (q ≫ y ≫ (pull hI (u + w)).p) (by simpa using hx))
    (pair hI (q ≫ y ≫ pr hI (u + w) - x) (q ≫ y ≫ (pull hI (u + w)).p) h₂) (by simp), hq, ?_⟩
  apply pull_ext <;> simp [sigma]

lemma exact_sigma (u w : D ⟶ Q) :
    ExactAt (antidiag (pull hI u) (pull hI w)) (sigma hI u w) := by
  rw [exactAt_iff_elements]
  refine ⟨by apply pull_ext <;> simp [antidiag, sigma], fun T t ht => ?_⟩
  have h1 : t ≫ pullback.fst _ _ ≫ pr hI u + t ≫ pullback.snd _ _ ≫ pr hI w = 0 := by
    have := congr($ht ≫ pr hI (u + w))
    simpa [sigma] using this
  have h2 : t ≫ pullback.fst _ _ ≫ (pull hI u).p = 0 := by
    have := congr($ht ≫ (pull hI (u + w)).p)
    simpa [sigma] using this
  have h3 : t ≫ pullback.snd _ _ ≫ (pull hI w).p = 0 := by rw [← pullback.condition, h2]
  have := hI.mono
  obtain ⟨a, ha, -⟩ := (isKer_of_exactAt hI.exact).2 _ (t ≫ pullback.fst _ _ ≫ pr hI u) (by
    rw [Category.assoc, Category.assoc, pr_π, ← Category.assoc (pullback.fst _ _),
      ← Category.assoc, h2, zero_comp])
  refine ⟨T, 𝟙 T, a, inferInstance, ?_⟩
  apply pullback.hom_ext <;> apply pull_ext
  · simp [antidiag, ha]
  · simp [antidiag, h2]
  · simp [antidiag, ha, eq_neg_of_add_eq_zero_right h1]
  · simp [antidiag, h3]

/-- The Baer sum of `E_u` and `E_w` is `E_{u+w}`. -/
lemma baer_pull (u w : D ⟶ Q) : ∃ θ : baerE (pull hI u) (pull hI w) ⟶ (pull hI (u + w)).E,
    IsIso θ ∧ baerI _ _ ≫ θ = (pull hI (u + w)).i ∧ θ ≫ (pull hI (u + w)).p = baerP _ _ := by
  have := epi_sigma hI u w
  obtain ⟨θ, hθ, -⟩ := (isCoker_baer (pull hI u) (pull hI w)).uniqueIso
    (isCoker_of_exactAt (exact_sigma hI u w))
  refine ⟨θ.hom, inferInstance, ?_, ?_⟩
  · rw [baerI, Category.assoc, hθ]
    apply pull_ext <;> simp [sigma]
  · rw [← cancel_epi (baerπ _ _), ← Category.assoc, hθ, baerπ_P]
    simp [sigma]

lemma baer_of_equivalent {X Y : Extension A D} {u w : D ⟶ Q} (hX : Equivalent X (pull hI u))
    (hY : Equivalent Y (pull hI w)) : ∃ θ : baerE X Y ⟶ (pull hI (u + w)).E,
      IsIso θ ∧ baerI X Y ≫ θ = (pull hI (u + w)).i ∧ θ ≫ (pull hI (u + w)).p = baerP X Y := by
  obtain ⟨θ, _, h₁, h₂⟩ := baer_map hX hY
  obtain ⟨η, _, h₃, h₄⟩ := baer_pull hI u w
  exact ⟨θ ≫ η, inferInstance, by rw [← Category.assoc, h₁, h₃], by rw [Category.assoc, h₄, h₂]⟩

include hI in
/-- Every Baer sum is an extension. -/
lemma isExtension_baer [Injective I] (X Y : Extension A D) :
    IsExtension (baerI X Y) (baerP X Y) := by
  obtain ⟨u, hu⟩ := exists_pull hI X
  obtain ⟨w, hw⟩ := exists_pull hI Y
  obtain ⟨θ, _, h₁, h₂⟩ := baer_of_equivalent hI hu hw
  have hi : baerI X Y = (pull hI (u + w)).i ≫ inv θ := by rw [← h₁]; simp
  refine ⟨by rw [hi]; exact mono_comp _ _, by rw [← h₂]; exact epi_comp _ _,
    (exactAt_iff_elements _ _).2 ⟨by rw [hi, ← h₂]; simp, fun T b hb => ?_⟩⟩
  obtain ⟨S, q, a, hq, ha⟩ := exists_lift_of_exactAt (pull hI (u + w)).isExt.exact (b ≫ θ)
    (by rw [Category.assoc, h₂, hb])
  exact ⟨S, q, a, hq, by rw [hi, ← Category.assoc, ha]; simp⟩

/-- The subgroup of the morphisms `π h`. -/
def liftable (D : C) (π : I ⟶ Q) : AddSubgroup (D ⟶ Q) := (Preadditive.rightComp D π).range

lemma mem_liftable (u : D ⟶ Q) : u ∈ liftable D π ↔ ∃ h : D ⟶ I, u = h ≫ π :=
  ⟨fun ⟨h, hh⟩ => ⟨h, hh.symm⟩, fun ⟨h, hh⟩ => ⟨h, hh.symm⟩⟩

lemma exists_equiv [Injective I] : ∃ e : Classes A D ≃ (D ⟶ Q) ⧸ liftable D π,
    ∀ u, e ⟦pull hI u⟧ = QuotientAddGroup.mk u := by
  let F : (D ⟶ Q) ⧸ liftable D π → Classes A D := Quotient.lift (fun u => ⟦pull hI u⟧)
    (fun u w h => Quotient.sound ((equivalent_iff hI u w).2 ((mem_liftable _).1 (by
      have := QuotientAddGroup.leftRel_apply.1 h
      rwa [neg_add_eq_sub] at this))))
  have hF : ∀ u : D ⟶ Q, F (QuotientAddGroup.mk u) = ⟦pull hI u⟧ := fun _ => rfl
  have hb : Function.Bijective F := by
    constructor
    · intro a b
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective b
      intro h
      rw [hF, hF] at h
      refine QuotientAddGroup.eq.2 ((mem_liftable _).2 ?_)
      rw [neg_add_eq_sub]
      exact (equivalent_iff hI u w).1 (Quotient.exact h)
    · intro a
      obtain ⟨X, rfl⟩ := Quotient.exists_rep a
      obtain ⟨u, hu⟩ := exists_pull hI X
      exact ⟨QuotientAddGroup.mk u, (Quotient.sound hu).symm⟩
  exact ⟨(Equiv.ofBijective F hb).symm, fun u => by rw [Equiv.symm_apply_eq]; rfl⟩

lemma splits_pull_zero : Splits (pull hI (0 : D ⟶ Q)) :=
  ⟨pair hI 0 (𝟙 D) (by simp), by simp⟩

end Injective

/-- `cat.abelian.yoneda-ext.proof`: parts (a), (b) and (c). The hypothesis is an exact sequence
`0 → A → I → Q → 0` with an injective object `I`. In (c), `hB` says that every Baer sum is an
extension, and `G` is the group structure on the classes. -/
theorem yoneda_ext {A D : C} :
    -- (a)
    ((∀ (X Y : Extension A D) (φ : X.E ⟶ Y.E), X.i ≫ φ = Y.i → φ ≫ Y.p = X.p → IsIso φ) ∧
      Equivalence (Equivalent (A := A) (D := D))) ∧
    ∀ {I Q : C} (j : A ⟶ I) (π : I ⟶ Q) (hI : IsExtension j π), Injective I →
      -- (b)
      (∀ X : Extension A D, ∃ u : D ⟶ Q, Equivalent X (pull hI u)) ∧
      (∀ u w : D ⟶ Q, Equivalent (pull hI u) (pull hI w) ↔ ∃ h : D ⟶ I, w - u = h ≫ π) ∧
      ∃ e : Classes A D ≃ (D ⟶ Q) ⧸ liftable D π,
        (∀ u, e ⟦pull hI u⟧ = QuotientAddGroup.mk u) ∧
        -- (c)
        ∃ hB : ∀ X Y : Extension A D, IsExtension (baerI X Y) (baerP X Y),
          (∀ u w : D ⟶ Q, Equivalent ⟨_, _, _, hB (pull hI u) (pull hI w)⟩ (pull hI (u + w))) ∧
          ∃ G : AddCommGroup (Classes A D),
            (∀ X Y : Extension A D, G.add ⟦X⟧ ⟦Y⟧ = ⟦⟨_, _, _, hB X Y⟩⟧) ∧
            (∀ a b, e (G.add a b) = e a + e b) ∧
            (∀ X : Extension A D, ⟦X⟧ = G.zero ↔ Splits X) := by
  refine ⟨⟨isIso_of_morphism, equivalence_equivalent⟩, fun {I Q} j π hI _ => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv (D := D) hI
  have hB := isExtension_baer (D := D) hI
  have hadd : ∀ X Y : Extension A D, e ⟦⟨_, _, _, hB X Y⟩⟧ = e ⟦X⟧ + e ⟦Y⟧ := by
    intro X Y
    obtain ⟨u, hu⟩ := exists_pull hI X
    obtain ⟨w, hw⟩ := exists_pull hI Y
    obtain ⟨θ, -, h₁, h₂⟩ := baer_of_equivalent hI hu hw
    have h₃ : (⟦⟨_, _, _, hB X Y⟩⟧ : Classes A D) = ⟦pull hI (u + w)⟧ :=
      Quotient.sound ⟨θ, h₁, h₂⟩
    have h₄ : (⟦X⟧ : Classes A D) = ⟦pull hI u⟧ := Quotient.sound hu
    have h₅ : (⟦Y⟧ : Classes A D) = ⟦pull hI w⟧ := Quotient.sound hw
    rw [h₃, h₄, h₅, he, he, he, QuotientAddGroup.mk_add]
  refine ⟨exists_pull hI, equivalent_iff hI, e, he, hB, fun u w => ?_, e.addCommGroup,
    fun X Y => ?_, fun a b => ?_, fun X => ?_⟩
  · obtain ⟨θ, -, h₁, h₂⟩ := baer_pull hI u w
    exact ⟨θ, h₁, h₂⟩
  · exact (e.symm_apply_eq).2 (hadd X Y).symm
  · exact e.apply_symm_apply _
  · have h0 : (e.addCommGroup.zero : Classes A D) = ⟦sumExt A D⟧ := by
      have h1 : (⟦sumExt A D⟧ : Classes A D) = ⟦pull hI 0⟧ :=
        Quotient.sound ((splits_iff _).1 (splits_pull_zero hI))
      rw [h1]
      exact (e.symm_apply_eq).2 (he 0).symm
    rw [h0, splits_iff]
    exact ⟨fun h => Quotient.exact h.symm, fun h => (Quotient.sound h).symm⟩

end Arche.Lessons.AbelianCategories.YonedaExt
