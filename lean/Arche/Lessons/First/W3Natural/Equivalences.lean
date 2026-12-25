import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic

/-!
What functors keep, what equivalences keep, the connected groupoid, and sets turned round.
In Lean `f ≫ g` is the prose `g ∘ f`, first `f` and then `g`. Mathlib's `Functor.IsEquivalence`
says: full, faithful and essentially surjective. Mathlib's lemmas that functors or equivalences keep
isomorphisms, monic, epic, initial or terminal objects are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Natural.Equivalences

open CategoryTheory Opposite

universe u v u₁ v₁ u₂ v₂

/-- For every object `X` there is exactly one arrow `A → X`. -/
def Initial {C : Type u} [Category.{v} C] (A : C) : Prop :=
  ∀ X : C, ∃ f : A ⟶ X, ∀ g : A ⟶ X, g = f

/-- For every object `X` there is exactly one arrow `X → A`. -/
def Terminal {C : Type u} [Category.{v} C] (A : C) : Prop :=
  ∀ X : C, ∃ f : X ⟶ A, ∀ g : X ⟶ A, g = f

section Functors

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-! ### What every functor keeps -/

/-- Step 1. If `r ∘ s = 1`, then `F(r) ∘ F(s) = F(r ∘ s) = F(1) = 1`. -/
theorem map_one_sided {A B : C} {s : A ⟶ B} {r : B ⟶ A} (h : s ≫ r = 𝟙 A) :
    F.map s ≫ F.map r = 𝟙 (F.obj A) := by
  calc
    F.map s ≫ F.map r = F.map (s ≫ r) := (F.map_comp s r).symm
    _ = F.map (𝟙 A) := by rw [h]
    _ = 𝟙 (F.obj A) := F.map_id A

/-- Step 2. `F(f⁻¹)` is an inverse of `F(f)`: Step 1 for both equations. -/
theorem map_iso {A B : C} (f : A ⟶ B) [IsIso f] :
    ∃ _ : IsIso (F.map f), inv (F.map f) = F.map (inv f) := by
  have left : F.map f ≫ F.map (inv f) = 𝟙 _ := map_one_sided F (IsIso.hom_inv_id f)
  have right : F.map (inv f) ≫ F.map f = 𝟙 _ := map_one_sided F (IsIso.inv_hom_id f)
  have iso : IsIso (F.map f) := ⟨⟨F.map (inv f), left, right⟩⟩
  exact ⟨iso, IsIso.inv_eq_of_hom_inv_id left⟩

/-- Step 3, monic arrows. -/
theorem mono_back [F.Faithful] {A B : C} (f : A ⟶ B) (m : Mono (F.map f)) : Mono f := by
  constructor
  intro X g h e
  have e' : F.map g ≫ F.map f = F.map h ≫ F.map f := by
    rw [← F.map_comp, ← F.map_comp, e]
  exact F.map_injective (m.right_cancellation _ _ e')

/-- Step 3, epic arrows. -/
theorem epi_back [F.Faithful] {A B : C} (f : A ⟶ B) (m : Epi (F.map f)) : Epi f := by
  constructor
  intro Y g h e
  have e' : F.map f ≫ F.map g = F.map f ≫ F.map h := by
    rw [← F.map_comp, ← F.map_comp, e]
  exact F.map_injective (m.left_cancellation _ _ e')

/-- `cat.natural.preserves.proof`. Parts (a), (b) and (c) for a functor `F`. In (b) the arrow `s`
has the left inverse `r`, and `r` has the right inverse `s`. -/
theorem preserves :
    ((∀ (A B : C) (f : A ⟶ B) [IsIso f],
        ∃ _ : IsIso (F.map f), inv (F.map f) = F.map (inv f)) ∧
      ∀ A B : C, Nonempty (A ≅ B) → Nonempty (F.obj A ≅ F.obj B)) ∧
    ((∀ (A B : C) (s : A ⟶ B) (r : B ⟶ A), s ≫ r = 𝟙 A →
        F.map s ≫ F.map r = 𝟙 (F.obj A)) ∧
      (∀ (A B : C) (s : A ⟶ B), (∃ r : B ⟶ A, s ≫ r = 𝟙 A) →
        ∃ r' : F.obj B ⟶ F.obj A, F.map s ≫ r' = 𝟙 _) ∧
      ∀ (A B : C) (r : B ⟶ A), (∃ s : A ⟶ B, s ≫ r = 𝟙 A) →
        ∃ s' : F.obj A ⟶ F.obj B, s' ≫ F.map r = 𝟙 _) ∧
    ((∀ (X Y : C) (g h : X ⟶ Y), g ≠ h → F.map g ≠ F.map h) →
      ∀ (A B : C) (f : A ⟶ B), (Mono (F.map f) → Mono f) ∧ (Epi (F.map f) → Epi f)) := by
  refine ⟨⟨fun A B f _ => map_iso F f, ?_⟩, ⟨fun A B s r => map_one_sided F, ?_, ?_⟩, ?_⟩
  · rintro A B ⟨i⟩
    obtain ⟨iso, -⟩ := map_iso F i.hom
    exact ⟨@asIso _ _ _ _ (F.map i.hom) iso⟩
  · rintro A B s ⟨r, h⟩
    exact ⟨F.map r, map_one_sided F h⟩
  · rintro A B r ⟨s, h⟩
    exact ⟨F.map s, map_one_sided F h⟩
  · intro faithful A B f
    have : F.Faithful := ⟨fun {X Y} g h e => by
      by_contra ne
      exact faithful X Y g h ne e⟩
    exact ⟨mono_back F f, epi_back F f⟩

/-! ### What an equivalence keeps -/

/-- Step 1. An isomorphism between images is the image of exactly one arrow, an isomorphism. -/
theorem iso_back [F.Full] [F.Faithful] {A B : C} (g : F.obj A ⟶ F.obj B) [IsIso g] :
    ∃ f : A ⟶ B, F.map f = g ∧ IsIso f ∧ ∀ f' : A ⟶ B, F.map f' = g → f' = f := by
  obtain ⟨f, hf⟩ := F.map_surjective g
  obtain ⟨h, hh⟩ := F.map_surjective (inv g)
  have one : F.map (f ≫ h) = F.map (𝟙 A) := by
    rw [F.map_comp, hf, hh, IsIso.hom_inv_id, F.map_id]
  have two : F.map (h ≫ f) = F.map (𝟙 B) := by
    rw [F.map_comp, hf, hh, IsIso.inv_hom_id, F.map_id]
  exact ⟨f, hf, ⟨⟨h, F.map_injective one, F.map_injective two⟩⟩,
    fun f' hf' => F.map_injective (hf'.trans hf.symm)⟩

/-- Step 2. Replace the object `Y` by an image and pull the two arrows back. -/
theorem mono_forth [F.IsEquivalence] {A B : C} (f : A ⟶ B) (m : Mono f) : Mono (F.map f) := by
  constructor
  intro Y a b e
  obtain ⟨X, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage F Y
  obtain ⟨a', ha⟩ := F.map_surjective (t.hom ≫ a)
  obtain ⟨b', hb⟩ := F.map_surjective (t.hom ≫ b)
  have images : F.map (a' ≫ f) = F.map (b' ≫ f) := by
    rw [F.map_comp, F.map_comp, ha, hb, Category.assoc, Category.assoc, e]
  have same : a' = b' := m.right_cancellation _ _ (F.map_injective images)
  have moved : t.hom ≫ a = t.hom ≫ b := by rw [← ha, ← hb, same]
  exact (Iso.cancel_iso_hom_left t a b).mp moved

/-- Step 3. The same with `t : Y → F(X)` after the two arrows. -/
theorem epi_forth [F.IsEquivalence] {A B : C} (f : A ⟶ B) (m : Epi f) : Epi (F.map f) := by
  constructor
  intro Y a b e
  obtain ⟨X, ⟨s⟩⟩ := Functor.EssSurj.mem_essImage F Y
  let t : Y ≅ F.obj X := s.symm
  obtain ⟨a', ha⟩ := F.map_surjective (a ≫ t.hom)
  obtain ⟨b', hb⟩ := F.map_surjective (b ≫ t.hom)
  have images : F.map (f ≫ a') = F.map (f ≫ b') := by
    rw [F.map_comp, F.map_comp, ha, hb, ← Category.assoc, ← Category.assoc, e]
  have same : a' = b' := m.left_cancellation _ _ (F.map_injective images)
  have moved : a ≫ t.hom = b ≫ t.hom := by rw [← ha, ← hb, same]
  exact (Iso.cancel_iso_hom_right a b t).mp moved

/-- Step 4: `f ↦ F(f)` is bijective. -/
theorem map_bijective [F.Full] [F.Faithful] (A X : C) :
    Function.Bijective (fun f : A ⟶ X => F.map f) :=
  ⟨fun _ _ h => F.map_injective h, fun g => F.map_surjective g⟩

/-- Step 4, initial objects. -/
theorem initial_iff [F.IsEquivalence] (A : C) : Initial A ↔ Initial (F.obj A) := by
  constructor
  · intro hA Y
    obtain ⟨X, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage F Y
    obtain ⟨f, hf⟩ := hA X
    refine ⟨F.map f ≫ t.hom, fun g => ?_⟩
    obtain ⟨g', hg⟩ := (map_bijective F A X).2 (g ≫ t.inv)
    have hg : F.map g' = g ≫ t.inv := hg
    rw [← hf g', hg, Category.assoc, t.inv_hom_id, Category.comp_id]
  · intro hA X
    obtain ⟨g, hg⟩ := hA (F.obj X)
    obtain ⟨f, -⟩ := (map_bijective F A X).2 g
    exact ⟨f, fun f' => (map_bijective F A X).1 ((hg _).trans (hg _).symm)⟩

/-- Step 4, terminal objects: the arrows in the other direction. -/
theorem terminal_iff [F.IsEquivalence] (A : C) : Terminal A ↔ Terminal (F.obj A) := by
  constructor
  · intro hA Y
    obtain ⟨X, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage F Y
    obtain ⟨f, hf⟩ := hA X
    refine ⟨t.inv ≫ F.map f, fun g => ?_⟩
    obtain ⟨g', hg⟩ := (map_bijective F X A).2 (t.hom ≫ g)
    have hg : F.map g' = t.hom ≫ g := hg
    rw [← hf g', hg, ← Category.assoc, t.inv_hom_id, Category.id_comp]
  · intro hA X
    obtain ⟨g, hg⟩ := hA (F.obj X)
    obtain ⟨f, -⟩ := (map_bijective F X A).2 g
    exact ⟨f, fun f' => (map_bijective F X A).1 ((hg _).trans (hg _).symm)⟩

/-- `cat.natural.equivalence-keeps.proof`. Parts (a), (b) and (c) for an equivalence `F`. -/
theorem equivalence_keeps [F.IsEquivalence] {A B : C} (f : A ⟶ B) :
    ((IsIso f ↔ IsIso (F.map f)) ∧ (Nonempty (A ≅ B) ↔ Nonempty (F.obj A ≅ F.obj B))) ∧
    ((Mono f ↔ Mono (F.map f)) ∧ (Epi f ↔ Epi (F.map f))) ∧
    ((Initial A ↔ Initial (F.obj A)) ∧ (Terminal A ↔ Terminal (F.obj A))) := by
  refine ⟨⟨⟨fun _ => (map_iso F f).1, fun _ => ?_⟩, (preserves F).1.2 A B, ?_⟩,
    ⟨⟨mono_forth F f, mono_back F f⟩, epi_forth F f, epi_back F f⟩,
    initial_iff F A, terminal_iff F A⟩
  · obtain ⟨f', -, iso, only⟩ := iso_back F (F.map f)
    rw [only f rfl]
    exact iso
  · rintro ⟨g⟩
    obtain ⟨f', -, iso, -⟩ := iso_back F g.hom
    exact ⟨asIso f'⟩

end Functors

/-! ### The connected groupoid -/

section Groupoid

variable {G : Type u} [Groupoid.{v} G] (a : G)

/-- An arrow of the category with the only object `a`, read as an element of `Aut(a)`. -/
def asAut {a : G} {x y : SingleObj (Aut a)} (h : x ⟶ y) : Aut a := h

/-- The inclusion `I` of the category with the only object `a` and the arrows `Aut(a)`. -/
def incl : SingleObj (Aut a) ⥤ G where
  obj _ := a
  map h := (asAut h).asIso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {a} (γ : ∀ x : G, a ⟶ x)

/-- `γ_y⁻¹ ∘ f ∘ γ_x`, an arrow from `a` to `a`, as an element of `Aut(a)`. -/
noncomputable def loop {x y : G} (f : x ⟶ y) : Aut a := .of
  { hom := γ x ≫ f ≫ inv (γ y)
    inv := γ y ≫ inv f ≫ inv (γ x)
    hom_inv_id := by simp
    inv_hom_id := by simp }

theorem aut_ext {s t : Aut a} (h : s.asIso.hom = t.asIso.hom) : s = t :=
  Aut.isoEquiv.injective (Iso.ext h)

/-- Step 1. The rule `R` is a functor. -/
noncomputable def back : G ⥤ SingleObj (Aut a) where
  obj _ := SingleObj.star _
  map f := loop γ f
  map_id x := aut_ext (show γ x ≫ 𝟙 x ≫ inv (γ x) = 𝟙 a by
    rw [Category.id_comp, IsIso.hom_inv_id])
  map_comp {x y z} f g := aut_ext (show γ x ≫ (f ≫ g) ≫ inv (γ z) =
      (γ x ≫ f ≫ inv (γ y)) ≫ (γ y ≫ g ≫ inv (γ z)) by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc])

/-- Step 2. `R ∘ I = 1`, since `γ_a = 1`. -/
theorem back_incl (h : γ a = 𝟙 a) : incl a ⋙ back γ = 𝟭 (SingleObj (Aut a)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y k => ?_
  have key : loop γ (asAut k).asIso.hom = asAut k := by
    apply aut_ext
    change γ a ≫ (asAut k).asIso.hom ≫ inv (γ a) = _
    simp [h]
  rw [eqToHom_refl, Category.id_comp]
  exact key.trans (one_mul (asAut k)).symm

/-- Step 3. The arrows `γ_x` are natural from `I ∘ R` to the identity, and are isomorphisms. -/
noncomputable def chosen : back γ ⋙ incl a ≅ 𝟭 G :=
  NatIso.ofComponents (fun x => @asIso G _ a x (γ x) inferInstance) fun {x y} f => by
    change (γ x ≫ f ≫ inv (γ y)) ≫ γ y = γ x ≫ f
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- `cat.natural.connected-groupoid.proof`. Choices `γ` with `γ_a = 1` exist. For each of them the
rule `R` is a functor with `R ∘ I = 1`, and `γ` is a natural isomorphism from `I ∘ R` to the
identity. So `I` is an equivalence. Last, the remark that two choices give isomorphic functors. -/
theorem connected_groupoid (a : G) (connected : ∀ x y : G, Nonempty (x ⟶ y)) :
    (∃ γ : ∀ x : G, a ⟶ x, γ a = 𝟙 a) ∧
    (∀ γ : ∀ x : G, a ⟶ x, γ a = 𝟙 a →
      ∃ R : G ⥤ SingleObj (Aut a),
        (∀ (x y : G) (f : x ⟶ y),
          (asAut (R.map f)).asIso.hom = γ x ≫ f ≫ inv (γ y)) ∧
        incl a ⋙ R = 𝟭 _ ∧
        ∃ i : R ⋙ incl a ≅ 𝟭 G, ∀ x : G, i.hom.app x = γ x) ∧
    (incl a).IsEquivalence ∧
    ∀ γ δ : ∀ x : G, a ⟶ x, Nonempty (back γ ≅ back δ) := by
  classical
  have choice : ∃ γ : ∀ x : G, a ⟶ x, γ a = 𝟙 a :=
    ⟨Function.update (fun x => (connected a x).some) a (𝟙 a), Function.update_self ..⟩
  refine ⟨choice, fun γ h => ⟨back γ, fun _ _ _ => rfl, back_incl γ h, chosen γ, fun _ => rfl⟩,
    ?_, fun γ δ => ?_⟩
  · -- Step 4
    obtain ⟨γ, h⟩ := choice
    exact (CategoryTheory.Equivalence.mk (incl a) (back γ)
      (eqToIso (back_incl γ h).symm) (chosen γ)).isEquivalence_functor
  · let c (x : G) : Aut a :=
      .of ⟨γ x ≫ inv (δ x), δ x ≫ inv (γ x), by simp, by simp⟩
    refine ⟨NatIso.ofComponents (fun x => ⟨c x, ((c x)⁻¹ : Aut a), ?_, ?_⟩) fun {x y} f => ?_⟩
    · exact inv_mul_cancel (c x)
    · exact mul_inv_cancel (c x)
    · apply aut_ext
      change (γ x ≫ f ≫ inv (γ y)) ≫ (γ y ≫ inv (δ y)) =
        (γ x ≫ inv (δ x)) ≫ (δ x ≫ f ≫ inv (δ y))
      simp

end Groupoid

/-! ### Sets turned round -/

/-- The empty set is initial among sets. -/
theorem empty_initial : Initial (PEmpty.{u + 1} : Type u) :=
  fun _ => ⟨↾PEmpty.elim, fun g => by ext x; exact x.elim⟩

/-- An arrow into the empty set starts at an empty set and is bijective. -/
theorem into_empty {S : Type u} (k : S ⟶ (PEmpty.{u + 1} : Type u)) : IsIso k :=
  ⟨⟨↾PEmpty.elim, by ext x; exact (k x).elim, by ext x; exact x.elim⟩⟩

/-- A function from a set with one element to one with two elements is not bijective. -/
theorem not_iso {T : Type u} (t₀ : T) (only : ∀ t : T, t = t₀)
    (j : T ⟶ (ULift.{u} Bool : Type u)) : ¬ IsIso j := by
  intro iso
  have onto (x : ULift.{u} Bool) : x = j t₀ := by
    have h : j ((inv j) x) = x := by
      rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]; rfl
    rw [← h, only ((inv j) x)]
  have h := congrArg ULift.down ((onto ⟨true⟩).trans (onto ⟨false⟩).symm)
  exact Bool.noConfusion h

/-- An initial object of the opposite category is a set with exactly one element. -/
theorem one_element {T : (Type u)ᵒᵖ} (hT : Initial T) :
    ∃ t₀ : T.unop, ∀ t : T.unop, t = t₀ := by
  obtain ⟨f, hf⟩ := hT (op PUnit)
  refine ⟨f.unop PUnit.unit, fun t => ?_⟩
  have h := hf (Quiver.Hom.op (↾fun _ : PUnit => t))
  exact congrArg (fun g : T ⟶ op PUnit => g.unop PUnit.unit) h

/-- The argument of the witness: no functor from sets to sets turned round is an equivalence. -/
theorem no_equivalence (F : Type u ⥤ (Type u)ᵒᵖ) : ¬ F.IsEquivalence := by
  intro _
  have initial : Initial (F.obj PEmpty) := (initial_iff F _).mp empty_initial
  obtain ⟨t₀, only⟩ := one_element initial
  let j : (F.obj PEmpty).unop ⟶ (ULift.{u} Bool : Type u) := ↾fun _ => ⟨false⟩
  obtain ⟨S, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage F (op (ULift.{u} Bool))
  obtain ⟨k, hk⟩ := F.map_surjective (t.hom ≫ j.op)
  have : IsIso k := into_empty k
  obtain ⟨isoF, -⟩ := map_iso F k
  have back : j.op = t.inv ≫ F.map k := by rw [hk, t.inv_hom_id_assoc]
  have isoOp : IsIso j.op := by rw [back]; infer_instance
  have isoJ : IsIso j := by
    have h : IsIso j.op.unop := inferInstance
    exact h
  exact not_iso t₀ only j isoJ

/-- `cat.natural.false-opposite.witness`. The category of sets is not equivalent to its opposite, so
the claim is false. The sentence that differs: every arrow into an initial object is an isomorphism.
It is true for sets and false for sets turned round. -/
theorem false_opposite :
    (∀ F : Type u ⥤ (Type u)ᵒᵖ, ¬ F.IsEquivalence) ∧
    (¬ ∀ (C : Type (u + 1)) [Category.{u} C], Nonempty (C ≌ Cᵒᵖ)) ∧
    (∀ (I S : Type u) (k : S ⟶ I), Initial I → IsIso k) ∧
    ¬ ∀ (I S : (Type u)ᵒᵖ) (k : S ⟶ I), Initial I → IsIso k := by
  refine ⟨no_equivalence, fun claim => ?_, fun I S k hI => ?_, fun claim => ?_⟩
  · obtain ⟨e⟩ := claim (Type u)
    exact no_equivalence e.functor inferInstance
  · obtain ⟨m, -⟩ := hI PEmpty
    exact ⟨⟨↾fun x => (m x).elim, by ext x; exact (m (k x)).elim, by ext x; exact (m x).elim⟩⟩
  · have one : Initial (op PUnit.{u + 1} : (Type u)ᵒᵖ) :=
      fun X => ⟨Quiver.Hom.op (↾fun _ => PUnit.unit), fun g => Quiver.Hom.unop_inj (by ext x)⟩
    let j : (PUnit.{u + 1} : Type u) ⟶ ULift.{u} Bool := ↾fun _ => ⟨false⟩
    have := claim _ _ j.op one
    have h : IsIso j.op.unop := inferInstance
    exact not_iso PUnit.unit (fun _ => rfl) j h

end Arche.Lessons.First.W3Natural.Equivalences
