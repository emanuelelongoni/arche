import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Tactic

/-! Injective objects of an abelian category: the three equivalent conditions, summands and
products. -/

namespace Arche.Lessons.AbelianCategories.Injectives

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The sequence `0 → Hom(C, I) → Hom(B, I) → Hom(A, I) → 0` of abelian groups that belongs to
`A → B → C` is exact. -/
def HomSequenceExact (S : ShortComplex C) (I : C) : Prop :=
  Function.Injective (Preadditive.leftComp I S.g) ∧
    Function.Exact (Preadditive.leftComp I S.g) (Preadditive.leftComp I S.f) ∧
    Function.Surjective (Preadditive.leftComp I S.f)

/-- Step 1, for every `I`: as `p` is a cokernel of `i`, the map `u ↦ up` is injective and its image
is the set of all `v` with `vi = 0`. -/
lemma left_part {S : ShortComplex C} (hS : S.ShortExact) (I : C) :
    Function.Injective (Preadditive.leftComp I S.g) ∧
      Function.Exact (Preadditive.leftComp I S.g) (Preadditive.leftComp I S.f) := by
  have := hS.epi_g
  refine ⟨fun a b h => (cancel_epi S.g).1 h, fun x => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨hS.exact.desc x h, hS.exact.g_desc x h⟩
  · rintro ⟨y, rfl⟩
    change S.f ≫ S.g ≫ y = 0
    rw [← Category.assoc, S.zero, zero_comp]

/-- Step 1. So the sequence is exact if and only if every `A → I` is `gi` for some `g`. -/
lemma homSequence_iff {S : ShortComplex C} (hS : S.ShortExact) (I : C) :
    HomSequenceExact S I ↔ ∀ f : S.X₁ ⟶ I, ∃ g : S.X₂ ⟶ I, S.f ≫ g = f :=
  ⟨fun h => h.2.2, fun h => ⟨(left_part hS I).1, (left_part hS I).2, h⟩⟩

/-- Every monomorphism occurs in a short exact sequence, with its cokernel. -/
lemma cokernel_shortExact {A B : C} (i : A ⟶ B) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact where
  exact := ShortComplex.exact_cokernel i
  mono_f := ‹_›
  epi_g := inferInstance

/-- Step 1. Conditions 1 and 2 are equivalent. -/
lemma injective_iff_homSequence (I : C) :
    Injective I ↔ ∀ S : ShortComplex C, S.ShortExact → HomSequenceExact S I := by
  constructor
  · intro h S hS
    have := hS.mono_f
    exact (homSequence_iff hS I).2 fun f => h.factors f S.f
  · intro h
    exact ⟨fun f i _ => (homSequence_iff (cokernel_shortExact i) I).1
      (h _ (cokernel_shortExact i)) f⟩

/-- Step 2. Conditions 1 and 3 are equivalent; the converse uses the pushout of `f` and `i`. -/
lemma injective_iff_retraction (I : C) :
    Injective I ↔ ∀ (X : C) (j : I ⟶ X), Mono j → ∃ r : X ⟶ I, j ≫ r = 𝟙 I := by
  constructor
  · intro h X j hj
    exact h.factors (𝟙 I) j
  · intro h
    refine ⟨fun {A B} f i _ => ?_⟩
    have hj : Mono (pushout.inl f i) := inferInstance
    obtain ⟨r, hr⟩ := h _ (pushout.inl f i) hj
    refine ⟨pushout.inr f i ≫ r, ?_⟩
    rw [← Category.assoc, ← pushout.condition, Category.assoc, hr, Category.comp_id]

omit [Abelian C] in
/-- Step 3, a direct summand of an injective object. -/
lemma summand {I J : C} (hI : Injective I) (s : J ⟶ I) (r : I ⟶ J) (h : s ≫ r = 𝟙 J) :
    Injective J := by
  refine ⟨fun {A B} f i _ => ?_⟩
  obtain ⟨g, hg⟩ := hI.factors (f ≫ s) i
  exact ⟨g ≫ r, by rw [← Category.assoc, hg, Category.assoc, h, Category.comp_id]⟩

omit [Abelian C] in
/-- Step 3, a product of injective objects: extend each component. -/
lemma product {K : Type w} (I : K → C) (hI : ∀ k, Injective (I k)) (c : Fan I)
    (hc : IsLimit c) : Injective c.pt := by
  refine ⟨fun {A B} f i _ => ?_⟩
  choose g hg using fun k => (hI k).factors (f ≫ c.proj k) i
  refine ⟨Fan.IsLimit.lift hc g, Fan.IsLimit.hom_ext hc _ _ fun k => ?_⟩
  rw [Category.assoc, Fan.IsLimit.fac, hg]

/-- cat.abelian.injectives.proof. Parts (a) and (b); the product is any limit cone of the family,
over an index type of any size. -/
theorem injectives (I : C) :
    [Injective I,
      ∀ S : ShortComplex C, S.ShortExact → HomSequenceExact S I,
      ∀ (X : C) (j : I ⟶ X), Mono j → ∃ r : X ⟶ I, j ≫ r = 𝟙 I].TFAE ∧
    (Injective I → ∀ (J : C) (s : J ⟶ I) (r : I ⟶ J), s ≫ r = 𝟙 J → Injective J) ∧
    (∀ (K : Type w) (F : K → C), (∀ k, Injective (F k)) →
      ∀ c : Fan F, IsLimit c → Injective c.pt) := by
  refine ⟨?_, fun hI J s r h => summand hI s r h, fun K F hF c hc => product F hF c hc⟩
  tfae_have 1 ↔ 2 := injective_iff_homSequence I
  tfae_have 1 ↔ 3 := injective_iff_retraction I
  tfae_finish

end Arche.Lessons.AbelianCategories.Injectives
