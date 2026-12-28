import Arche.Lessons.Category.TerminalFactors
import Arche.Lessons.Category.Transposes
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
Certificates for `cat.partners.distributive`, `cat.partners.false-brackets` and
`x.cat.partners.brackets`. In Lean, `f ≫ g` is the prose `g ∘ f`. Products, sums, initial objects and
exponentials are the textbook conditions "exactly one arrow such that" of
`Arche.Lessons.Category.Universal` and `Transposes`. Mathlib's limits, currying and distributive
categories are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.Brackets

open CategoryTheory Arche.Lessons.Category.Universal Arche.Lessons.Category.ProductArrows
  Arche.Lessons.Category.Transposes Arche.Lessons.Category

universe v u w

section General

variable {C : Type u} [Category.{v} C]

/-- For every object `K` there is an exponential `K^B`: an object `E` with an evaluation
`E × B → K` that has the universal property. The object `B` is fixed. -/
def Powers (c : Choice C) (B : C) : Prop :=
  ∀ K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev

variable {c : Choice C} {B : C}

/-- Step 1. An arrow `h` out of `(A + A') × B` is known from the pair `h(i × 1)`, `h(i' × 1)`, and every
pair occurs. -/
theorem pairs (hB : Powers c B) {A A' S : C} {i : A ⟶ S} {i' : A' ⟶ S} (hS : Coproduct i i') {K : C}
    (f : c.prod A B ⟶ K) (f' : c.prod A' B ⟶ K) :
    ∃! h : c.prod S B ⟶ K, cross c i B ≫ h = f ∧ cross c i' B ≫ h = f' := by
  obtain ⟨E, ev, hE⟩ := hB K
  -- The transposes of `h(i × 1)` and `h(i' × 1)` are `h♯ i` and `h♯ i'`.
  have turn {X : C} (j : X ⟶ S) (h : c.prod S B ⟶ K) (k : c.prod X B ⟶ K) :
      cross c j B ≫ h = k ↔ j ≫ sharp hE h = sharp hE k := by
    rw [← sharp_comp hE]
    exact ⟨fun e => by rw [e], fun e => by rw [← flat_sharp hE (cross c j B ≫ h), e, flat_sharp hE]⟩
  -- A pair of arrows into `K^B` is an arrow out of the sum.
  obtain ⟨g, ⟨g₁, g₂⟩, only⟩ := hS E (sharp hE f) (sharp hE f')
  refine ⟨flat ev g, ⟨(turn _ _ _).mpr ?_, (turn _ _ _).mpr ?_⟩, fun h hh => ?_⟩
  · rw [sharp_flat hE, g₁]
  · rw [sharp_flat hE, g₂]
  · rw [← only (sharp hE h) ⟨(turn _ _ _).mp hh.1, (turn _ _ _).mp hh.2⟩, flat_sharp hE]

/-- Step 2. Composition with `d` is a bijection on the arrows to every `K`. -/
theorem composition (hB : Powers c B) {A A' S T : C} {i : A ⟶ S} {i' : A' ⟶ S} (hS : Coproduct i i')
    {j : c.prod A B ⟶ T} {j' : c.prod A' B ⟶ T} (hT : Coproduct j j') {d : T ⟶ c.prod S B}
    (h₁ : j ≫ d = cross c i B) (h₂ : j' ≫ d = cross c i' B) (K : C) :
    Function.Bijective fun h : c.prod S B ⟶ K => d ≫ h := by
  -- `h ∘ d` is the pair `(h(i × 1), h(i' × 1))`.
  have read (h : c.prod S B ⟶ K) : j ≫ d ≫ h = cross c i B ≫ h ∧ j' ≫ d ≫ h = cross c i' B ≫ h := by
    rw [← Category.assoc, ← Category.assoc, h₁, h₂]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h k same
    dsimp only at same
    refine (pairs hB hS (cross c i B ≫ k) (cross c i' B ≫ k)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [← (read h).1, same, (read k).1]
    · rw [← (read h).2, same, (read k).2]
  · intro t
    obtain ⟨h, ⟨e₁, e₂⟩, _⟩ := pairs hB hS (j ≫ t) (j' ≫ t)
    exact ⟨h, (hT K (j ≫ t) (j' ≫ t)).unique ⟨(read h).1.trans e₁, (read h).2.trans e₂⟩ ⟨rfl, rfl⟩⟩

/-- Step 3. An arrow with this property is an isomorphism. -/
theorem isIso_of_arrows {X Y : C} (d : X ⟶ Y)
    (bij : ∀ K : C, Function.Bijective fun h : Y ⟶ K => d ≫ h) : IsIso d := by
  obtain ⟨e, he⟩ := (bij X).2 (𝟙 X)
  dsimp only at he
  refine ⟨e, he, (bij Y).1 ?_⟩
  change d ≫ e ≫ d = d ≫ 𝟙 Y
  rw [← Category.assoc, he, Category.id_comp, Category.comp_id]

end General

/-- The products of sets. -/
def setChoice : Choice (Type u) := ⟨fun X Y => X × Y, _, _, setBinary⟩

/-- Every power of sets exists. -/
theorem setPowers (B : Type u) : Powers setChoice B := by
  intro K
  refine ⟨B → K, ↾fun p : (B → K) × B => p.1 p.2, fun A f => ?_⟩
  have value (h : A ⟶ (B → K)) (a : A) (b : B) : cross setChoice h B (a, b) = (h a, b) :=
    setTimes h (𝟙 B) a b
  refine ⟨↾fun a b => f (a, b), ?_, fun h hh => ?_⟩
  · ext ⟨a, b⟩
    exact congrArg (fun p : (B → K) × B => p.1 p.2) (value _ a b)
  · ext a b
    have := ConcreteCategory.congr_hom (hh : cross setChoice h B ≫ _ = f) ((a, b) : A × B)
    exact (congrArg (fun p : (B → K) × B => p.1 p.2) (value h a b)).symm.trans this

theorem setSum (X Y : Type u) :
    Coproduct (P := X ⊕ Y) (↾(Sum.inl : X → X ⊕ Y)) (↾(Sum.inr : Y → X ⊕ Y)) := by
  intro S a b
  refine ⟨↾Sum.elim a b, ⟨rfl, rfl⟩, ?_⟩
  rintro u ⟨rfl, rfl⟩
  ext (x | y) <;> rfl

/-- `cat.partners.distributive`. In a category with products, let `B` have all exponentials `K^B`, let
`S` with `i`, `i'` be a sum of `A` and `A'`, and let `T` with `j`, `j'` be a sum of `A × B` and `A' × B`.
There is exactly one arrow `d : T → S × B` that is `i × 1` on the first part and `i' × 1` on the second,
and it is an isomorphism. The last clause is the count for finite sets. -/
theorem distributive :
    (∀ {C : Type u} [Category.{v} C] (c : Choice C) (B : C), Powers c B →
      ∀ {A A' S T : C} {i : A ⟶ S} {i' : A' ⟶ S} {j : c.prod A B ⟶ T} {j' : c.prod A' B ⟶ T},
        Coproduct i i' → Coproduct j j' →
        (∃! d : T ⟶ c.prod S B, j ≫ d = cross c i B ∧ j' ≫ d = cross c i' B) ∧
        ∀ d : T ⟶ c.prod S B, j ≫ d = cross c i B → j' ≫ d = cross c i' B → IsIso d) ∧
    ∀ a a' b : ℕ, (a + a') * b = a * b + a' * b := by
  have main {C : Type u} [Category.{v} C] (c : Choice C) (B : C) (hB : Powers c B)
      {A A' S T : C} {i : A ⟶ S} {i' : A' ⟶ S} {j : c.prod A B ⟶ T} {j' : c.prod A' B ⟶ T}
      (hS : Coproduct i i') (hT : Coproduct j j') (d : T ⟶ c.prod S B) (h₁ : j ≫ d = cross c i B)
      (h₂ : j' ≫ d = cross c i' B) : IsIso d :=
    isIso_of_arrows d (composition hB hS hT h₁ h₂)
  refine ⟨?_, fun a a' b => ?_⟩
  · intro C _ c B hB A A' S T i i' j j' hS hT
    exact ⟨hT _ _ _, main c B hB hS hT⟩
  -- Count the elements of the two finite sets.
  have hT := setSum (Fin a × Fin b) (Fin a' × Fin b)
  obtain ⟨d, ⟨h₁, h₂⟩, _⟩ := hT _ (cross setChoice (↾(Sum.inl : Fin a → Fin a ⊕ Fin a')) (Fin b))
    (cross setChoice (↾(Sum.inr : Fin a' → Fin a ⊕ Fin a')) (Fin b))
  have iso : IsIso d := isIso_of_arrows d (composition (setPowers (Fin b)) (setSum _ _) hT h₁ h₂)
  have e : (Fin a × Fin b) ⊕ (Fin a' × Fin b) ≃ (Fin a ⊕ Fin a') × Fin b := (asIso d).toEquiv
  simpa using (Fintype.card_congr e).symm

/-! ### The problem -/

section Laws

variable {C : Type u} [Category.{v} C] {c : Choice C} {B : C}

/-- Step 1. Arrows `0 × B → K` correspond to arrows `0 → K^B`. -/
theorem initialTimes (hB : Powers c B) {Z : C} (h0 : Initial Z) : Initial (c.prod Z B) := by
  intro K
  obtain ⟨E, ev, hE⟩ := hB K
  obtain ⟨g, only⟩ := h0 E
  exact ⟨flat ev g, fun f => by rw [← only (sharp hE f), flat_sharp hE]⟩

/-- Step 2. Arrows `A × B → K` correspond to families of arrows `A_j → K^B`. -/
theorem familyTimes (hB : Powers c B) {J : Type w} {A : J → C} {S : C} {i : ∀ j, A j ⟶ S}
    (hS : FamilyCoproduct i) : FamilyCoproduct fun j => cross c (i j) B := by
  intro K f
  obtain ⟨E, ev, hE⟩ := hB K
  -- Clause 3 of the correspondence.
  have transpose (h : c.prod S B ⟶ K) (j : J) :
      sharp hE (cross c (i j) B ≫ h) = i j ≫ sharp hE h := sharp_comp hE _ _
  obtain ⟨g, hg, only⟩ := hS E fun j => sharp hE (f j)
  refine ⟨flat ev g, fun j => ?_, fun h hh => ?_⟩
  · dsimp only
    rw [← flat_comp, hg j, flat_sharp hE]
  · rw [← only (sharp hE h) fun j => by rw [← transpose, hh j], flat_sharp hE]

end Laws

theorem trivialNull (Z : GrpCat.{u}) (hZ : ∀ z : Z, z = 1) : Initial Z ∧ Terminal Z := by
  refine ⟨fun X => ⟨GrpCat.ofHom 1, fun g => ?_⟩, fun X => ⟨GrpCat.ofHom 1, fun g => ?_⟩⟩
  · ext z
    rw [hZ z, map_one, map_one]
  · ext x
    exact (hZ _).trans (hZ _).symm

/-- Step 3, first half. If all powers with exponent `B` exist, then `B` has one element. -/
theorem onlyTrivial (c : Choice GrpCat.{u}) (B : GrpCat.{u}) (hB : Powers c B) (b : B) : b = 1 := by
  obtain ⟨start, stop⟩ := trivialNull (GrpCat.of PUnit.{u + 1}) fun _ => rfl
  have first := initialTimes hB start
  -- `0 × B` is isomorphic to `B`.
  let back : B ⟶ c.prod (GrpCat.of PUnit.{u + 1}) B := pairing (c.binary _ _) (GrpCat.ofHom 1) (𝟙 B)
  have one : back ≫ c.snd _ B = 𝟙 B := pairing_snd _ _ _
  have two : c.snd _ B ≫ back = 𝟙 _ := by
    obtain ⟨_, only⟩ := first (c.prod (GrpCat.of PUnit.{u + 1}) B)
    rw [only (c.snd _ B ≫ back), only (𝟙 _)]
  -- So `B` is initial, and the identity is the trivial homomorphism.
  have same (f g : B ⟶ B) : f = g := by
    obtain ⟨_, only⟩ := first B
    have h : c.snd (GrpCat.of PUnit.{u + 1}) B ≫ f = c.snd _ B ≫ g := (only _).trans (only _).symm
    rw [← Category.id_comp f, ← one, Category.assoc, h, ← Category.assoc, one, Category.id_comp]
  exact ConcreteCategory.congr_hom (same (𝟙 B) (GrpCat.ofHom 1)) b

/-- Step 3, second half. If `B` has one element, then `K` with the projection is a power. -/
theorem trivialPowers (c : Choice GrpCat.{u}) (B : GrpCat.{u}) (hB : ∀ b : B, b = 1) (K : GrpCat.{u}) :
    IsExp c (c.fst K B) := by
  have stop := (trivialNull B hB).2
  intro A f
  -- `A × B` is isomorphic to `A` by the projection.
  let back : A ⟶ c.prod A B := pairing (c.binary A B) (𝟙 A) (GrpCat.ofHom 1)
  have one : back ≫ c.fst A B = 𝟙 A := pairing_fst _ _ _
  have two : c.fst A B ≫ back = 𝟙 _ := by
    apply Arche.PairCodes.sameReadings (c.binary A B)
    · rw [Category.assoc, one, Category.comp_id, Category.id_comp]
    · obtain ⟨_, only⟩ := stop (c.prod A B)
      exact (only _).trans (only _).symm
  refine ⟨back ≫ f, ?_, fun h hh => ?_⟩
  · dsimp only
    rw [cross_fst, ← Category.assoc, two, Category.id_comp]
  · dsimp only at hh
    rw [← hh, cross_fst, ← Category.assoc, one, Category.id_comp]

/-- `x.cat.partners.brackets.solution`. (a) `0 × B` is initial. (b) A sum of any family, times `B`, is
the sum of the products. (c) The group with one element is initial, and exactly the groups `B` with one
element have all exponentials `K^B`, for every choice of the products of groups. -/
theorem brackets :
    (∀ {C : Type u} [Category.{v} C] (c : Choice C) (B : C), Powers c B →
      (∀ Z : C, Initial Z → Initial (c.prod Z B)) ∧
      ∀ {J : Type w} {A : J → C} {S : C} {i : ∀ j, A j ⟶ S}, FamilyCoproduct i →
        FamilyCoproduct fun j => cross c (i j) B) ∧
    (∀ Z : GrpCat.{u}, (∀ z : Z, z = 1) → Initial Z) ∧
    ∀ (c : Choice GrpCat.{u}) (B : GrpCat.{u}), Powers c B ↔ ∀ b : B, b = 1 :=
  ⟨fun _ _ hB => ⟨fun _ => initialTimes hB, familyTimes hB⟩, fun Z hZ => (trivialNull Z hZ).1,
    fun c B => ⟨onlyTrivial c B, fun hB K => ⟨K, _, trivialPowers c B hB K⟩⟩⟩

end Arche.Lessons.Next.N6Partners.Brackets
