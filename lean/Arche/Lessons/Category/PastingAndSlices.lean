import Arche.Lessons.Category.PullbackLaws

/-!
The pullback lemma, pulling back along a composite, and the problem on cutting a rectangle and on
products in a slice (issue 512). In Lean, `f ≫ g` is the prose `g ∘ f`. Pullbacks are those of
`Universal`, and the slice category is the one of `SliceCategories`. Mathlib's pullbacks, its pasting
lemmas and its category `Over` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PastingAndSlices

open CategoryTheory Arche.Lessons.Category.Universal PullbackLaws

universe v u w w' w'' t

section

variable {C : Type u} [Category.{v} C] {L M N X Y Z : C} {f : L ⟶ M} {g : M ⟶ N} {l : L ⟶ X}
  {m : M ⟶ Y} {n : N ⟶ Z} {h : X ⟶ Y} {j : Y ⟶ Z}

/-- cat.pullback-laws.pasting.proof step 1, the first half. It needs only that the square commutes. -/
theorem forth (right : m ≫ j = g ≫ n) {T : C} (c : T ⟶ X) (x : T ⟶ M) (hx : x ≫ m = c ≫ h) :
    (x ≫ g) ≫ n = c ≫ h ≫ j := by
  calc
    (x ≫ g) ≫ n = x ≫ g ≫ n := Category.assoc _ _ _
    _ = x ≫ m ≫ j := by rw [right]
    _ = (x ≫ m) ≫ j := (Category.assoc _ _ _).symm
    _ = (c ≫ h) ≫ j := by rw [hx]
    _ = c ≫ h ≫ j := Category.assoc _ _ _

/-- cat.pullback-laws.pasting.proof step 1. For fixed `c` the arrows to `M` and to `N` correspond. -/
theorem exchange (right : Pullback j n m g) {T : C} (c : T ⟶ X) :
    (∀ x : T ⟶ M, x ≫ m = c ≫ h → (x ≫ g) ≫ n = c ≫ h ≫ j) ∧
    ∀ d : T ⟶ N, d ≫ n = c ≫ h ≫ j → ∃! x : T ⟶ M, x ≫ m = c ≫ h ∧ x ≫ g = d :=
  ⟨forth right.comm c, fun d hd => right.mediate T (c ≫ h) d ((Category.assoc _ _ _).trans hd.symm)⟩

/-- cat.pullback-laws.pasting.proof step 2. The factors are the same. Only the uniqueness half of the
right-hand pullback is used. -/
theorem factors (left : l ≫ h = f ≫ m)
    (only : ∀ (T : C) (a b : T ⟶ M), a ≫ m = b ≫ m → a ≫ g = b ≫ g → a = b)
    {T : C} (c : T ⟶ X) (x : T ⟶ M) (hx : x ≫ m = c ≫ h) (y : T ⟶ L) (hy : y ≫ l = c) :
    y ≫ f = x ↔ y ≫ f ≫ g = x ≫ g := by
  constructor
  · intro e
    rw [← Category.assoc, e]
  · intro e
    have first : (y ≫ f) ≫ m = x ≫ m := by
      calc
        (y ≫ f) ≫ m = y ≫ l ≫ h := by rw [Category.assoc, left]
        _ = c ≫ h := by rw [← Category.assoc, hy]
        _ = x ≫ m := hx.symm
    exact only T (y ≫ f) x first ((Category.assoc _ _ _).trans e)

/-- cat.pullback-laws.pasting.proof step 3. The rectangle commutes. -/
theorem rectangle (left : l ≫ h = f ≫ m) (right : m ≫ j = g ≫ n) : l ≫ h ≫ j = (f ≫ g) ≫ n := by
  calc
    l ≫ h ≫ j = (l ≫ h) ≫ j := (Category.assoc _ _ _).symm
    _ = f ≫ m ≫ j := by rw [left, Category.assoc]
    _ = (f ≫ g) ≫ n := by rw [right, Category.assoc]

/-- cat.pullback-laws.pasting, part 1. -/
theorem paste (right : Pullback j n m g) (left : Pullback h m l f) :
    Pullback (h ≫ j) n l (f ≫ g) := by
  refine ⟨rectangle left.comm right.comm, fun T c d e => ?_⟩
  obtain ⟨x, ⟨hx, hd⟩, _⟩ := (exchange right c).2 d e.symm
  obtain ⟨y, ⟨one, two⟩, only⟩ := left.mediate T c x hx.symm
  have same := factors left.comm right.unique c x hx
  refine ⟨y, ⟨one, ((same y one).mp two).trans hd⟩, fun z hz => ?_⟩
  exact only z ⟨hz.1, (same z hz.1).mpr (hz.2.trans hd.symm)⟩

/-- cat.pullback-laws.pasting, part 2, under the weaker hypothesis of its last remark: the right-hand
square commutes, and two arrows to `M` with the same composites are equal. -/
theorem cancelWeak (right : m ≫ j = g ≫ n)
    (only : ∀ (T : C) (a b : T ⟶ M), a ≫ m = b ≫ m → a ≫ g = b ≫ g → a = b)
    (left : l ≫ h = f ≫ m) (outer : Pullback (h ≫ j) n l (f ≫ g)) : Pullback h m l f := by
  refine ⟨left, fun T c x e => ?_⟩
  obtain ⟨y, ⟨one, two⟩, unique⟩ := outer.mediate T c (x ≫ g) (forth right c x e.symm).symm
  have same := factors left only c x e.symm
  exact ⟨y, ⟨one, (same y one).mpr two⟩, fun z hz => unique z ⟨hz.1, (same z hz.1).mp hz.2⟩⟩

/-- x.cat.pullback-laws.cut-and-slice.solution (a), in its own order. -/
theorem cut (left : l ≫ h = f ≫ m) (right : Pullback j n m g)
    (outer : Pullback (h ≫ j) n l (f ≫ g)) : Pullback h m l f := by
  refine ⟨left, fun T c x e => ?_⟩
  -- There is one.
  have pair : c ≫ h ≫ j = (x ≫ g) ≫ n := (forth right.comm c x e.symm).symm
  obtain ⟨y, ⟨one, two⟩, unique⟩ := outer.mediate T c (x ≫ g) pair
  have first : (y ≫ f) ≫ m = x ≫ m := by
    calc
      (y ≫ f) ≫ m = (y ≫ l) ≫ h := by rw [Category.assoc, ← left, Category.assoc]
      _ = c ≫ h := by rw [one]
      _ = x ≫ m := e
  have second : (y ≫ f) ≫ g = x ≫ g := (Category.assoc _ _ _).trans two
  refine ⟨y, ⟨one, right.unique T _ _ first second⟩, fun z hz => ?_⟩
  -- There is only one.
  exact unique z ⟨hz.1, by rw [← Category.assoc, hz.2]⟩

end

/-- cat.pullback-laws.pasting, the example after the theorem. The set `M` has two elements, and the other
five sets have one. -/
theorem needsRight :
    ∃ (f : PUnit ⟶ Bool) (g : Bool ⟶ PUnit) (m : Bool ⟶ PUnit),
      (∀ x, f x = false) ∧ 𝟙 PUnit ≫ 𝟙 PUnit = f ≫ m ∧ m ≫ 𝟙 PUnit = g ≫ 𝟙 PUnit ∧
      Pullback (C := Type) (𝟙 PUnit ≫ 𝟙 PUnit) (𝟙 PUnit) (𝟙 PUnit) (f ≫ g) ∧
      ¬ Pullback (𝟙 PUnit) m (𝟙 PUnit) f := by
  refine ⟨↾(fun _ => false), ↾(fun _ => PUnit.unit), ↾(fun _ => PUnit.unit), fun _ => rfl, rfl, rfl,
    ?_, fun h => ?_⟩
  · exact ofFunctions (f := id) (g := id) (p := id) (q := id) rfl fun T a b _ =>
      ⟨a, ⟨rfl, rfl⟩, fun _ hm => hm.1⟩
  · -- The function with value 1 and the identity do not factor.
    obtain ⟨x, ⟨_, hx⟩, _⟩ := h.mediate PUnit (𝟙 PUnit) (↾(fun _ => true)) rfl
    exact Bool.noConfusion (types_congr_hom hx PUnit.unit)

/-- cat.pullback-laws.pasting, both parts, the weaker hypothesis for part 2, and the example. -/
theorem pasting :
    (∀ {C : Type u} [Category.{v} C] {L M N X Y Z : C} {f : L ⟶ M} {g : M ⟶ N} {l : L ⟶ X} {m : M ⟶ Y}
      {n : N ⟶ Z} {h : X ⟶ Y} {j : Y ⟶ Z}, l ≫ h = f ≫ m → m ≫ j = g ≫ n → Pullback j n m g →
      (Pullback h m l f → Pullback (h ≫ j) n l (f ≫ g)) ∧
      (Pullback (h ≫ j) n l (f ≫ g) → Pullback h m l f)) ∧
    (∀ {C : Type u} [Category.{v} C] {L M N X Y Z : C} {f : L ⟶ M} {g : M ⟶ N} {l : L ⟶ X} {m : M ⟶ Y}
      {n : N ⟶ Z} {h : X ⟶ Y} {j : Y ⟶ Z}, l ≫ h = f ≫ m → m ≫ j = g ≫ n →
      (∀ (T : C) (a b : T ⟶ M), a ≫ m = b ≫ m → a ≫ g = b ≫ g → a = b) →
      Pullback (h ≫ j) n l (f ≫ g) → Pullback h m l f) ∧
    ∃ (f : PUnit ⟶ Bool) (g : Bool ⟶ PUnit) (m : Bool ⟶ PUnit),
      (∀ x, f x = false) ∧ 𝟙 PUnit ≫ 𝟙 PUnit = f ≫ m ∧ m ≫ 𝟙 PUnit = g ≫ 𝟙 PUnit ∧
      Pullback (C := Type) (𝟙 PUnit ≫ 𝟙 PUnit) (𝟙 PUnit) (𝟙 PUnit) (f ≫ g) ∧
      ¬ Pullback (𝟙 PUnit) m (𝟙 PUnit) f :=
  ⟨fun left right pull => ⟨paste pull, cancelWeak right pull.unique left⟩,
    fun left right only => cancelWeak right only left, needsRight⟩

/-- cat.pullback-laws.in-two-steps.proof, clauses 1 and 2 and the rule for sets. -/
theorem inTwoSteps :
    (∀ {C : Type u} [Category.{v} C] {L M N X Y Z : C} {f : L ⟶ M} {g : M ⟶ N} {l : L ⟶ X} {m : M ⟶ Y}
      {n : N ⟶ Z} {h : X ⟶ Y} {j : Y ⟶ Z}, Pullback j n m g → Pullback h m l f →
      Pullback (h ≫ j) n l (f ≫ g) ∧
      ∀ {L' : C} (l' : L' ⟶ X) (k : L' ⟶ N), Pullback (h ≫ j) n l' k →
        ∃ x : L' ⟶ L, (x ≫ l = l' ∧ x ≫ f ≫ g = k) ∧ IsIso x ∧
          ∀ y : L' ⟶ L, y ≫ l = l' → y ≫ f ≫ g = k → y = x) ∧
    ∀ {X : Type w} {Y : Type w'} {Z : Type w''} (h : X → Y) (j : Y → Z) (N : Set Z),
      (∀ x, x ∈ (j ∘ h) ⁻¹' N ↔ j (h x) ∈ N) ∧ (∀ x, x ∈ h ⁻¹' (j ⁻¹' N) ↔ j (h x) ∈ N) ∧
      (j ∘ h) ⁻¹' N = h ⁻¹' (j ⁻¹' N) := by
  refine ⟨fun right left => ?_, fun h j N => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩⟩
  · -- Step 1. Paste.
    have outer := paste right left
    -- Step 2. Compare.
    exact ⟨outer, fun l' k other => (unique outer other).1⟩
  · ext x
    exact Iff.rfl

open SliceCategories in
/-- x.cat.pullback-laws.cut-and-slice.solution, parts (a) and (b). In (b) the last conjunct says that the
object is forced: whenever `p₁` and `p₂` are triangles out of one object, it is the common composite. -/
theorem cutAndSlice {C : Type u} [Category.{v} C] :
    (∀ {L M N X Y Z : C} {f : L ⟶ M} {g : M ⟶ N} {l : L ⟶ X} {m : M ⟶ Y} {n : N ⟶ Z} {h : X ⟶ Y}
      {j : Y ⟶ Z}, l ≫ h = f ≫ m → m ≫ j = g ≫ n → Pullback j n m g → Pullback (h ≫ j) n l (f ≫ g) →
      Pullback h m l f) ∧
    ∀ {V D₁ D₂ L : C} (d₁ : D₁ ⟶ V) (d₂ : D₂ ⟶ V) (p₁ : L ⟶ D₁) (p₂ : L ⟶ D₂)
      (e : p₁ ≫ d₁ = p₂ ≫ d₂),
      (Product (C := Sl V) (X := ⟨D₁, d₁⟩) (Y := ⟨D₂, d₂⟩) (P := ⟨L, p₁ ≫ d₁⟩)
        (⟨p₁, rfl⟩ : Tri ⟨L, p₁ ≫ d₁⟩ ⟨D₁, d₁⟩) (⟨p₂, e.symm⟩ : Tri ⟨L, p₁ ≫ d₁⟩ ⟨D₂, d₂⟩) ↔
          Pullback d₁ d₂ p₁ p₂) ∧
      ∀ s : L ⟶ V, p₁ ≫ d₁ = s ∧ p₂ ≫ d₂ = s ↔ s = p₁ ≫ d₁ := by
  refine ⟨fun left _ right outer => cut left right outer, fun d₁ d₂ p₁ p₂ e => ⟨?_, fun s => ?_⟩⟩
  · exact ProductExamples.slice_iff _ _ _ _ _
  · exact (ProductExamples.test_data d₁ d₂ p₁ p₂ s).trans ⟨And.right, fun h => ⟨e, h⟩⟩

end Arche.Lessons.Category.PastingAndSlices
