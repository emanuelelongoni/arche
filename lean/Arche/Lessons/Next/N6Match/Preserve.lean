import Arche.Lessons.Category.FiniteLimits

/-!
A functor that respects terminal objects and pullback squares respects all finite limits. The proof
follows the construction of a limit: products of two objects over the terminal object, finite products
by one more factor, equalisers along the diagonal, and then one equaliser between two products.

In Lean `f ≫ g` is the prose `g ∘ f`. Categories and functors are Mathlib's. Diagrams, cones and limits
are the textbook conditions of `Arche.Lessons.Category.Universal`: a diagram has an object for each index
and an arrow for each edge. Mathlib's limits and its theorems on preserved limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.Preserve

open CategoryTheory Arche.Lessons.Category.Universal
open Arche.Lessons.Category
open Arche.Lessons.Category.ProductArrows
open Arche.Lessons.Category.TradingLimits (HasPullbacks)
open Arche.Lessons.Category.FiniteLimits (Edge Reads Sends)

universe v u v' u' w t s

/-! ### An isomorphism that respects the legs carries the property along -/

section Carry

variable {A : Type u} [Category.{v} A]

theorem carryProduct {I : Type s} {X : I → A} {P P' : A} {p : ∀ i, P ⟶ X i} {p' : ∀ i, P' ⟶ X i}
    (h : FamilyProduct p) (x : P' ≅ P) (hx : ∀ i, x.hom ≫ p i = p' i) : FamilyProduct p' := by
  intro S a
  obtain ⟨z, hz, only⟩ := h S a
  refine ⟨z ≫ x.inv, fun i => ?_, fun y hy => ?_⟩
  · rw [← hx, Category.assoc, x.inv_hom_id_assoc, hz]
  · rw [← only (y ≫ x.hom) fun i => by rw [Category.assoc, hx, hy], Category.assoc, x.hom_inv_id,
      Category.comp_id]

theorem carryEqualiser {X Y E E' : A} {f g : X ⟶ Y} {e : E ⟶ X} {e' : E' ⟶ X}
    (h : Equaliser e f g) (x : E' ≅ E) (hx : x.hom ≫ e = e') : Equaliser e' f g := by
  refine ⟨by rw [← hx, Category.assoc, h.fork, Category.assoc], fun S k hk => ?_⟩
  obtain ⟨z, hz, only⟩ := h.mediate S k hk
  refine ⟨z ≫ x.inv, ?_, fun y hy => ?_⟩
  · change (z ≫ x.inv) ≫ e' = k
    rw [← hx, Category.assoc, x.inv_hom_id_assoc, hz]
  · rw [← only (y ≫ x.hom) (by change (y ≫ x.hom) ≫ e = k; rw [Category.assoc, hx]; exact hy),
      Category.assoc, x.hom_inv_id, Category.comp_id]

theorem carryLimit {J : Type w} [Quiver.{t} J] {D : Diagram J A} {L L' : A} {l : ∀ j, L ⟶ D.obj j}
    {l' : ∀ j, L' ⟶ D.obj j} (h : Limit D l) (x : L' ≅ L) (hx : ∀ j, x.hom ≫ l j = l' j) :
    Limit D l' := by
  refine ⟨fun {i j} e => by rw [← hx, ← hx, Category.assoc, h.cone e], fun S a ha => ?_⟩
  obtain ⟨z, hz, only⟩ := h.mediate S a ha
  refine ⟨z ≫ x.inv, fun j => ?_, fun y hy => ?_⟩
  · rw [← hx, Category.assoc, x.inv_hom_id_assoc, hz]
  · rw [← only (y ≫ x.hom) fun j => by rw [Category.assoc, hx, hy], Category.assoc, x.hom_inv_id,
      Category.comp_id]

/-- Two equalisers of one pair differ by an isomorphism that respects the arrows. -/
theorem equaliserIso {X Y E E' : A} {f g : X ⟶ Y} {e : E ⟶ X} {e' : E' ⟶ X}
    (h : Equaliser e f g) (h' : Equaliser e' f g) : ∃ x : E' ≅ E, x.hom ≫ e = e' := by
  obtain ⟨x, hx, _⟩ := h.mediate E' e' h'.fork
  obtain ⟨y, hy, _⟩ := h'.mediate E e h.fork
  have hx : x ≫ e = e' := hx
  have hy : y ≫ e' = e := hy
  exact ⟨⟨x, y,
    (h'.mediate E' e' h'.fork).unique (by rw [Category.assoc, hy, hx]) (Category.id_comp _),
    (h.mediate E e h.fork).unique (by rw [Category.assoc, hx, hy]) (Category.id_comp _)⟩, hx⟩

/-- The names of the indices do not matter. -/
theorem renameProduct {I I' : Type s} (r : I ≃ I') {X : I' → A} {P : A} {p : ∀ i, P ⟶ X i}
    (h : FamilyProduct fun i => p (r i)) : FamilyProduct p := by
  intro S a
  obtain ⟨z, hz, only⟩ := h S fun i => a (r i)
  exact ⟨z, r.surjective.forall.mpr hz, fun y hy => only y fun i => hy (r i)⟩

/-- A terminal object is a product of the family without members. -/
theorem noFactor {I : Type s} [IsEmpty I] {X : I → A} {T : A} (h : Terminal T) (p : ∀ i, T ⟶ X i) :
    FamilyProduct p := fun S _ => by
  obtain ⟨z, only⟩ := h S
  exact ⟨z, fun i => isEmptyElim i, fun y _ => only y⟩

end Carry

/-! ### The functor -/

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]

/-- The functor sends terminal objects to terminal objects. -/
def KeepsTerminal (F : C ⥤ A) : Prop := ∀ T : C, Terminal T → Terminal (F.obj T)

/-- The functor sends every pullback square to a pullback square. -/
def KeepsPullbacks (F : C ⥤ A) : Prop :=
  ∀ {X Y Z P : C} (f : X ⟶ Z) (g : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y),
    Pullback f g p q → Pullback (F.map f) (F.map g) (F.map p) (F.map q)

/-- The diagram `F(D)`. -/
def image (F : C ⥤ A) {J : Type w} [Quiver.{t} J] (D : Diagram J C) : Diagram J A :=
  ⟨fun j => F.obj (D.obj j), fun e => F.map (D.map e)⟩

variable {F : C ⥤ A} {One : C}

/-- Step 1. A product of two objects is a pullback over the terminal object, so its image is a
product. -/
theorem binary (one : Terminal One) (hT : KeepsTerminal F) (hF : KeepsPullbacks F) {X Y P : C}
    {p : P ⟶ X} {q : P ⟶ Y} (h : Product p q) : Product (F.map p) (F.map q) := by
  obtain ⟨bx, _⟩ := one X
  obtain ⟨by', _⟩ := one Y
  have square : Pullback bx by' p q := (TradingLimits.overTerminal one bx by' p q).mp h
  exact (TradingLimits.overTerminal (hT One one) _ _ _ _).mpr (hF _ _ _ _ square)

/-- Step 1. The image of a pair is the pair of the images. -/
theorem pair {X Y P S : C} {p : P ⟶ X} {q : P ⟶ Y} (h : Product p q)
    (h' : Product (F.map p) (F.map q)) (a : S ⟶ X) (b : S ⟶ Y) :
    F.map (pairing h a b) = pairing h' (F.map a) (F.map b) :=
  recognise h' (by rw [← F.map_comp, pairing_fst]) (by rw [← F.map_comp, pairing_snd])

/-- Step 2. Every finite family has a product whose image is a product: no factor, and one factor
more. -/
theorem someProduct (one : Terminal One) (all : HasPullbacks C) (hT : KeepsTerminal F)
    (hF : KeepsPullbacks F) (I : Type s) [Finite I] : ∀ X : I → C,
    ∃ (P : C) (p : ∀ i, P ⟶ X i), FamilyProduct p ∧ FamilyProduct fun i => F.map (p i) := by
  induction I using Finite.induction_empty_option with
  | of_equiv r ih =>
    intro X
    obtain ⟨P, p, hp, hFp⟩ := ih fun i => X (r i)
    obtain ⟨p', rfl⟩ : ∃ p' : ∀ i, P ⟶ X i, p = fun i => p' (r i) :=
      ⟨r.piCongrLeft (fun i => P ⟶ X i) p,
        funext fun i => (Equiv.piCongrLeft_apply_apply (fun i => P ⟶ X i) r p i).symm⟩
    exact ⟨P, p', renameProduct r hp, renameProduct r hFp⟩
  | h_empty =>
    intro X
    exact ⟨One, fun i => i.elim, noFactor one _, noFactor (hT One one) _⟩
  | h_option ih =>
    intro X
    obtain ⟨P, p, hp, hFp⟩ := ih fun j => X (some j)
    obtain ⟨Q, r, s, hQ⟩ := TradingLimits.productsExist one all P (X none)
    have first := FiniteProducts.oneMoreFactor hp hQ
    have second := FiniteProducts.oneMoreFactor hFp (binary one hT hF hQ)
    refine ⟨Q, fun | some j => r ≫ p j | none => s, fun S a => ?_, fun S a => ?_⟩
    · obtain ⟨z, hz, only⟩ := first S (fun | some j => a (some j) | none => a none)
      refine ⟨z, ?_, fun y hy => only y ?_⟩
      · rintro (_ | j)
        · exact hz none
        · exact hz (some j)
      · rintro (_ | j)
        · exact hy none
        · exact hy (some j)
    · obtain ⟨z, hz, only⟩ := second S (fun | some j => a (some j) | none => a none)
      refine ⟨z, ?_, fun y hy => only y ?_⟩
      · rintro (_ | j)
        · exact hz none
        · exact (congrArg (z ≫ ·) (F.map_comp r (p j))).trans (hz (some j))
      · rintro (_ | j)
        · exact hy none
        · exact (congrArg (y ≫ ·) (F.map_comp r (p j))).symm.trans (hy (some j))

/-- Step 2. Every product of a finite family is sent to a product. -/
theorem products (one : Terminal One) (all : HasPullbacks C) (hT : KeepsTerminal F)
    (hF : KeepsPullbacks F) {I : Type s} [Finite I] {X : I → C} {P : C} {p : ∀ i, P ⟶ X i}
    (h : FamilyProduct p) : FamilyProduct fun i => F.map (p i) := by
  obtain ⟨P₀, p₀, h₀, hF₀⟩ := someProduct one all hT hF I X
  obtain ⟨x, hx, _⟩ := FamilyProducts.comparison h h₀
  exact carryProduct hF₀ (F.mapIso x) fun i => by rw [F.mapIso_hom, ← F.map_comp, hx]

/-- Step 3. Every equaliser is sent to an equaliser. -/
theorem equalisers (one : Terminal One) (all : HasPullbacks C) (hT : KeepsTerminal F)
    (hF : KeepsPullbacks F) {X Y E : C} {f g : X ⟶ Y} {e : E ⟶ X} (h : Equaliser e f g) :
    Equaliser (F.map e) (F.map f) (F.map g) := by
  -- The equaliser that comes from the pullback along the diagonal.
  obtain ⟨Q, d₁, d₂, hQ⟩ := TradingLimits.productsExist one all Y Y
  obtain ⟨E₀, e₀, q, square⟩ := all (pairing hQ f g) (diagonal hQ)
  have h₀ := (TradingLimits.equaliserFromPullback hQ f g e₀ q square).1
  -- Its image is a pullback along the diagonal of `F(Y)`.
  have hQ' := binary one hT hF hQ
  have square' := hF _ _ _ _ square
  have diag : F.map (diagonal hQ) = diagonal hQ' := by
    unfold diagonal
    rw [pair hQ hQ', F.map_id]
  rw [pair hQ hQ', diag] at square'
  have hF₀ := (TradingLimits.equaliserFromPullback hQ' _ _ _ _ square').1
  -- Every other equaliser differs by an isomorphism.
  obtain ⟨x, hx⟩ := equaliserIso h₀ h
  exact carryEqualiser hF₀ (F.mapIso x) (by rw [F.mapIso_hom, ← F.map_comp, hx])

/-- Step 4. A finite diagram has a limit whose image is a limit. -/
theorem someLimit (one : Terminal One) (all : HasPullbacks C) (hT : KeepsTerminal F)
    (hF : KeepsPullbacks F) {J : Type w} [Quiver.{t} J] [Finite J] [Finite (Edge J)]
    (D : Diagram J C) : ∃ (L : C) (l : ∀ j, L ⟶ D.obj j),
      Limit D l ∧ Limit (image F D) fun j => F.map (l j) := by
  obtain ⟨P, p, hP, _⟩ := someProduct one all hT hF J D.obj
  obtain ⟨Q, q, hQ, _⟩ := someProduct one all hT hF (Edge J) fun e => D.obj e.2.1
  obtain ⟨⟨x, hx, _⟩, ⟨y, hy, _⟩⟩ := FiniteLimits.twoArrows D p hQ
  obtain ⟨L, e, he⟩ := TradingLimits.equalisersExist one all x y
  refine ⟨L, _, FiniteLimits.limitOfEqualiser D hP hQ hx hy he, ?_⟩
  -- The images of the two products are the products for `F(D)`.
  have hP' : FamilyProduct (X := (image F D).obj) fun j => F.map (p j) := products one all hT hF hP
  have hQ' : FamilyProduct (X := fun e : Edge J => (image F D).obj e.2.1) fun e => F.map (q e) :=
    products one all hT hF hQ
  -- The images of the two arrows satisfy the equations there.
  have hx' : Reads (image F D) (fun j => F.map (p j)) (fun e => F.map (q e)) (F.map x) := fun k =>
    (F.map_comp x (q k)).symm.trans (congrArg F.map (hx k))
  have hy' : Sends (image F D) (fun j => F.map (p j)) (fun e => F.map (q e)) (F.map y) := fun k =>
    ((F.map_comp y (q k)).symm.trans (congrArg F.map (hy k))).trans (F.map_comp _ _)
  have result := FiniteLimits.limitOfEqualiser (image F D) hP' hQ' hx' hy'
    (equalisers one all hT hF he)
  have legs : (fun j => F.map (e ≫ p j)) = fun j => F.map e ≫ F.map (p j) :=
    funext fun j => F.map_comp e (p j)
  rw [legs]
  exact result

/-- **cat.match.preserve.proof.** Let `C` have a terminal object and all pullbacks, and let `F` send
terminal objects to terminal objects and pullback squares to pullback squares. Then `F` sends every limit
of a diagram with finitely many indices and edges to a limit of the image of the diagram. Nothing is
assumed about limits in the target category. -/
theorem preserve (F : C ⥤ A) (terminal : ∃ T : C, Terminal T) (all : HasPullbacks C)
    (hT : KeepsTerminal F) (hF : KeepsPullbacks F) {J : Type w} [Quiver.{t} J] [Finite J]
    [Finite (Edge J)] (D : Diagram J C) {L : C} {l : ∀ j, L ⟶ D.obj j} (h : Limit D l) :
    Limit (image F D) fun j => F.map (l j) := by
  obtain ⟨One, one⟩ := terminal
  obtain ⟨L₀, l₀, h₀, hF₀⟩ := someLimit one all hT hF D
  -- Step 5. Two limits differ by an isomorphism that respects the legs.
  obtain ⟨x, y, hx, _, inv, _⟩ := LimitCones.unique h₀ h
  let i : L ≅ L₀ := ⟨x, y, inv.1, inv.2⟩
  exact carryLimit hF₀ (F.mapIso i) fun j =>
    (F.map_comp x (l₀ j)).symm.trans (congrArg F.map (hx j))

end Arche.Lessons.Next.N6Match.Preserve
