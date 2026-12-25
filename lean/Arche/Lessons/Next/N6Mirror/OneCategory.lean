import Arche.Lessons.Next.N6Mirror.ClosedClasses
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
A sentence that is true for sets while its dual is false for sets:
cat.mirror.false-one-category.witness. The distributive law is written as one sentence of the formal
language of `FormalDuality`, and the mirror image is its formal dual. In Lean `f ≫ g` is the prose
`g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.OneCategory

open CategoryTheory Opposite
open Arche.Lessons.Category Arche.Lessons.Category.FormalDuality
open Arche.Lessons.Category.IsomorphismRules (Arr)
open Arche.Lessons.Category.ArrowsOnly (IsComp)
open ClosedClasses (sentenceReading)

universe u v

/-! ### The sentence -/

section Language
variable {n m : ℕ}

/-- "The arrows f and g are the projections of a product": they have one source, and for all a, b with
one source and the right targets there is exactly one u with f ∘ u = a and g ∘ u = b. -/
def product (f g : Fin m) : Formula n m :=
  .and (.eqObj (.src f) (.src g)) (.allArr (.allArr (.imp
    (.and (.eqObj (.src 1) (.src 0))
      (.and (.eqObj (.tar 1) (.tar f.succ.succ)) (.eqObj (.tar 0) (.tar g.succ.succ))))
    (.exArr (.and (.and (.comp 0 f.succ.succ.succ 2) (.comp 0 g.succ.succ.succ 1))
      (.allArr (.imp
        (.and (.comp 0 f.succ.succ.succ.succ 3) (.comp 0 g.succ.succ.succ.succ 2))
        (.eqArr 0 1))))))))

/-- "The arrows f and g are the inclusions of a sum": all arrows are turned round. -/
def sum (f g : Fin m) : Formula n m := (product f g).op

/-- "f is an isomorphism". -/
def iso (f : Fin m) : Formula n m := .exArr (.exArr (.exArr
  (.and (.and (.comp f.succ.succ.succ 2 1) (.ident 1 (.src f.succ.succ.succ)))
    (.and (.comp 2 f.succ.succ.succ 0) (.ident 0 (.tar f.succ.succ.succ))))))

end Language

/-- The distributive law. The arrows 0, 1 are the projections of `A × B`, 2, 3 those of `A × C`, and
4, 5 the inclusions into `B + C`. The arrows 6, 7 are the projections of `A × (B + C)`, and 8, 9 the
inclusions into `(A × B) + (A × C)`. The arrow 10 goes from the last sum to the last product, 11 and
12 are its restrictions to the summands, and 13, 14 are the composites of a projection with an
inclusion. -/
def law : Sentence := close (n := 0) (m := 15) (.imp
  (.and (.and (.and (product 0 1) (product 2 3)) (.and (sum 4 5) (.and (product 6 7) (sum 8 9))))
    (.and (.and (.comp 8 10 11) (.comp 9 10 12))
      (.and (.and (.comp 11 6 0) (.and (.comp 1 4 13) (.comp 11 7 13)))
        (.and (.comp 12 6 2) (.and (.comp 3 5 14) (.comp 12 7 14))))))
  (iso 10))

section Reading
variable (C : Type u) [Category.{v} C]

/-- The law in the usual words: `d : (A × B) + (A × C) ⟶ A × (B + C)`, which is `1_A` times an
inclusion on each summand, is an isomorphism, whichever products and sums are taken. -/
def Distributes : Prop :=
  ∀ {A B D P Q S R T : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B) (q₁ : Q ⟶ A) (q₂ : Q ⟶ D)
    (i : B ⟶ S) (j : D ⟶ S) (r₁ : R ⟶ A) (r₂ : R ⟶ S) (k₁ : P ⟶ T) (k₂ : Q ⟶ T) (d : T ⟶ R),
    Universal.Product p₁ p₂ → Universal.Product q₁ q₂ → Universal.Coproduct i j →
    Universal.Product r₁ r₂ → Universal.Coproduct k₁ k₂ →
    (k₁ ≫ d) ≫ r₁ = p₁ → (k₁ ≫ d) ≫ r₂ = p₂ ≫ i →
    (k₂ ≫ d) ≫ r₁ = q₁ → (k₂ ≫ d) ≫ r₂ = q₂ ≫ j → IsIso d

/-- The mirror image: `d : A + (B × C) ⟶ (A + B) × (A + C)`, whose two components are `1_A` plus a
projection, is an isomorphism. -/
def MirrorDistributes : Prop :=
  ∀ {A B D P Q S R T : C} (p₁ : A ⟶ P) (p₂ : B ⟶ P) (q₁ : A ⟶ Q) (q₂ : D ⟶ Q)
    (i : S ⟶ B) (j : S ⟶ D) (r₁ : A ⟶ R) (r₂ : S ⟶ R) (k₁ : T ⟶ P) (k₂ : T ⟶ Q) (d : R ⟶ T),
    Universal.Coproduct p₁ p₂ → Universal.Coproduct q₁ q₂ → Universal.Product i j →
    Universal.Coproduct r₁ r₂ → Universal.Product k₁ k₂ →
    r₁ ≫ d ≫ k₁ = p₁ → r₂ ≫ d ≫ k₁ = i ≫ p₂ →
    r₁ ≫ d ≫ k₂ = q₁ → r₂ ≫ d ≫ k₂ = j ≫ q₂ → IsIso d

variable {C}

theorem arr_inj {A B : C} {f g : A ⟶ B} (h : (⟨A, B, f⟩ : Arr C) = ⟨A, B, g⟩) : f = g :=
  eq_of_heq (Arr.mk.inj h).2.2

theorem comp_iff {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D) :
    IsComp ⟨A, B, f⟩ ⟨B, D, g⟩ ⟨A, D, h⟩ ↔ f ≫ g = h :=
  ⟨fun c => arr_inj ((IsComp.mk f g).single c), fun e => e ▸ .mk f g⟩

/-- The formula `product` says that two arrows are the projections of a product. -/
theorem sat_product {n m : ℕ} (f g : Fin m) (o : Fin n → C) (a : Fin m → Arr C) :
    TrueIn C (product f g) o a ↔ ∃ (P X Y : C) (p : P ⟶ X) (q : P ⟶ Y),
      a f = ⟨P, X, p⟩ ∧ a g = ⟨P, Y, q⟩ ∧ Universal.Product p q := by
  change ((a f).src = (a g).src ∧ ∀ s t : Arr C,
    (s.src = t.src ∧ s.tar = (a f).tar ∧ t.tar = (a g).tar) →
    ∃ w : Arr C, (IsComp w (a f) s ∧ IsComp w (a g) t) ∧
      ∀ w' : Arr C, IsComp w' (a f) s ∧ IsComp w' (a g) t → w' = w) ↔ _
  generalize a f = F, a g = G
  constructor
  · obtain ⟨P, X, p⟩ := F
    obtain ⟨P', Y, q⟩ := G
    rintro ⟨same, h⟩
    obtain rfl : P = P' := same
    refine ⟨P, X, Y, p, q, rfl, rfl, fun S s t => ?_⟩
    obtain ⟨⟨S', P', w⟩, ⟨c, d⟩, only⟩ := h ⟨S, X, s⟩ ⟨S, Y, t⟩ ⟨rfl, rfl, rfl⟩
    obtain rfl : P' = P := c.ends.1
    obtain rfl : S = S' := c.ends.2.1
    refine ⟨w, ⟨(comp_iff _ _ _).mp c, (comp_iff _ _ _).mp d⟩, fun w' hw' => ?_⟩
    exact arr_inj (only ⟨S, P', w'⟩ ⟨(comp_iff _ _ _).mpr hw'.1, (comp_iff _ _ _).mpr hw'.2⟩)
  · rintro ⟨P, X, Y, p, q, rfl, rfl, h⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨S, X', s⟩ ⟨S', Y', t⟩ ⟨e₁, e₂, e₃⟩
    obtain rfl : S = S' := e₁
    obtain rfl : X' = X := e₂
    obtain rfl : Y' = Y := e₃
    obtain ⟨w, ⟨hs, ht⟩, only⟩ := h S s t
    refine ⟨⟨S, P, w⟩, ⟨(comp_iff _ _ _).mpr hs, (comp_iff _ _ _).mpr ht⟩, ?_⟩
    rintro ⟨S', P', w'⟩ ⟨c, d⟩
    obtain rfl : P' = P := c.ends.1
    obtain rfl : S = S' := c.ends.2.1
    exact congrArg (Arr.mk _ _) (only w' ⟨(comp_iff _ _ _).mp c, (comp_iff _ _ _).mp d⟩)

/-- Turning the arrows round exchanges sum and product. -/
theorem productIsCoSum {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) :
    Universal.Product p q ↔ Universal.Coproduct p.op q.op := by
  constructor
  · rintro h ⟨S⟩ a b
    obtain ⟨w, ⟨ha, hb⟩, only⟩ := h S a.unop b.unop
    exact ⟨w.op, ⟨Quiver.Hom.unop_inj ha, Quiver.Hom.unop_inj hb⟩, fun w' hw =>
      Quiver.Hom.unop_inj (only w'.unop ⟨Quiver.Hom.op_inj hw.1, Quiver.Hom.op_inj hw.2⟩)⟩
  · intro h S a b
    obtain ⟨w, ⟨ha, hb⟩, only⟩ := h (op S) a.op b.op
    exact ⟨w.unop, ⟨Quiver.Hom.op_inj ha, Quiver.Hom.op_inj hb⟩, fun w' hw =>
      Quiver.Hom.op_inj (only w'.op ⟨Quiver.Hom.unop_inj hw.1, Quiver.Hom.unop_inj hw.2⟩)⟩

/-- The formula `sum` says that two arrows are the inclusions of a sum: read it in the opposite. -/
theorem sat_sum {n m : ℕ} (f g : Fin m) (o : Fin n → C) (a : Fin m → Arr C) :
    TrueIn C (sum f g) o a ↔ ∃ (P X Y : C) (p : X ⟶ P) (q : Y ⟶ P),
      a f = ⟨X, P, p⟩ ∧ a g = ⟨Y, P, q⟩ ∧ Universal.Coproduct p q := by
  refine ((oppositeReading C (product f g) o a).1.symm.trans (sat_product f g _ _)).trans ?_
  constructor
  · rintro ⟨⟨P⟩, ⟨X⟩, ⟨Y⟩, p, q, hf, hg, h⟩
    exact ⟨P, X, Y, p.unop, q.unop, star_injective C hf, star_injective C hg,
      (coproductIsCoProduct p.unop q.unop).mpr h⟩
  · rintro ⟨P, X, Y, p, q, hf, hg, h⟩
    refine ⟨op P, op X, op Y, p.op, q.op, ?_, ?_, (coproductIsCoProduct p q).mp h⟩
    · rw [hf]; rfl
    · rw [hg]; rfl

/-- The formula `iso` says that an arrow is an isomorphism. -/
theorem sat_iso {n m : ℕ} (f : Fin m) (o : Fin n → C) (a : Fin m → Arr C) :
    TrueIn C (iso f) o a ↔ IsIso (a f).hom := by
  change (∃ g e e' : Arr C, (IsComp (a f) g e ∧ e = Arr.one (a f).src) ∧
    (IsComp g (a f) e' ∧ e' = Arr.one (a f).tar)) ↔ _
  generalize a f = F
  obtain ⟨A, B, f⟩ := F
  constructor
  · rintro ⟨⟨B', A', g⟩, e, e', ⟨c, rfl⟩, ⟨d, rfl⟩⟩
    obtain rfl : B = B' := c.ends.1
    obtain rfl : A' = A := d.ends.1
    exact ⟨g, (comp_iff _ _ _).mp c, (comp_iff _ _ _).mp d⟩
  · rintro ⟨g, c, d⟩
    exact ⟨⟨B, A, g⟩, _, _, ⟨(comp_iff f g (𝟙 A)).mpr c, rfl⟩, ⟨(comp_iff g f (𝟙 B)).mpr d, rfl⟩⟩

/-- The formal sentence says what it should. -/
theorem law_iff : Holds (ofCategory C) law ↔ Distributes C := by
  refine (holds_close _ _).trans ⟨fun h => ?_, fun h o a => ?_⟩
  · intro A B D P Q S R T p₁ p₂ q₁ q₂ i j r₁ r₂ k₁ k₂ d hp hq hs hr hk e₁ e₂ e₃ e₄
    exact (sat_iso 10 _ _).mp (h Fin.elim0
      ![⟨P, A, p₁⟩, ⟨P, B, p₂⟩, ⟨Q, A, q₁⟩, ⟨Q, D, q₂⟩, ⟨B, S, i⟩, ⟨D, S, j⟩, ⟨R, A, r₁⟩,
        ⟨R, S, r₂⟩, ⟨P, T, k₁⟩, ⟨Q, T, k₂⟩, ⟨T, R, d⟩, ⟨P, R, k₁ ≫ d⟩, ⟨Q, R, k₂ ≫ d⟩,
        ⟨P, S, p₂ ≫ i⟩, ⟨Q, S, q₂ ≫ j⟩]
      ⟨⟨⟨(sat_product 0 1 _ _).mpr ⟨_, _, _, _, _, rfl, rfl, hp⟩,
          (sat_product 2 3 _ _).mpr ⟨_, _, _, _, _, rfl, rfl, hq⟩⟩,
        (sat_sum 4 5 _ _).mpr ⟨_, _, _, _, _, rfl, rfl, hs⟩,
        (sat_product 6 7 _ _).mpr ⟨_, _, _, _, _, rfl, rfl, hr⟩,
        (sat_sum 8 9 _ _).mpr ⟨_, _, _, _, _, rfl, rfl, hk⟩⟩,
        ⟨.mk k₁ d, .mk k₂ d⟩,
        ⟨(comp_iff _ _ _).mpr e₁, .mk p₂ i, (comp_iff _ _ _).mpr e₂⟩,
        (comp_iff _ _ _).mpr e₃, .mk q₂ j, (comp_iff _ _ _).mpr e₄⟩)
  · rintro ⟨⟨⟨hp, hq⟩, hs, hr, hk⟩, ⟨c₁, c₂⟩, ⟨c₃, c₄, c₅⟩, c₆, c₇, c₈⟩
    refine (sat_iso 10 _ _).mpr ?_
    obtain ⟨P, A, B, p₁, p₂, a0, a1, hp⟩ := (sat_product 0 1 _ _).mp hp
    obtain ⟨Q, A', D, q₁, q₂, a2, a3, hq⟩ := (sat_product 2 3 _ _).mp hq
    obtain ⟨S, B', D', i, j, a4, a5, hs⟩ := (sat_sum 4 5 _ _).mp hs
    obtain ⟨R, A'', S', r₁, r₂, a6, a7, hr⟩ := (sat_product 6 7 _ _).mp hr
    obtain ⟨T, P', Q', k₁, k₂, a8, a9, hk⟩ := (sat_sum 8 9 _ _).mp hk
    replace c₁ : IsComp (a 8) (a 10) (a 11) := c₁
    replace c₂ : IsComp (a 9) (a 10) (a 12) := c₂
    replace c₃ : IsComp (a 11) (a 6) (a 0) := c₃
    replace c₄ : IsComp (a 1) (a 4) (a 13) := c₄
    replace c₅ : IsComp (a 11) (a 7) (a 13) := c₅
    replace c₆ : IsComp (a 12) (a 6) (a 2) := c₆
    replace c₇ : IsComp (a 3) (a 5) (a 14) := c₇
    replace c₈ : IsComp (a 12) (a 7) (a 14) := c₈
    rw [a8] at c₁
    rw [a9] at c₂
    rw [a6, a0] at c₃
    rw [a1, a4] at c₄
    rw [a7] at c₅
    rw [a6, a2] at c₆
    rw [a3, a5] at c₇
    rw [a7] at c₈
    generalize a 10 = d, a 11 = s, a 12 = t, a 13 = x, a 14 = y at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ ⊢
    obtain ⟨T', R', d⟩ := d
    obtain rfl : T = T' := c₁.ends.1
    obtain rfl := (IsComp.mk k₁ d).single c₁
    obtain rfl := (IsComp.mk k₂ d).single c₂
    obtain rfl : R' = R := c₃.ends.1
    obtain rfl : P = P' := c₃.ends.2.1
    obtain rfl : A = A'' := c₃.ends.2.2
    obtain rfl : Q = Q' := c₆.ends.2.1
    obtain rfl : A' = A := c₆.ends.2.2
    obtain rfl : B = B' := c₄.ends.1
    obtain rfl : D = D' := c₇.ends.1
    obtain rfl := (IsComp.mk p₂ i).single c₄
    obtain rfl := (IsComp.mk q₂ j).single c₇
    obtain rfl : S = S' := c₅.ends.2.2
    exact h p₁ p₂ q₁ q₂ i j r₁ r₂ k₁ k₂ d hp hq hs hr hk ((comp_iff _ _ _).mp c₃)
      ((comp_iff _ _ _).mp c₅) ((comp_iff _ _ _).mp c₆) ((comp_iff _ _ _).mp c₈)

/-- Turn the arrows round: the formal dual of the law is the mirror image. -/
theorem law_op_iff : Holds (ofCategory C) law.op ↔ MirrorDistributes C := by
  refine ((sentenceReading C law).symm.trans law_iff).trans ⟨fun h => ?_, fun h => ?_⟩
  · intro A B D P Q S R T p₁ p₂ q₁ q₂ i j r₁ r₂ k₁ k₂ d hp hq hs hr hk e₁ e₂ e₃ e₄
    exact (isoNotions d).2.mpr (h p₁.op p₂.op q₁.op q₂.op i.op j.op r₁.op r₂.op k₁.op k₂.op d.op
      ((coproductIsCoProduct _ _).mp hp) ((coproductIsCoProduct _ _).mp hq)
      ((productIsCoSum _ _).mp hs) ((coproductIsCoProduct _ _).mp hr) ((productIsCoSum _ _).mp hk)
      (Quiver.Hom.unop_inj e₁) (Quiver.Hom.unop_inj e₂)
      (Quiver.Hom.unop_inj e₃) (Quiver.Hom.unop_inj e₄))
  · intro A B D P Q S R T p₁ p₂ q₁ q₂ i j r₁ r₂ k₁ k₂ d hp hq hs hr hk e₁ e₂ e₃ e₄
    exact (isoNotions d.unop).2.mp (h p₁.unop p₂.unop q₁.unop q₂.unop i.unop j.unop r₁.unop
      r₂.unop k₁.unop k₂.unop d.unop
      ((coproductIsCoProduct p₁.unop p₂.unop).mpr hp)
      ((coproductIsCoProduct q₁.unop q₂.unop).mpr hq)
      ((productIsCoSum i.unop j.unop).mpr hs) ((coproductIsCoProduct r₁.unop r₂.unop).mpr hr)
      ((productIsCoSum k₁.unop k₂.unop).mpr hk)
      (Quiver.Hom.op_inj e₁) (Quiver.Hom.op_inj e₂)
      (Quiver.Hom.op_inj e₃) (Quiver.Hom.op_inj e₄))

/-- The arrow of the law always exists, and it is the only one with the four equations. So the law is
not true for want of an arrow. -/
theorem arrowExists {A B D P Q S R T : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B) (q₁ : Q ⟶ A) (q₂ : Q ⟶ D)
    (i : B ⟶ S) (j : D ⟶ S) (r₁ : R ⟶ A) (r₂ : R ⟶ S) (k₁ : P ⟶ T) (k₂ : Q ⟶ T)
    (hr : Universal.Product r₁ r₂) (hk : Universal.Coproduct k₁ k₂) :
    ∃! d : T ⟶ R, ((k₁ ≫ d) ≫ r₁ = p₁ ∧ (k₁ ≫ d) ≫ r₂ = p₂ ≫ i) ∧
      ((k₂ ≫ d) ≫ r₁ = q₁ ∧ (k₂ ≫ d) ≫ r₂ = q₂ ≫ j) := by
  obtain ⟨s, hs, onlyS⟩ := hr P p₁ (p₂ ≫ i)
  obtain ⟨t, ht, onlyT⟩ := hr Q q₁ (q₂ ≫ j)
  obtain ⟨d, ⟨ds, dt⟩, only⟩ := hk R s t
  refine ⟨d, ⟨ds.symm ▸ hs, dt.symm ▸ ht⟩, fun d' h => only d' ⟨onlyS _ h.1, onlyT _ h.2⟩⟩

end Reading

/-! ### Products and sums of sets -/

/-- An element of a product of sets is a pair. -/
theorem pairs {X Y P : Type u} {p : P ⟶ X} {q : P ⟶ Y} (h : Universal.Product p q) (x : X)
    (y : Y) : ∃! z : P, p z = x ∧ q z = y := by
  obtain ⟨w, ⟨hx, hy⟩, only⟩ := h PUnit (TypeCat.ofHom fun _ => x) (TypeCat.ofHom fun _ => y)
  refine ⟨w PUnit.unit, ⟨congrArg (fun g => g PUnit.unit) hx, congrArg (fun g => g PUnit.unit) hy⟩,
    fun z hz => ?_⟩
  have same := only (TypeCat.ofHom fun _ => z)
    ⟨by ext; exact hz.1, by ext; exact hz.2⟩
  exact congrArg (fun g => g PUnit.unit) same

/-- The disjoint union is a sum of sets, and the set of pairs a product. -/
theorem standard (X Y : Type u) :
    Universal.Coproduct (TypeCat.ofHom (Sum.inl : X → X ⊕ Y)) (TypeCat.ofHom (Sum.inr : Y → X ⊕ Y)) ∧
    Universal.Product (TypeCat.ofHom (Prod.fst : X × Y → X))
      (TypeCat.ofHom (Prod.snd : X × Y → Y)) := by
  constructor
  · intro S a b
    refine ⟨TypeCat.ofHom (Sum.elim a b), ⟨rfl, rfl⟩, ?_⟩
    rintro w ⟨rfl, rfl⟩
    ext z
    cases z <;> rfl
  · intro S a b
    refine ⟨TypeCat.ofHom fun s => (a s, b s), ⟨rfl, rfl⟩, ?_⟩
    rintro w ⟨rfl, rfl⟩
    rfl

/-- An element of a sum of sets lies in exactly one summand, and comes from one element there. -/
theorem summands {X Y S : Type u} {i : X ⟶ S} {j : Y ⟶ S} (h : Universal.Coproduct i j) :
    (∀ z, (∃ x, i x = z) ∨ ∃ y, j y = z) ∧ (∀ x x', i x = i x' → x = x') ∧
    (∀ y y', j y = j y' → y = y') ∧ ∀ x y, i x ≠ j y := by
  -- Compare with the disjoint union.
  obtain ⟨w, ⟨hi, hj⟩, _⟩ := h (X ⊕ Y) (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)
  have wi (x : X) : w (i x) = Sum.inl x := congrArg (fun g => g x) hi
  have wj (y : Y) : w (j y) = Sum.inr y := congrArg (fun g => g y) hj
  let back : X ⊕ Y ⟶ S := TypeCat.ofHom (Sum.elim i j)
  have round : w ≫ back = 𝟙 S := (h S i j).unique
    ⟨by ext x; change Sum.elim i j (w (i x)) = i x; rw [wi]; rfl,
      by ext y; change Sum.elim i j (w (j y)) = j y; rw [wj]; rfl⟩
    ⟨Category.comp_id i, Category.comp_id j⟩
  refine ⟨fun z => ?_, fun x x' e => ?_, fun y y' e => ?_, fun x y e => ?_⟩
  · have hz : Sum.elim i j (w z) = z := congrArg (fun g => g z) round
    rcases hw : w z with x | y
    · rw [hw] at hz; exact Or.inl ⟨x, hz⟩
    · rw [hw] at hz; exact Or.inr ⟨y, hz⟩
  · exact Sum.inl_injective ((wi x).symm.trans ((congrArg w e).trans (wi x')))
  · exact Sum.inr_injective ((wj y).symm.trans ((congrArg w e).trans (wj y')))
  · exact Sum.inl_ne_inr ((wi x).symm.trans ((congrArg w e).trans (wj y)))

/-- Step 1. The law is true for sets: a pair `(a, z)` comes from exactly one element of exactly one
summand. -/
theorem setsDistribute : Distributes (Type u) := by
  intro A B D P Q S R T p₁ p₂ q₁ q₂ i j r₁ r₂ k₁ k₂ d hp hq hs hr hk e₁ e₂ e₃ e₄
  have first₁ (x : P) : r₁ (d (k₁ x)) = p₁ x := congrArg (fun g => g x) e₁
  have first₂ (x : P) : r₂ (d (k₁ x)) = i (p₂ x) := congrArg (fun g => g x) e₂
  have second₁ (y : Q) : r₁ (d (k₂ y)) = q₁ y := congrArg (fun g => g y) e₃
  have second₂ (y : Q) : r₂ (d (k₂ y)) = j (q₂ y) := congrArg (fun g => g y) e₄
  obtain ⟨inOne, iInj, jInj, apart⟩ := summands hs
  refine (isIso_iff_bijective d).mpr ⟨fun t t' same => ?_, fun r => ?_⟩
  · -- At most one element of one summand is sent to a pair.
    have one : r₁ (d t) = r₁ (d t') := congrArg r₁ same
    have two : r₂ (d t) = r₂ (d t') := congrArg r₂ same
    rcases (summands hk).1 t with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases (summands hk).1 t' with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [first₁, first₁] at one
      rw [first₂, first₂] at two
      exact congrArg k₁ ((pairs hp (p₁ x') (p₂ x')).unique ⟨one, iInj _ _ two⟩ ⟨rfl, rfl⟩)
    · rw [first₂, second₂] at two
      exact (apart _ _ two).elim
    · rw [first₂, second₂] at two
      exact (apart _ _ two.symm).elim
    · rw [second₁, second₁] at one
      rw [second₂, second₂] at two
      exact congrArg k₂ ((pairs hq (q₁ y') (q₂ y')).unique ⟨one, jInj _ _ two⟩ ⟨rfl, rfl⟩)
  · -- The second component of the pair `r` lies in one of the two summands.
    rcases inOne (r₂ r) with ⟨b, hb⟩ | ⟨c, hc⟩
    · obtain ⟨x, ⟨hx₁, hx₂⟩, _⟩ := pairs hp (r₁ r) b
      refine ⟨k₁ x, (pairs hr (r₁ r) (r₂ r)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩
      · rw [first₁, hx₁]
      · rw [first₂, hx₂, hb]
    · obtain ⟨y, ⟨hy₁, hy₂⟩, _⟩ := pairs hq (r₁ r) c
      refine ⟨k₂ y, (pairs hr (r₁ r) (r₂ r)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩
      · rw [second₁, hy₁]
      · rw [second₂, hy₂, hc]

/-- A set with one element. -/
abbrev Pt : Type u := PUnit

/-- The arrow `A + (B × C) ⟶ (A + B) × (A + C)` for three sets with one element. -/
def spread : Pt.{u} ⊕ (Pt.{u} × Pt.{u}) ⟶ (Pt.{u} ⊕ Pt.{u}) × (Pt.{u} ⊕ Pt.{u}) :=
  TypeCat.ofHom fun z => (Sum.map id Prod.fst z, Sum.map id Prod.snd z)

/-- Step 2, the numbers. The source has `1 + 1 · 1 = 2` elements and the target `2 · 2 = 4`. -/
theorem sizes : Nat.card (Pt.{u} ⊕ (Pt.{u} × Pt.{u})) = 2 ∧
    Nat.card ((Pt.{u} ⊕ Pt.{u}) × (Pt.{u} ⊕ Pt.{u})) = 4 := by
  simp

/-- Step 2. The mirror image is false for sets with one element. -/
theorem setsMirror : ¬ MirrorDistributes (Type u) := by
  intro h
  have isomorphism : IsIso spread.{u} := h (A := Pt) (B := Pt) (D := Pt) _ _ _ _ _ _ _ _ _ _ spread
    (standard Pt Pt).1 (standard Pt Pt).1 (standard Pt Pt).2
    (standard Pt (Pt × Pt)).1 (standard (Pt ⊕ Pt) (Pt ⊕ Pt)).2 rfl rfl rfl rfl
  have equal := Nat.card_eq_of_bijective _ ((isIso_iff_bijective spread.{u}).mp isomorphism)
  rw [sizes.1, sizes.2] at equal
  exact absurd equal (by decide)

/-- cat.mirror.false-one-category.witness. The claim is false: the sentence `law` is true for sets
and its dual is not. The middle clauses say what the two sentences mean in a category. -/
theorem oneCategory :
    (∀ (C : Type u) [Category.{v} C], (Holds (ofCategory C) law ↔ Distributes C) ∧
      (Holds (ofCategory C) law.op ↔ MirrorDistributes C)) ∧
    Holds (ofCategory (Type u)) law ∧ ¬ Holds (ofCategory (Type u)) law.op ∧
    (Nat.card (Pt.{u} ⊕ (Pt.{u} × Pt.{u})) = 2 ∧
      Nat.card ((Pt.{u} ⊕ Pt.{u}) × (Pt.{u} ⊕ Pt.{u})) = 4) ∧
    ¬ ∀ φ : Sentence, Holds (ofCategory (Type u)) φ → Holds (ofCategory (Type u)) φ.op := by
  have true_ : Holds (ofCategory (Type u)) law := law_iff.mpr setsDistribute
  have false_ : ¬ Holds (ofCategory (Type u)) law.op := fun h => setsMirror (law_op_iff.mp h)
  exact ⟨fun C _ => ⟨law_iff, law_op_iff⟩, true_, false_, sizes, fun h => false_ (h law true_)⟩

end Arche.Lessons.Next.N6Mirror.OneCategory
