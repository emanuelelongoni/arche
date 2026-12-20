import Arche.Lessons.Category.ExponentialExamples
import Arche.Lessons.Category.FormalDuality
import Arche.Lessons.Category.Transposes

/-!
Co-exponentials, and a false claim on factorisation through evaluation (issue 527). In Lean, `f ≫ g`
is the prose `g ∘ f`. A coproduct `A + B` is chosen for every two objects, and every theorem holds for
every such choice. Mathlib's adjunctions, closed categories and limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CoExponentials

open CategoryTheory Opposite Arche.PairCodes Universal ProductArrows Transposes

universe v u

/-- A choice of a coproduct for every two objects. -/
structure CoChoice (C : Type u) [Category.{v} C] where
  sum : C → C → C
  inl : ∀ X Y, X ⟶ sum X Y
  inr : ∀ X Y, Y ⟶ sum X Y
  coproduct : ∀ X Y, Coproduct (inl X Y) (inr X Y)

section General

variable {C : Type u} [Category.{v} C] (c : CoChoice C)

/-- cat.transpose.co-exponential. The arrow `h + 1_B`. -/
noncomputable def plus {E A : C} (h : E ⟶ A) (B : C) : c.sum E B ⟶ c.sum A B :=
  (c.coproduct E B _ (h ≫ c.inl A B) (c.inr A B)).exists.choose

theorem inl_plus {E A : C} (h : E ⟶ A) (B : C) : c.inl E B ≫ plus c h B = h ≫ c.inl A B :=
  (c.coproduct E B _ (h ≫ c.inl A B) (c.inr A B)).exists.choose_spec.1

theorem inr_plus {E A : C} (h : E ⟶ A) (B : C) : c.inr E B ≫ plus c h B = c.inr A B :=
  (c.coproduct E B _ (h ≫ c.inl A B) (c.inr A B)).exists.choose_spec.2

/-- `h + 1_B` is the only arrow with the two required composites. -/
theorem plus_eq {E A : C} (h : E ⟶ A) (B : C) {m : c.sum E B ⟶ c.sum A B}
    (h₁ : c.inl E B ≫ m = h ≫ c.inl A B) (h₂ : c.inr E B ≫ m = c.inr A B) : plus c h B = m :=
  (c.coproduct E B _ _ _).unique ⟨inl_plus c h B, inr_plus c h B⟩ ⟨h₁, h₂⟩

/-- cat.transpose.co-exponential. `E` with `coev` is a co-exponential of `K` by `B`. -/
def IsCoExp {K E B : C} (coev : K ⟶ c.sum E B) : Prop :=
  ∀ (A : C) (f : K ⟶ c.sum A B), ∃! h : E ⟶ A, coev ≫ plus c h B = f

/-- cat.transpose.co-exponential-laws.proof, step 1. The chosen coproducts are products of the opposite
category. -/
def opposite : Choice Cᵒᵖ where
  prod X Y := op (c.sum X.unop Y.unop)
  fst X Y := (c.inl X.unop Y.unop).op
  snd X Y := (c.inr X.unop Y.unop).op
  binary X Y := (FormalDuality.coproductIsCoProduct _ _).mp (c.coproduct X.unop Y.unop)

/-- cat.transpose.co-exponential-laws.proof, step 1. The arrow `(h + 1)⋆` is `h⋆ × 1`. -/
theorem plus_op {E A : C} (h : E ⟶ A) (B : C) : cross (opposite c) h.op (op B) = (plus c h B).op :=
  cross_eq (opposite c) h.op (op B) (congrArg Quiver.Hom.op (inl_plus c h B))
    (congrArg Quiver.Hom.op (inr_plus c h B))

/-- cat.transpose.co-exponential-laws.proof, step 1 (opposite). -/
theorem coexp_iff {K E B : C} (coev : K ⟶ c.sum E B) :
    IsCoExp c coev ↔ IsExp (opposite c) (B := op B) (K := op K) (E := op E) coev.op := by
  -- The equation for `h` in `C` is the equation for `h⋆` in the opposite category.
  have turn {A : C} (h : E ⟶ A) (f : K ⟶ c.sum A B) :
      coev ≫ plus c h B = f ↔ cross (opposite c) h.op (op B) ≫ coev.op = f.op := by
    rw [plus_op]
    exact ⟨fun e => congrArg Quiver.Hom.op e, fun e => congrArg Quiver.Hom.unop e⟩
  constructor
  · intro H A f
    obtain ⟨h, hh, only⟩ := H A.unop f.unop
    exact ⟨h.op, (turn h f.unop).mp hh,
      fun k hk => congrArg Quiver.Hom.op (only k.unop ((turn k.unop f.unop).mpr hk))⟩
  · intro H A f
    obtain ⟨h, hh, only⟩ := H (op A) f.op
    exact ⟨h.unop, (turn h.unop f).mpr hh,
      fun k hk => congrArg Quiver.Hom.unop (only k.op ((turn k f).mp hk))⟩

end General

/-! ### The half-dual -/

section Half

variable {C : Type u} [Category.{v} C] (c : Choice C)

/-- cat.transpose.co-exponential-laws, part 2. Arrows reversed and products kept. -/
def HalfDual {K E B : C} (d : K ⟶ c.prod E B) : Prop :=
  ∀ (A : C) (f : K ⟶ c.prod A B), ∃! h : E ⟶ A, d ≫ cross c h B = f

variable {c}

/-- `(h × 1) ∘ d` has the entries `h ∘ d₁` and `d₂`. -/
theorem entries {K E A B : C} (d : K ⟶ c.prod E B) (h : E ⟶ A) :
    (d ≫ cross c h B) ≫ c.fst A B = (d ≫ c.fst E B) ≫ h ∧ (d ≫ cross c h B) ≫ c.snd A B = d ≫ c.snd E B :=
  ⟨by rw [Category.assoc, cross_fst, Category.assoc], by rw [Category.assoc, cross_snd]⟩

/-- cat.transpose.co-exponential-laws.proof, step 2 (fixed). -/
theorem fixed {K E B : C} {d : K ⟶ c.prod E B} (H : HalfDual c d) (b : K ⟶ B) :
    ∃ h : E ⟶ K, (d ≫ c.fst E B) ≫ h = 𝟙 K ∧ d ≫ c.snd E B = b := by
  obtain ⟨h, hh, _⟩ := H K (pairing (c.binary K B) (𝟙 K) b)
  refine ⟨h, ?_, ?_⟩
  · rw [← (entries d h).1, hh, pairing_fst]
  · rw [← (entries d h).2, hh, pairing_snd]

/-- cat.transpose.co-exponential-laws.proof, step 3 (iso). -/
theorem firstInvertible {K E B : C} {d : K ⟶ c.prod E B} (H : HalfDual c d) : IsIso (d ≫ c.fst E B) := by
  obtain ⟨h, back, _⟩ := fixed H (d ≫ c.snd E B)
  have solves : d ≫ cross c (h ≫ d ≫ c.fst E B) B = d := by
    apply sameReadings (c.binary E B)
    · rw [(entries d _).1, ← Category.assoc, back, Category.id_comp]
    · exact (entries d _).2
  have trivially : d ≫ cross c (𝟙 E) B = d := by rw [cross_id, Category.comp_id]
  have round : h ≫ d ≫ c.fst E B = 𝟙 E := (H E d).unique solves trivially
  exact ⟨h, back, round⟩

/-- cat.transpose.co-exponential-laws.proof, step 4 (converse). -/
theorem halfOfOne {K B : C} (b : K ⟶ B) (only : ∀ b' : K ⟶ B, b' = b) :
    HalfDual c (pairing (c.binary K B) (𝟙 K) b) := by
  intro A f
  have first (h : K ⟶ A) : (pairing (c.binary K B) (𝟙 K) b ≫ cross c h B) ≫ c.fst A B = h := by
    rw [(entries _ h).1, pairing_fst, Category.id_comp]
  refine ⟨f ≫ c.fst A B, sameReadings (c.binary A B) _ _ (first _) ((only _).trans (only _).symm), ?_⟩
  rintro k rfl
  exact (first k).symm

end Half

/-! ### Sets -/

section Sets

/-- Disjoint unions, as chosen coproducts of sets. -/
def setCoChoice : CoChoice (Type u) where
  sum X Y := X ⊕ Y
  inl _ _ := ↾Sum.inl
  inr _ _ := ↾Sum.inr
  coproduct X Y := ProductExamples.disjoint_union.{u, u, u}.1 X Y

/-- `h + 1` applies `h` on the first copy and leaves the second alone. -/
theorem plus_inl {E A B : Type u} (h : E ⟶ A) (e : E) :
    (plus setCoChoice h B : E ⊕ B → A ⊕ B) (Sum.inl e) = Sum.inl (h e) :=
  types_congr_hom (inl_plus setCoChoice h B) e

theorem plus_inr {E A B : Type u} (h : E ⟶ A) (b : B) :
    (plus setCoChoice h B : E ⊕ B → A ⊕ B) (Sum.inr b) = Sum.inr b :=
  types_congr_hom (inr_plus setCoChoice h B) b

/-- cat.transpose.co-exponential-laws.proof, step 5 (good), `B` empty. -/
theorem emptyExponent (K : Type u) {B : Type u} (none : IsEmpty B) :
    IsCoExp setCoChoice (K := K) (E := K) (B := B) (↾Sum.inl) := by
  intro A f
  have value (z : K) : ∃ a : A, (f z : A ⊕ B) = Sum.inl a := by
    rcases h : (f z : A ⊕ B) with a | b
    · exact ⟨a, rfl⟩
    · exact none.elim b
  choose h hh using value
  refine ⟨↾h, ConcreteCategory.hom_ext _ _ fun z => (plus_inl (B := B) (↾h) z).trans (hh z).symm, ?_⟩
  intro k hk
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  have same : (Sum.inl (k z) : A ⊕ B) = Sum.inl (h z) :=
    (plus_inl (B := B) k z).symm.trans ((types_congr_hom hk z).trans (hh z))
  exact Sum.inl.inj same

/-- cat.transpose.co-exponential-laws.proof, step 5 (good), `K` empty. -/
theorem emptyBase {K : Type u} (B : Type u) (none : IsEmpty K) :
    IsCoExp setCoChoice (K := K) (E := PEmpty.{u + 1}) (B := B) (↾fun z => none.elim z) :=
  fun _ _ => ⟨↾fun z => z.elim, ConcreteCategory.hom_ext _ _ fun z => none.elim z,
    fun _ _ => ConcreteCategory.hom_ext _ _ fun z => z.elim⟩

/-- cat.transpose.co-exponential-laws.proof, step 6 (bad). -/
theorem noCoExp {K E B : Type u} (z : K) (b : B) (coev : K ⟶ setCoChoice.sum E B) :
    ¬ IsCoExp setCoChoice coev := by
  intro H
  -- `A` empty.
  obtain ⟨h, _, _⟩ := H PEmpty.{u + 1} (↾fun _ => Sum.inr b)
  have empty (e : E) : False := (h e).elim
  obtain ⟨b', hb⟩ : ∃ b', (coev z : E ⊕ B) = Sum.inr b' := by
    rcases k : (coev z : E ⊕ B) with e | b'
    · exact (empty e).elim
    · exact ⟨b', rfl⟩
  -- `A` with one member.
  obtain ⟨h', hh, _⟩ := H PUnit.{u + 1} (↾fun _ => Sum.inl PUnit.unit)
  have left : (plus setCoChoice h' B : E ⊕ B → PUnit.{u + 1} ⊕ B) (coev z) = Sum.inl PUnit.unit :=
    types_congr_hom hh z
  have right : (plus setCoChoice h' B : E ⊕ B → PUnit.{u + 1} ⊕ B) (coev z) = Sum.inr b' := by
    rw [hb]
    exact plus_inr h' b'
  exact Sum.inl_ne_inr (left.symm.trans right)

/-- cat.transpose.co-exponential-laws.proof, steps 1 to 6. Part 1 is stated for the chosen coproducts and
for the exponentials of `Universal`, which name no choice. The last clause is the closing remark. -/
theorem laws :
    (∀ {C : Type u} [Category.{v} C] (c : CoChoice C) {K E B : C} (coev : K ⟶ c.sum E B),
      (IsCoExp c coev ↔ IsExp (opposite c) (B := op B) (K := op K) (E := op E) coev.op) ∧
      (IsCoExp c coev ↔ Exponential (c.inl E B).op (c.inr E B).op coev.op)) ∧
    (∀ {C : Type u} [Category.{v} C] (c : Choice C) (K B : C),
      ((∃ (E : C) (d : K ⟶ c.prod E B), HalfDual c d) ↔ ∃ b : K ⟶ B, ∀ b' : K ⟶ B, b' = b) ∧
      ∀ (E : C) (d : K ⟶ c.prod E B), HalfDual c d → IsIso (d ≫ c.fst E B)) ∧
    (∀ K B : Type u, (∃ (E : Type u) (coev : K ⟶ setCoChoice.sum E B), IsCoExp setCoChoice coev) ↔
      IsEmpty K ∨ IsEmpty B) ∧
    HasExponentials (Type u) ∧ FiniteProducts.HasBinaryProducts (Type u)ᵒᵖ ∧
      ¬ HasExponentials (Type u)ᵒᵖ := by
  have sets (K B : Type u) : (∃ (E : Type u) (coev : K ⟶ setCoChoice.sum E B), IsCoExp setCoChoice coev) ↔
      IsEmpty K ∨ IsEmpty B := by
    constructor
    · rintro ⟨E, coev, H⟩
      rcases isEmpty_or_nonempty K with none | ⟨⟨z⟩⟩
      · exact Or.inl none
      · exact Or.inr ⟨fun b => noCoExp z b coev H⟩
    · rintro (none | none)
      · exact ⟨_, _, emptyBase B none⟩
      · exact ⟨_, _, emptyExponent K none⟩
  refine ⟨fun {C} _ c {K E B} coev => ⟨coexp_iff c coev, (coexp_iff c coev).trans
      (exponential_iff (c := opposite c) (B := op B) (K := op K) (E := op E) coev.op).symm⟩,
    fun c K B => ⟨⟨?_, ?_⟩, fun E d => firstInvertible⟩, sets, definition.{0, u}.1,
    fun X Y => ⟨_, _, _, (opposite setCoChoice).binary X Y⟩, fun all => ?_⟩
  · rintro ⟨E, d, H⟩
    refine ⟨d ≫ c.snd E B, fun b => ?_⟩
    obtain ⟨_, _, same⟩ := fixed H b
    exact same.symm
  · rintro ⟨b, only⟩
    exact ⟨K, _, halfOfOne b only⟩
  · obtain ⟨E, ev, H⟩ := (hasExponentials_iff (opposite setCoChoice)).mp all (op PUnit.{u + 1}) (op PUnit)
    have co : IsCoExp setCoChoice (K := PUnit.{u + 1}) (E := E.unop) (B := PUnit) ev.unop :=
      (coexp_iff setCoChoice ev.unop).mpr H
    rcases (sets PUnit PUnit).mp ⟨_, _, co⟩ with none | none
    · exact none.false PUnit.unit
    · exact none.false PUnit.unit

end Sets

/-! ### The example of subsets -/

section Subsets

open ProductExamples ExponentialExamples

variable {D : Type u}

/-- The subsets of `D`, with one arrow `X ⟶ Y` when `X ⊆ Y`. -/
abbrev Subsets (D : Type u) : Type u :=
  ThinOb (P := Set D) (r := (· ⊆ ·)) (fun _ => Set.Subset.rfl) fun _ _ _ => Set.Subset.trans

/-- The union of two subsets. -/
def join (X Y : Set D) : Set D := X ∪ Y

/-- Unions, as chosen coproducts. -/
def unions (D : Type u) : CoChoice (Subsets D) where
  sum := join
  inl _ _ := below _ _ Set.subset_union_left
  inr _ _ := below _ _ Set.subset_union_right
  coproduct X Y := by
    obtain ⟨_, _, h⟩ := (coproduct_iff (r := fun X Y : Set D => X ⊆ Y) (fun _ => Set.Subset.rfl)
      (fun _ _ _ => Set.Subset.trans) X Y (join X Y)).mpr
      ⟨⟨Set.subset_union_left, Set.subset_union_right⟩, fun _ => Set.union_subset⟩
    exact h

/-- cat.transpose.co-exponential, the example: the condition in terms of inclusions, the difference of
two subsets, and the numerical case. -/
theorem difference :
    (∀ K B E : Set D, (∃ coev, IsCoExp (unions D) (K := K) (E := E) (B := B) coev) ↔
      K ⊆ E ∪ B ∧ ∀ A : Set D, K ⊆ A ∪ B → E ⊆ A) ∧
    (∀ K B : Set D, ∃ coev, IsCoExp (unions D) (K := K) (E := (K \ B : Set D)) (B := B) coev) ∧
    (({1, 2, 3} : Set ℕ) \ {3, 4} = {1, 2}) := by
  have read (K B E : Set D) : (∃ coev, IsCoExp (unions D) (K := K) (E := E) (B := B) coev) ↔
      K ⊆ E ∪ B ∧ ∀ A : Set D, K ⊆ A ∪ B → E ⊆ A := by
    constructor
    · rintro ⟨coev, H⟩
      exact ⟨coev.holds, fun A hA => (H A (below _ _ hA)).exists.choose.holds⟩
    · rintro ⟨hE, least⟩
      exact ⟨below _ _ hE, fun A f => ⟨below _ _ (least A f.holds), Thin.ends _ _, fun _ _ => Thin.ends _ _⟩⟩
  refine ⟨read, fun K B => (read K B _).mpr ⟨fun x hx => ?_, fun A hA x hx => ?_⟩, ?_⟩
  · by_cases hB : x ∈ B
    · exact Or.inr hB
    · exact Or.inl ⟨hx, hB⟩
  · exact (hA hx.1).resolve_right hx.2
  · ext n
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end Subsets

/-! ### Factorisation through evaluation -/

/-- cat.transpose.factors-once.witness. Here `false` is 0. The two arrows, their composites with
evaluation, the failure of the claim for all categories, and the correct claim. -/
theorem notOnce :
    (let c : Bool → Bool := fun _ => false
     let f : (PUnit × Bool : Type) ⟶ Bool := ↾fun _ => false
     let m : (PUnit × Bool : Type) ⟶ ((Bool → Bool) × Bool : Type) := ↾fun p => (c, p.2)
     let m' : (PUnit × Bool : Type) ⟶ ((Bool → Bool) × Bool : Type) := ↾fun _ => (c, false)
     m ≫ setEv Bool Bool = f ∧ m' ≫ setEv Bool Bool = f ∧ m ≠ m' ∧
     m = cross setChoice (sharp (setExp Bool Bool) f) Bool ∧ (∀ a, sharp (setExp Bool Bool) f a = c) ∧
     ∀ h : (PUnit : Type) ⟶ (Bool → Bool), m' ≠ cross setChoice h Bool) ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (c : Choice C) (B K E : C) (ev : c.prod E B ⟶ K), IsExp c ev →
      ∀ (A : C) (f : c.prod A B ⟶ K), ∃! m : c.prod A B ⟶ c.prod E B, m ≫ ev = f) ∧
    ∀ {A B K : Type u} (f : (A × B : Type u) ⟶ K),
      ∃! h : A ⟶ (B → K), cross setChoice h B ≫ setEv B K = f := by
  have second {A B K : Type} (h : A ⟶ (B → K)) (a : A) (b : B) :
      (cross setChoice h B : A × B → (B → K) × B) (a, b) = (h a, b) := setTimes h (𝟙 B) a b
  have value (a : PUnit) : (sharp (setExp Bool Bool) (A := PUnit) (↾fun _ => false) a : Bool → Bool) =
      fun _ => false := funext fun b => setSharp _ a b
  have differ : (↾fun p => (fun _ => false, p.2) : (PUnit × Bool : Type) ⟶ ((Bool → Bool) × Bool : Type)) ≠
      ↾fun _ => (fun _ => false, false) := fun same =>
    Bool.noConfusion (congrArg Prod.snd (types_congr_hom same (PUnit.unit, true)))
  refine ⟨⟨rfl, rfl, differ, ?_, value, fun h same => ?_⟩, fun claim => ?_, fun f => setExp _ _ _ f⟩
  · refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => Eq.trans ?_ (second (sharp (setExp Bool Bool) _) a b).symm
    exact Prod.ext (value a).symm rfl
  · have changed := (types_congr_hom same (PUnit.unit, true)).trans (second h PUnit.unit true)
    exact Bool.noConfusion (congrArg Prod.snd changed)
  · exact differ ((claim Type setChoice Bool Bool _ (setEv Bool Bool) (setExp Bool Bool) PUnit
      (↾fun _ => false)).unique rfl rfl)

end Arche.Lessons.Category.CoExponentials
