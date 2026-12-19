import Arche.Lessons.Category.Coequalisers
import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.FamiliarLimits
import Arche.Lessons.Category.FunctionCategories
import Arche.Lessons.Category.InitialInClosed
import Arche.Lessons.Category.PairCodesAsSets
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Certificates for short remarks of Smith, Chapters 1 to 26 (issue 527): what is assumed on functions,
examples of elements and of isomorphic objects, another product of graphs, pullbacks of an arbitrary
"true", epic arrows compared with coequalisers, and limits compared with exponentials. In Lean, `f ≫ g`
is the prose `g ∘ f`. Mathlib's limits, classifiers and lemmas on regular monic arrows are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Cautions

open CategoryTheory Opposite Universal

universe u v w t u' w'

/-! ### Arrows with labels -/

section Labels

variable {G H K L : Type u} [Group G] [Group H] [Group K] [Group L]

/-- cat.arrows.background. A homomorphism with an integer as label. -/
abbrev Labelled (G H : Type u) [Group G] [Group H] : Type u := (G →* H) × ℤ

/-- The rule `(g, l) ∘ (f, k) = (g ∘ f, l - k)`. -/
def after (g : Labelled H K) (f : Labelled G H) : Labelled G K := (g.1.comp f.1, g.2 - f.2)

/-- cat.arrows.background. Equal values and different arrows, the two ways to compose three arrows, and
when they differ. -/
theorem labels :
    (∀ f : G →* H, (∀ x, ((f, 0) : Labelled G H).1 x = ((f, 1) : Labelled G H).1 x) ∧
      ((f, 0) : Labelled G H) ≠ (f, 1)) ∧
    ∀ (f : G →* H) (g : H →* K) (h : K →* L) (j l k : ℤ),
      after (after (h, j) (g, l)) (f, k) = ((h.comp g).comp f, j - l - k) ∧
      after (h, j) (after (g, l) (f, k)) = (h.comp (g.comp f), j - l + k) ∧
      (after (after (h, j) (g, l)) (f, k) ≠ after (h, j) (after (g, l) (f, k)) ↔ k ≠ 0) := by
  refine ⟨fun f => ⟨fun _ => rfl, fun same => zero_ne_one (α := ℤ) (congrArg Prod.snd same)⟩,
    fun f g h j l k => ?_⟩
  have left : after (after (h, j) (g, l)) (f, k) = ((h.comp g).comp f, j - l - k) := rfl
  have right : after (h, j) (after (g, l) (f, k)) = (h.comp (g.comp f), j - l + k) :=
    Prod.ext rfl (show j - (l - k) = j - l + k by omega)
  refine ⟨left, right, not_congr ?_⟩
  rw [left, right]
  constructor
  · intro same
    have value : j - l - k = j - l + k := congrArg Prod.snd same
    omega
  · rintro rfl
    exact Prod.ext rfl (show j - l - 0 = j - l + 0 by omega)

end Labels

/-! ### Elements of any kind, and isomorphic sets that must be kept apart -/

/-- cat.arrows.any-things. The group of the subsets of a set under symmetric difference, with four
elements for a set with two members, and the six rules that act on functions. -/
theorem anyThings :
    (∀ D : Type u, ∃ G : Group (Set D), (∀ S T x, x ∈ G.mul S T ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)) ∧
      G.one = ∅ ∧ ∀ S, G.inv S = S) ∧
    Nat.card (Set (Fin 2)) = 4 ∧
    (let act : Equiv.Perm (Fin 3) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun σ φ => φ ∘ σ
     Nat.card (Set.range act) = 6 ∧ act 1 = id ∧ ∀ σ τ, act σ ∘ act τ = act (τ * σ)) := by
  refine ⟨fun D => ⟨{ mul := fun S T => {x | (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)}
                      one := ∅
                      inv := fun S => S
                      mul_assoc := fun S T U => ?_
                      one_mul := fun S => ?_
                      mul_one := fun S => ?_
                      inv_mul_cancel := fun S => ?_ }, fun _ _ _ => Iff.rfl, rfl, fun _ => rfl⟩, ?_, ?_⟩
  · refine Set.ext fun x => ?_
    change ((((x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)) ∧ x ∉ U) ∨ (x ∈ U ∧ ¬ ((x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)))) ↔
      ((x ∈ S ∧ ¬ ((x ∈ T ∧ x ∉ U) ∨ (x ∈ U ∧ x ∉ T))) ∨ (((x ∈ T ∧ x ∉ U) ∨ (x ∈ U ∧ x ∉ T)) ∧ x ∉ S))
    tauto
  · refine Set.ext fun x => ?_
    change ((False ∧ x ∉ S) ∨ (x ∈ S ∧ ¬ False)) ↔ x ∈ S
    tauto
  · refine Set.ext fun x => ?_
    change ((x ∈ S ∧ ¬ False) ∨ (False ∧ x ∉ S)) ↔ x ∈ S
    tauto
  · refine Set.ext fun x => ?_
    change ((x ∈ S ∧ x ∉ S) ∨ (x ∈ S ∧ x ∉ S)) ↔ False
    tauto
  · have count : Nat.card (Fin 2 → Prop) = 4 := by simp
    exact (Nat.card_congr ⟨fun S i => i ∈ S, Set.ofPred, fun _ => rfl, fun _ => rfl⟩).trans count
  · intro act
    have distinct : Function.Injective act := by
      intro σ τ same
      refine Equiv.ext fun i => ?_
      have value : ((σ i).val : ℝ) = (τ i).val := congrFun (congrFun same fun j => (j.val : ℝ)) i
      exact Fin.ext (Nat.cast_injective value)
    refine ⟨?_, rfl, fun σ τ => rfl⟩
    rw [Nat.card_range_of_injective distinct, Nat.card_perm]
    simp [Nat.factorial]

/-- Zermelo's numbers: `∅`, `{∅}`, `{{∅}}`, and so on. -/
noncomputable def zermelo : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => {zermelo n}

/-- cat.iso.identify. Zermelo's numbers are different, although all but the first have one member. Unions
of isomorphic sets need not be isomorphic, and disjoint unions are. -/
theorem identify :
    (Function.Injective zermelo.{u} ∧ ∀ n, ∃! x, x ∈ zermelo.{u} (n + 1)) ∧
    (Nonempty (({1} : Set ℕ) ≃ ({2} : Set ℕ)) ∧ ¬ Nonempty (({1} ∪ {1} : Set ℕ) ≃ ({1} ∪ {2} : Set ℕ))) ∧
    ∀ {A : Type u} {A' : Type v} {B : Type w} {B' : Type t}, A ≃ A' → B ≃ B' → Nonempty (A ⊕ B ≃ A' ⊕ B') := by
  have one (n : ℕ) (x : ZFSet.{u}) : x ∈ zermelo (n + 1) ↔ x = zermelo n := ZFSet.mem_singleton
  have positive (n : ℕ) : zermelo.{u} (n + 1) ≠ ∅ := fun h =>
    ZFSet.notMem_empty _ (h ▸ (one n _).mpr rfl : zermelo n ∈ (∅ : ZFSet.{u}))
  refine ⟨⟨?_, fun n => ⟨zermelo n, (one n _).mpr rfl, fun x => (one n x).mp⟩⟩,
    ⟨⟨⟨fun _ => ⟨2, rfl⟩, fun _ => ⟨1, rfl⟩, fun x => Subtype.ext x.2.symm, fun x => Subtype.ext x.2.symm⟩⟩,
      ?_⟩, fun f g => ⟨Equiv.sumCongr f g⟩⟩
  · intro m
    induction m with
    | zero =>
      rintro (_ | n) h
      · rfl
      · exact (positive n h.symm).elim
    | succ m ih =>
      rintro (_ | n) h
      · exact (positive m h).elim
      · exact congrArg (· + 1) (ih ((one n _).mp (h ▸ (one m _).mpr rfl)))
  · rintro ⟨f⟩
    have same : f.symm ⟨1, Or.inl rfl⟩ = f.symm ⟨2, Or.inr rfl⟩ :=
      Subtype.ext (((f.symm ⟨1, Or.inl rfl⟩).2.elim id id).trans ((f.symm ⟨2, Or.inr rfl⟩).2.elim id id).symm)
    exact absurd (congrArg Subtype.val (f.symm.injective same)) (by decide)

/-! ### Another product of graphs -/

section Box

open MultigraphCategory ProductExamples

/-- cat.product-examples.box-product. An edge moves one coordinate along an edge and keeps the other. -/
def box (G : Graph.{u, w}) (H : Graph.{u', w'}) : Graph.{max u u', max (max w u') (max u w')} where
  V := G.V × H.V
  E := (G.E × H.V) ⊕ (G.V × H.E)
  s := Sum.elim (fun e => (G.s e.1, e.2)) fun e => (e.1, H.s e.2)
  t := Sum.elim (fun e => (G.t e.1, e.2)) fun e => (e.1, H.t e.2)

/-- cat.product-examples.box-product.proof, step 1 (count). -/
theorem boxCount (G : Graph.{u, w}) (H : Graph.{u', w'}) [Finite G.V] [Finite G.E] [Finite H.V] [Finite H.E] :
    Nat.card (box G H).E = Nat.card G.E * Nat.card H.V + Nat.card G.V * Nat.card H.E ∧
    Nat.card (prodGraph G H).E = Nat.card G.E * Nat.card H.E := by
  constructor
  · change Nat.card ((G.E × H.V) ⊕ (G.V × H.E)) = _
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod]
  · exact Nat.card_prod _ _

/-- cat.product-examples.box-product.proof, step 2 (square). -/
theorem noHom (φ : Hom (box oneEdge oneEdge) oneEdge) : False := by
  -- The edges (0, 0) → (1, 0) and (1, 0) → (1, 1).
  have ends : (1 : Fin 2) = φ.onV ((1, 0) : Fin 2 × Fin 2) := congrFun φ.target (Sum.inl ((), (0 : Fin 2)))
  have starts : (0 : Fin 2) = φ.onV ((1, 0) : Fin 2 × Fin 2) := congrFun φ.source (Sum.inr ((1 : Fin 2), ()))
  exact absurd (starts.trans ends.symm) (by decide)

/-- cat.product-examples.box-product.proof, step 3 (coordinate). -/
theorem coordinate (G : Graph.{u, w}) (H : Graph.{u', w'}) :
    (∃ φ : Hom (box G H) G, φ.onV = Prod.fst) ↔ IsEmpty H.E ∨ ∀ x : G.V, ∃ l : G.E, G.s l = x ∧ G.t l = x := by
  constructor
  · rintro ⟨φ, hφ⟩
    rcases isEmpty_or_nonempty H.E with none | ⟨⟨e'⟩⟩
    · exact Or.inl none
    · refine Or.inr fun x => ⟨φ.onE (Sum.inr (x, e')), ?_, ?_⟩
      · exact (congrFun φ.source (Sum.inr (x, e'))).trans (congrFun hφ _)
      · exact (congrFun φ.target (Sum.inr (x, e'))).trans (congrFun hφ _)
  · rintro (none | loops)
    · refine ⟨⟨Prod.fst, Sum.elim Prod.fst fun e => none.elim e.2, ?_, ?_⟩, rfl⟩
      · funext e
        rcases e with e | e
        exacts [rfl, none.elim e.2]
      · funext e
        rcases e with e | e
        exacts [rfl, none.elim e.2]
    · choose l hs ht using loops
      refine ⟨⟨Prod.fst, Sum.elim Prod.fst fun e => l e.1, ?_, ?_⟩, rfl⟩
      · funext e
        rcases e with e | e
        exacts [rfl, hs e.1]
      · funext e
        rcases e with e | e
        exacts [rfl, ht e.1]

/-- cat.product-examples.box-product, parts 1 to 3 and the small cases. -/
theorem boxProduct :
    (∀ (G : Graph.{u, w}) (H : Graph.{u', w'}), (box G H).V = (prodGraph G H).V ∧
      ([Finite G.V] → [Finite G.E] → [Finite H.V] → [Finite H.E] →
        Nat.card (box G H).E = Nat.card G.E * Nat.card H.V + Nat.card G.V * Nat.card H.E ∧
        Nat.card (prodGraph G H).E = Nat.card G.E * Nat.card H.E)) ∧
    ((Nat.card (box oneEdge oneEdge).E = 4 ∧ Nat.card (prodGraph oneEdge oneEdge).E = 1 ∧
      -- The sides of the square, each listed with its two ends.
      Set.range (fun e => ((box oneEdge oneEdge).s e, (box oneEdge oneEdge).t e)) =
        ({((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 0), (0, 1)), ((1, 0), (1, 1))} :
          Set ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))) ∧
      IsEmpty (Hom (box oneEdge oneEdge) oneEdge) ∧
      ¬ ∃ p₁ p₂ : (box oneEdge oneEdge : Graph.{0, 0}) ⟶ oneEdge, Product p₁ p₂) ∧
    (∀ (G : Graph.{u, w}) (H : Graph.{u', w'}), (∃ φ : Hom (box G H) G, φ.onV = Prod.fst) ↔
      IsEmpty H.E ∨ ∀ x : G.V, ∃ l : G.E, G.s l = x ∧ G.t l = x) ∧
    ∀ (G : Graph.{u, w}) (H : Graph.{u', w'}), IsEmpty G.V → IsEmpty (box G H).V := by
  refine ⟨fun G H => ⟨rfl, boxCount G H⟩, ⟨⟨?_, ?_, ?_⟩, ⟨noHom⟩, ?_⟩, coordinate, fun G H h => ⟨fun x => h.false x.1⟩⟩
  · change Nat.card ((Unit × Fin 2) ⊕ (Fin 2 × Unit)) = 4
    simp
  · change Nat.card (Unit × Unit) = 1
    simp
  · ext p
    constructor
    · have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
      rintro ⟨⟨_, i⟩ | ⟨i, _⟩, rfl⟩
      · rcases two i with rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
      · rcases two i with rfl | rfl
        exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨Sum.inl ((), (0 : Fin 2)), rfl⟩, ⟨Sum.inl ((), (1 : Fin 2)), rfl⟩, ⟨Sum.inr ((0 : Fin 2), ()), rfl⟩,
        ⟨Sum.inr ((1 : Fin 2), ()), rfl⟩]
  · rintro ⟨p₁, _, _⟩
    exact noHom p₁

end Box

/-! ### Pullbacks of a chosen "true" -/

section True

/-- cat.subobjects.monics-first.proof, step 1 (monic). -/
theorem pullbackOfPoint {C : Type u} [Category.{v} C] {one Ω X S : C} (terminal : Terminal one)
    {t : one ⟶ Ω} {χ : X ⟶ Ω} {s : S ⟶ X} {p : S ⟶ one} (h : Pullback χ t s p) : Mono s where
  right_cancellation {T} a b same := by
    obtain ⟨toOne, only⟩ := terminal T
    have legs : a ≫ p = b ≫ p := (only _).trans (only _).symm
    have commutes : (a ≫ s) ≫ χ = (a ≫ p) ≫ t := by rw [Category.assoc, h.comm, Category.assoc]
    exact (h.mediate T (a ≫ s) (a ≫ p) commutes).unique ⟨rfl, rfl⟩ ⟨same.symm, legs.symm⟩

variable {S X Ω : Type u}

/-- The arrow from the set with one member that picks `τ`. -/
def pick (τ : Ω) : (PUnit.{u + 1} : Type u) ⟶ Ω := ↾fun _ => τ

/-- The arrow to the set with one member. -/
def drop (S : Type u) : S ⟶ (PUnit.{u + 1} : Type u) := ↾fun _ => PUnit.unit

/-- cat.subobjects.monics-first.proof, step 2 (sufficient). -/
theorem sufficient {τ : Ω} {s : S ⟶ X} (hs : Function.Injective s) {χ : X ⟶ Ω}
    (test : ∀ x, χ x = τ ↔ x ∈ Set.range s) : Pullback χ (pick τ) s (drop S) := by
  refine ⟨ConcreteCategory.hom_ext _ _ fun v => (test (s v)).mpr ⟨v, rfl⟩, fun T a j e => ?_⟩
  have lands (w : T) : ∃ v, s v = a w := (test (a w)).mp (types_congr_hom e w)
  choose u hu using lands
  refine ⟨↾u, ⟨ConcreteCategory.hom_ext _ _ hu, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩, ?_⟩
  rintro k ⟨hk, _⟩
  exact ConcreteCategory.hom_ext _ _ fun w => hs ((types_congr_hom hk w).trans (hu w).symm)

/-- cat.subobjects.monics-first.proof, step 3 (necessary). -/
theorem necessary {τ : Ω} {s : S ⟶ X} {χ : X ⟶ Ω} (h : Pullback χ (pick τ) s (drop S)) (x : X) :
    χ x = τ ↔ x ∈ Set.range s := by
  constructor
  · intro hx
    obtain ⟨u, ⟨hu, _⟩, _⟩ := h.mediate PUnit.{u + 1} (pick x) (drop _) (ConcreteCategory.hom_ext _ _ fun _ => hx)
    exact ⟨u PUnit.unit, types_congr_hom hu PUnit.unit⟩
  · rintro ⟨v, rfl⟩
    exact types_congr_hom h.comm v

/-- cat.subobjects.monics-first, part 2. -/
theorem pullback_iff {τ : Ω} {s : S ⟶ X} (hs : Function.Injective s) (χ : X ⟶ Ω) :
    Pullback χ (pick τ) s (drop S) ↔ ∀ x, χ x = τ ↔ x ∈ Set.range s :=
  ⟨necessary, sufficient hs⟩

open Classical in
/-- The function with value `τ` on the image of `s` and `ω` outside. -/
noncomputable def paint (τ ω : Ω) (s : S ⟶ X) : X ⟶ Ω := ↾fun x => if x ∈ Set.range s then τ else ω

open Classical in
theorem paint_test {τ ω : Ω} (h : ω ≠ τ) (s : S ⟶ X) (x : X) : paint τ ω s x = τ ↔ x ∈ Set.range s := by
  change (if x ∈ Set.range s then τ else ω) = τ ↔ _
  split_ifs with hx
  · exact ⟨fun _ => hx, fun _ => rfl⟩
  · exact ⟨fun e => (h e).elim, fun e => (hx e).elim⟩

theorem paint_outside (τ ω : Ω) (s : S ⟶ X) {x : X} (hx : x ∉ Set.range s) : paint τ ω s x = ω := ite_eq_right hx

/-- cat.subobjects.monics-first.proof, step 4 (count). The rows of the table. -/
theorem table {τ : Ω} {s : S ⟶ X} (hs : Function.Injective s) :
    (Function.Bijective s → ∃! χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) ∧
    ((∀ ω : Ω, ω = τ) → (∃ χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) → Function.Bijective s) ∧
    ((∃ ω₀ : Ω, ω₀ ≠ τ ∧ ∀ ω, ω = τ ∨ ω = ω₀) → ∃! χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) ∧
    ((∃ a b : Ω, a ≠ b ∧ a ≠ τ ∧ b ≠ τ) → (∃ χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) ∧
      (¬ Function.Bijective s → ∃ χ χ' : X ⟶ Ω, χ ≠ χ' ∧ Pullback χ (pick τ) s (drop S) ∧
        Pullback χ' (pick τ) s (drop S))) := by
  refine ⟨fun onto => ?_, fun one => ?_, ?_, ?_⟩
  · -- Nothing lies outside the image.
    refine ⟨↾fun _ => τ, (pullback_iff hs _).mpr fun x => ⟨fun _ => onto.2 x, fun _ => rfl⟩, fun χ hχ => ?_⟩
    exact ConcreteCategory.hom_ext _ _ fun x => (necessary hχ x).mpr (onto.2 x)
  · rintro ⟨χ, hχ⟩
    exact ⟨hs, fun x => (necessary hχ x).mp (one _)⟩
  · rintro ⟨ω₀, different, all⟩
    refine ⟨paint τ ω₀ s, (pullback_iff hs _).mpr (paint_test different s), fun χ hχ => ?_⟩
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    by_cases hx : x ∈ Set.range s
    · exact ((necessary hχ x).mpr hx).trans ((paint_test different s x).mpr hx).symm
    · exact ((all _).resolve_left fun e => hx ((necessary hχ x).mp e)).trans
        ((all _).resolve_left fun e => hx ((paint_test different s x).mp e)).symm
  · rintro ⟨a, b, different, ha, hb⟩
    refine ⟨⟨_, (pullback_iff hs _).mpr (paint_test ha s)⟩, fun proper => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Set.range s :=
      Classical.byContradiction fun h => proper ⟨hs, fun x => Classical.byContradiction fun k => h ⟨x, k⟩⟩
    refine ⟨paint τ a s, paint τ b s, fun same => different ?_, (pullback_iff hs _).mpr (paint_test ha s),
      (pullback_iff hs _).mpr (paint_test hb s)⟩
    exact (paint_outside τ a s hx).symm.trans ((types_congr_hom same x).trans (paint_outside τ b s hx))

/-- cat.subobjects.monics-first, parts 1 to 3, and the closing remark: if every monic arrow is a pullback
of `t` along exactly one arrow, then the monic arrows are the pullbacks of `t`. -/
theorem monicsFirst :
    (∀ {C : Type u} [Category.{v} C] {one Ω X S : C}, Terminal one → ∀ {t : one ⟶ Ω} {χ : X ⟶ Ω} {s : S ⟶ X}
      {p : S ⟶ one}, Pullback χ t s p → Mono s) ∧
    (∀ {S X Ω : Type u} (τ : Ω) (s : S ⟶ X), Function.Injective s →
      (∀ χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S) ↔ ∀ x, χ x = τ ↔ x ∈ Set.range s) ∧
      (Function.Bijective s → ∃! χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) ∧
      ((∀ ω : Ω, ω = τ) → (∃ χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) → Function.Bijective s) ∧
      ((∃ ω₀ : Ω, ω₀ ≠ τ ∧ ∀ ω, ω = τ ∨ ω = ω₀) → ∃! χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) ∧
      ((∃ a b : Ω, a ≠ b ∧ a ≠ τ ∧ b ≠ τ) → (∃ χ : X ⟶ Ω, Pullback χ (pick τ) s (drop S)) ∧
        (¬ Function.Bijective s → ∃ χ χ' : X ⟶ Ω, χ ≠ χ' ∧ Pullback χ (pick τ) s (drop S) ∧
          Pullback χ' (pick τ) s (drop S)))) ∧
    ∀ {C : Type u} [Category.{v} C] {one Ω : C}, Terminal one → ∀ t : one ⟶ Ω,
      (∀ {S X : C} (s : S ⟶ X) (p : S ⟶ one), Mono s → ∃! χ : X ⟶ Ω, Pullback χ t s p) →
      ∀ {S X : C} (s : S ⟶ X) (p : S ⟶ one), Mono s ↔ ∃ χ : X ⟶ Ω, Pullback χ t s p :=
  ⟨fun terminal _ _ _ _ => pullbackOfPoint terminal, fun _ _ hs => ⟨pullback_iff hs, table hs⟩,
    fun terminal _ all _ _ s p => ⟨fun h => (all s p h).exists, fun ⟨_, h⟩ => pullbackOfPoint terminal h⟩⟩

end True

/-! ### Quotient objects -/

section Quotients

variable {C : Type u} [Category.{v} C]

/-- cat.coequalisers.quotient-object. An object with an epic arrow from `X`. -/
structure QuotientObject (X : C) where
  target : C
  arrow : X ⟶ target
  epi : Epi arrow

/-- The arrow of `r` factors through that of `q`. -/
def QuotientObject.Through {X : C} (q r : QuotientObject X) : Prop :=
  ∃ h : q.target ⟶ r.target, q.arrow ≫ h = r.arrow

/-- cat.coequalisers.quotient-object. Equivalence: each arrow factors through the other. -/
@[instance_reducible]
def QuotientObject.setoid (X : C) : Setoid (QuotientObject X) where
  r q r := q.Through r ∧ r.Through q
  iseqv := by
    have trans {a b c : QuotientObject X} : a.Through b → b.Through c → a.Through c := by
      rintro ⟨h, hh⟩ ⟨k, hk⟩
      exact ⟨h ≫ k, by rw [← Category.assoc, hh, hk]⟩
    exact ⟨fun a => ⟨⟨𝟙 _, Category.comp_id _⟩, ⟨𝟙 _, Category.comp_id _⟩⟩, fun h => ⟨h.2, h.1⟩,
      fun h k => ⟨trans h.1 k.1, trans k.2 h.2⟩⟩

/-- A quotient object of `X`, as a monic arrow of the opposite category. -/
def toSub {X : C} (q : QuotientObject X) : SubobjectMeets.Monic (op X) :=
  ⟨op q.target, q.arrow.op, have := q.epi; inferInstance⟩

/-- A monic arrow of the opposite category, as a quotient object. -/
def ofSub {X : C} (m : SubobjectMeets.Monic (op X)) : QuotientObject X :=
  ⟨m.source.unop, m.arrow.unop, have := m.mono; inferInstance⟩

/-- cat.coequalisers.quotient-object: the dual notion, and the example with the parities of 1, 2, 3, 4. -/
theorem quotientObject :
    (∀ {C : Type u} [Category.{v} C] (X : C),
      (∀ q : QuotientObject X, ofSub (toSub q) = q) ∧
      (∀ m : SubobjectMeets.Monic (op X), toSub (ofSub m) = m) ∧
      ∀ q r : QuotientObject X, (QuotientObject.setoid X).r q r ↔
        (SubobjectMeets.Monic.setoid (op X)).r (toSub q) (toSub r)) ∧
    (let X : Set ℕ := {1, 2, 3, 4}
     let e : X → Bool := fun x => decide (x.1 % 2 = 0)
     let e' : X → Fin 2 := fun x => ⟨x.1 % 2, Nat.mod_lt _ two_pos⟩
     Function.Surjective e ∧ Function.Surjective e' ∧ (∃ h, e' = h ∘ e) ∧ (∃ h, e = h ∘ e') ∧
     (∀ x, e x = false ↔ x.1 ∈ ({1, 3} : Set ℕ)) ∧ ∀ x, e x = true ↔ x.1 ∈ ({2, 4} : Set ℕ)) := by
  refine ⟨fun X => ⟨fun _ => rfl, fun _ => rfl, fun q r => ?_⟩, ?_⟩
  · have turn (a b : QuotientObject X) : a.Through b ↔ (toSub b).Le (toSub a) :=
      ⟨fun ⟨h, hh⟩ => ⟨h.op, congrArg Quiver.Hom.op hh⟩, fun ⟨h, hh⟩ => ⟨h.unop, congrArg Quiver.Hom.unop hh⟩⟩
    exact (and_congr (turn q r) (turn r q)).trans and_comm
  · intro X e e'
    have list (x : X) : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := x.2
    refine ⟨?_, ?_, ⟨fun b => if b then 0 else 1, ?_⟩, ⟨fun i => i == 0, ?_⟩, fun x => ?_, fun x => ?_⟩
    · rintro (_ | _)
      exacts [⟨⟨1, by simp [X]⟩, by simp [e]⟩, ⟨⟨2, by simp [X]⟩, by simp [e]⟩]
    · intro i
      fin_cases i
      exacts [⟨⟨2, by simp [X]⟩, by simp [e']⟩, ⟨⟨1, by simp [X]⟩, by simp [e']⟩]
    · funext ⟨x, hx⟩
      rcases list ⟨x, hx⟩ with h | h | h | h <;> cases h <;> simp [e, e']
    · funext ⟨x, hx⟩
      rcases list ⟨x, hx⟩ with h | h | h | h <;> cases h <;> simp [e, e']
    · obtain ⟨x, hx⟩ := x
      rcases list ⟨x, hx⟩ with h | h | h | h <;> cases h <;> simp [e]
    · obtain ⟨x, hx⟩ := x
      rcases list ⟨x, hx⟩ with h | h | h | h <;> cases h <;> simp [e]

/-- cat.coequalisers.quotients-compared.proof, step 1 (iso). -/
theorem equivalent_iff {X : C} (q r : QuotientObject X) :
    (QuotientObject.setoid X).r q r ↔ ∃ u : q.target ≅ r.target, q.arrow ≫ u.hom = r.arrow := by
  constructor
  · rintro ⟨⟨h, hh⟩, k, hk⟩
    have first : h ≫ k = 𝟙 _ := by
      apply q.epi.left_cancellation
      rw [← Category.assoc, hh, hk, Category.comp_id]
    have second : k ≫ h = 𝟙 _ := by
      apply r.epi.left_cancellation
      rw [← Category.assoc, hk, hh, Category.comp_id]
    exact ⟨⟨h, k, first, second⟩, hh⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨u.hom, hu⟩, u.inv, by rw [← hu, Category.assoc, u.hom_inv_id, Category.comp_id]⟩

/-- The relation `x ∼ x'` if `e(x) = e(x')`. -/
def sameValue {X : Type u} {Q : Type v} (e : X → Q) : Setoid X :=
  ⟨fun x x' => e x = e x', fun _ => rfl, Eq.symm, Eq.trans⟩

/-- cat.coequalisers.quotients-compared.proof, step 3 (scheme). -/
theorem surjectiveScheme {X : Type u} {Q : Type v} (e : X → Q) (onto : Function.Surjective e) :
    QuotientSchemes.Scheme (sameValue e) e :=
  ⟨fun _ _ h => h, fun _ _ h => h, onto⟩

/-- cat.coequalisers.quotients-compared.proof, step 4 (match), one half: the relation fixes the class. -/
theorem sameRelation {X : Type u} (q r : QuotientObject X) (same : sameValue q.arrow = sameValue r.arrow) :
    (QuotientObject.setoid X).r q r := by
  have half (q r : QuotientObject X) (same : sameValue q.arrow = sameValue r.arrow) : q.Through r := by
    have onto : Function.Surjective q.arrow := (Arche.Cancellation.epiSet q.arrow).mp q.epi
    -- The value at `e(x)` is `e'(x)`.
    choose name hname using onto
    refine ⟨↾fun z => r.arrow (name z), ConcreteCategory.hom_ext _ _ fun x => ?_⟩
    have related : (sameValue q.arrow).r (name (q.arrow x)) x := hname _
    rw [same] at related
    exact related
  exact ⟨half q r same, half r q same.symm⟩

/-- cat.coequalisers.quotients-compared.proof, step 4 (match), the other half. -/
theorem relationOfClass {X : Type u} (q r : QuotientObject X) (h : (QuotientObject.setoid X).r q r) :
    sameValue q.arrow = sameValue r.arrow := by
  obtain ⟨u, hu⟩ := (equivalent_iff q r).mp h
  have injective : Function.Injective u.hom := (Arche.Cancellation.monoSet u.hom).mp inferInstance
  refine Setoid.ext fun x x' => ?_
  change q.arrow x = q.arrow x' ↔ r.arrow x = r.arrow x'
  rw [← types_congr_hom hu x, ← types_congr_hom hu x']
  exact ⟨fun e => congrArg u.hom e, fun e => injective e⟩

/-- The relation of a class of quotient objects of a set. -/
def classRelation (X : Type u) : Quotient (QuotientObject.setoid X) → Setoid X :=
  Quotient.lift (fun q => sameValue q.arrow) relationOfClass

open FunctionCategories in
/-- cat.coequalisers.quotients-compared.proof, step 5 (monoids). No homomorphism leads back. -/
theorem noRetraction (r : PosRat →* ℕ+) (back : ∀ n : ℕ+, r (positives n) = n) : False := by
  have halves : r (reciprocal 2) * 2 = 1 := by
    calc
      r (reciprocal 2) * 2 = r (reciprocal 2) * r (positives 2) := by rw [back]
      _ = r (reciprocal 2 * positives 2) := (map_mul r _ _).symm
      _ = 1 := by rw [reciprocal_mul, map_one]
  have value : (r (reciprocal 2) : ℕ) * 2 = 1 := congrArg PNat.val halves
  omega

open FunctionCategories in
/-- cat.coequalisers.quotients-compared, parts 1 to 4. In part 4 the last clause allows a pair of arrows
from a monoid in any universe. -/
theorem quotientsCompared :
    (∀ {C : Type u} [Category.{v} C] {X : C} (q r : QuotientObject X),
      (QuotientObject.setoid X).r q r ↔ ∃ u : q.target ≅ r.target, q.arrow ≫ u.hom = r.arrow) ∧
    (∀ {C : Type u} [Category.{v} C] {A X Q : C} (f g : A ⟶ X) (q : X ⟶ Q), Coequaliser f g q → Epi q) ∧
    ((∀ {X : Type u} {Q : Type v} (e : X → Q), Function.Surjective e →
        QuotientSchemes.IsCoequaliser.{u, v, w, u} (QuotientSchemes.first (sameValue e))
          (QuotientSchemes.second (sameValue e)) e) ∧
      ∀ X : Type u, Function.Bijective (classRelation X)) ∧
    ((Epi positives ∧ Function.Injective positives) ∧
      (¬ ∃ (M : MonCat.{0}) (f g : M ⟶ MonCat.of ℕ+), Coequaliser f g positives) ∧
      ∀ {M : Type w} [Monoid M] (f g : M →* ℕ+), (∀ m, positives (f m) = positives (g m)) →
        ¬ ∃ r : PosRat →* ℕ+, ∀ n : ℕ+, r (positives n) = n) := by
  refine ⟨equivalent_iff, fun f g q => Arche.Lessons.Category.Coequalisers.epic f g q,
    ⟨fun e onto => QuotientSchemes.schemeIsCoequaliser _ e (surjectiveScheme e onto), fun X => ⟨?_, ?_⟩⟩,
    ⟨positivesEpic, positivesInjective⟩, ?_, fun _ _ _ ⟨r, back⟩ => noRetraction r back⟩
  · rintro ⟨q⟩ ⟨r⟩ same
    exact Quotient.sound (s := QuotientObject.setoid X) (sameRelation q r same)
  · intro R
    let π : X ⟶ Arche.SetQuotients.Classes R := ↾Arche.SetQuotients.project R
    have onto : Function.Surjective π := Arche.SetQuotients.classOnto R
    refine ⟨Quotient.mk _ ⟨_, π, (Arche.Cancellation.epiSet π).mpr onto⟩, Setoid.ext fun a b => ?_⟩
    exact Arche.SetQuotients.classTest R a b
  · rintro ⟨M, f, g, h⟩
    -- The inclusion is injective, so the two arrows are equal.
    have same : f = g := MonCat.hom_ext (MonoidHom.ext fun m =>
      positivesInjective (ConcreteCategory.congr_hom h.fork m))
    obtain ⟨r, hr, _⟩ := h.mediate _ (𝟙 _) (by rw [same])
    exact noRetraction r.hom fun n => ConcreteCategory.congr_hom hr n

/-- cat.limits.common-ground, the paragraph on subobjects: a monic arrow of monoids that is no equaliser. -/
theorem inclusionNoEqualiser :
    Mono FunctionCategories.positives ∧ Epi FunctionCategories.positives ∧ ¬ IsIso FunctionCategories.positives ∧
    ¬ ∃ (Y : MonCat.{0}) (f g : MonCat.of FunctionCategories.PosRat ⟶ Y),
      Equaliser FunctionCategories.positives f g := by
  obtain ⟨monic, epic, notIso⟩ := FunctionCategories.unbalancedMonoids
  exact ⟨monic, epic, notIso, Equalisers.epic.2 _ monic epic notIso⟩

end Quotients

/-! ### Limits and exponentials -/

section Apart

open FamiliarLimits Transposes

/-- cat.limits.exponentials-apart.proof, step 1 (families). `S` lies in any universe. -/
theorem familyOfValues {B : Type w} {K : Type v} {S : Type u} (a : B → S → K) :
    ∃! g : S → B → K, ∀ b s, g s b = a b s :=
  ⟨fun s b => a b s, fun _ _ => rfl, fun _ h => funext fun s => funext fun b => h b s⟩

/-- The evaluations at the members of `B`, as arrows of the category of sets. -/
def evAt (B K : Type u) (b : B) : (B → K) ⟶ K := ↾fun h => h b

/-- cat.limits.exponentials-apart, part 1. -/
theorem functionsProduct (B K : Type u) : FamilyProduct (X := fun _ : B => K) (evAt B K) := by
  intro S a
  obtain ⟨g, hg, only⟩ := familyOfValues fun b s => a b s
  refine ⟨↾g, fun b => ConcreteCategory.hom_ext _ _ (hg b), fun k hk => ?_⟩
  exact ConcreteCategory.hom_ext _ _ (congrFun (only (fun s => k s) fun b s => types_congr_hom (hk b) s))

variable {J : Type u} [Quiver.{t} J]

/-- The families of elements that match along every edge. -/
def matching (D : Diagram J GrpCat.{u}) : Subgroup (∀ j, D.obj j) where
  carrier := {x | ∀ {i j : J} (e : i ⟶ j), D.map e (x i) = x j}
  mul_mem' hx hy _ _ e := (map_mul (D.map e).hom _ _).trans (congrArg₂ (· * ·) (hx e) (hy e))
  one_mem' := fun e => map_one (D.map e).hom
  inv_mem' hx _ _ e := (map_inv (D.map e).hom _).trans (congrArg (·⁻¹) (hx e))

/-- Every small diagram of groups has a limit (cat.complete.standard). -/
theorem groupLimit (D : Diagram J GrpCat.{u}) : ∃ (L : GrpCat.{u}) (l : ∀ j, L ⟶ D.obj j), Limit D l := by
  refine ⟨GrpCat.of (matching D),
    fun j => GrpCat.ofHom ((Pi.evalMonoidHom (fun j => D.obj j) j).comp (matching D).subtype), ?_, ?_⟩
  · exact fun e => GrpCat.hom_ext (MonoidHom.ext fun x => x.2 e)
  · intro S a ha
    let m : S →* matching D := (MonoidHom.pi fun j => (a j).hom).codRestrict (matching D)
      fun s _ _ e => ConcreteCategory.congr_hom (ha e) s
    refine ⟨GrpCat.ofHom m, fun j => rfl, fun k hk => GrpCat.hom_ext (MonoidHom.ext fun s => ?_)⟩
    exact Subtype.ext (funext fun j => ConcreteCategory.congr_hom (hk j) s)

open Monoid in
/-- The relations that identify an element with its image along an edge. -/
def glue (D : Diagram J GrpCat.{u}) : Subgroup (CoprodI fun j => D.obj j) :=
  Subgroup.normalClosure {z | ∃ (i j : J) (e : i ⟶ j) (x : D.obj i),
    z = (CoprodI.of (M := fun j => D.obj j) (i := j) (D.map e x))⁻¹ * CoprodI.of (M := fun j => D.obj j) (i := i) x}

instance (D : Diagram J GrpCat.{u}) : (glue D).Normal := Subgroup.normalClosure_normal

open Monoid in
/-- Every small diagram of groups has a colimit (cat.cocomplete.standard). -/
theorem groupColimit (D : Diagram J GrpCat.{u}) : ∃ (L : GrpCat.{u}) (l : ∀ j, D.obj j ⟶ L), Colimit D l := by
  classical
  refine ⟨GrpCat.of ((CoprodI fun j => D.obj j) ⧸ glue D),
    fun j => GrpCat.ofHom ((QuotientGroup.mk' (glue D)).comp (CoprodI.of (M := fun j => D.obj j) (i := j))), ?_, ?_⟩
  · exact fun {i j} e => GrpCat.hom_ext (MonoidHom.ext fun x =>
      QuotientGroup.eq.mpr (Subgroup.subset_normalClosure ⟨i, j, e, x, rfl⟩))
  · intro S a ha
    let m : (CoprodI fun j => D.obj j) →* S := CoprodI.lift fun j => (a j).hom
    have dies : glue D ≤ m.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, j, e, x, rfl⟩
      have same : (a j).hom (D.map e x) = (a i).hom x := ConcreteCategory.congr_hom (ha e) x
      change m _ = 1
      rw [map_mul, map_inv, CoprodI.lift_of, CoprodI.lift_of, same, inv_mul_cancel]
    refine ⟨GrpCat.ofHom (QuotientGroup.lift (glue D) m dies),
      fun j => GrpCat.hom_ext (MonoidHom.ext fun x =>
        CoprodI.lift_of (fun j => (a j).hom) x), fun k hk => GrpCat.hom_ext ?_⟩
    refine QuotientGroup.monoidHom_ext _ (CoprodI.ext_hom _ _ fun j => MonoidHom.ext fun x => ?_)
    exact (ConcreteCategory.congr_hom (hk j) x).trans (CoprodI.lift_of (fun j => (a j).hom) x).symm

/-- cat.limits.exponentials-apart, parts 1 to 3. -/
theorem exponentialsApart :
    ((∀ {B : Type w} {K : Type v} {S : Type u} (a : B → S → K), ∃! g : S → B → K, ∀ b s, g s b = a b s) ∧
      (∀ B K : Type u, IsExp setChoice (setEv B K) ∧ FamilyProduct (X := fun _ : B => K) (evAt B K) ∧
        Limit (family (C := Type u) fun _ : B => K) (evAt B K)) ∧
      ∀ B K : Type u, IsEmpty B → Terminal (C := Type u) (B → K)) ∧
    ((∀ {J : Type u} [Quiver.{t} J] (D : Diagram J GrpCat.{u}),
        (∃ (L : GrpCat.{u}) (l : ∀ j, L ⟶ D.obj j), Limit D l) ∧
        ∃ (L : GrpCat.{u}) (l : ∀ j, D.obj j ⟶ L), Colimit D l) ∧
      (∀ {B K : GrpCat.{u}} (f : B →* K), f ≠ 1 →
        (¬ ∃ (E Q : GrpCat.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) ∧
        ∃ (P : GrpCat.{u}) (p : ∀ _ : B, P ⟶ K), FamilyProduct p ∧
          ¬ ∃ (Q : GrpCat.{u}) (q₁ : Q ⟶ P) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) ∧
      MonoidHom.id (ULift.{u} (Multiplicative ℤ)) ≠ 1) ∧
    (CartesianClosed (CartesianClosedLaws.Some (Nonempty : Type u → Prop)) ∧
      ¬ Equalisers.HasEqualisers (CartesianClosedLaws.Some (Nonempty : Type u → Prop))) := by
  refine ⟨⟨familyOfValues, fun B K => ⟨setExp B K, functionsProduct B K,
      ((noEdge (family (C := Type u) fun _ : B => K)).2 _).mpr (functionsProduct B K)⟩, fun B K none S => ?_⟩,
    ⟨fun D => ⟨groupLimit D, groupColimit D⟩, fun {B K} f nontrivial => ?_, fun same => ?_⟩,
    CartesianClosedLaws.nonemptySets.1, CartesianClosedLaws.nonemptySets.2.2.1⟩
  · exact ⟨↾fun _ b => none.elim b, fun g => ConcreteCategory.hom_ext _ _ fun s => funext fun b => none.elim b⟩
  · have missing := (InitialInClosed.nullObject.{0, u, 0}.2.1).1 f nontrivial
    obtain ⟨P, p, hp⟩ := groupLimit (family fun _ : B => K)
    exact ⟨missing, P, p, ((noEdge (family fun _ : B => K)).2 p).mp hp,
      fun ⟨Q, q₁, q₂, ev, h⟩ => missing ⟨P, Q, q₁, q₂, ev, h⟩⟩
  · have value : (⟨.ofAdd 1⟩ : ULift.{u} (Multiplicative ℤ)) = 1 := DFunLike.congr_fun same _
    exact absurd (congrArg (fun x => Multiplicative.toAdd (ULift.down x)) value) (by decide)

end Apart

end Arche.Lessons.Category.Cautions
