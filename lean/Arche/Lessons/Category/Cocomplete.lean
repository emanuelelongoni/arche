import Arche.Lessons.Category.CompleteCategories
import Arche.Lessons.Category.Coequalisers

/-!
Colimits from coproducts and coequalisers, by duality, and categories with all finite or small limits
and not all colimits (issue 516). In Lean, `f ≫ g` is the prose `g ∘ f`. Limits and colimits are those of
`Universal`. Mathlib's limits and colimits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Cocomplete

open scoped Topology
open CategoryTheory Opposite Arche.Lessons.Category.Universal LimitCones FamiliarLimits FiniteLimits
open Equalisers (HasEqualisers)
open Coequalisers (HasCoequalisers)
open FiniteProducts (HasBinaryProducts HasBinaryCoproducts)
open CompleteCategories (Below belowFinite belowNoLeast)

universe v u w t s

/-! ### cat.cocomplete.cocomplete -/

section Definitions

/-- The diagram has a colimit. -/
def HasColimit {C : Type u} [Category.{v} C] {J : Type w} [Quiver.{t} J] (D : Diagram J C) : Prop :=
  ∃ (L : C) (l : ∀ j, D.obj j ⟶ L), Colimit D l

/-- cat.cocomplete.cocomplete. A colimit for every diagram with finitely many indices and finitely many
edges in all. -/
def FinitelyCocomplete (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type w) [Quiver.{t} J] [Finite J] [Finite (Edge J)] (D : Diagram J C), HasColimit D

/-- cat.cocomplete.cocomplete. A colimit for every small diagram. A set is a type in bijection with one
of the universe `s`. -/
def HasSmallColimits (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type w) [Quiver.{t} J] [Small.{s} J] [Small.{s} (Edge J)] (D : Diagram J C), HasColimit D

/-- The edges of the reversed shape are the edges of the shape. -/
def flip {J : Type w} [Quiver.{t} J] : Edge Jᵒᵖ ≃ Edge J where
  toFun e := ⟨e.2.1.unop, e.1.unop, e.2.2.unop⟩
  invFun e := ⟨op e.2.1, op e.1, e.2.2.op⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {J : Type w} [Quiver.{t} J] [Finite (Edge J)] : Finite (Edge Jᵒᵖ) := Finite.of_equiv _ flip.symm
instance {J : Type w} [Quiver.{t} J] [Small.{s} (Edge J)] : Small.{s} (Edge Jᵒᵖ) :=
  small_of_injective flip.injective
instance {J : Type w} [Finite J] : Finite Jᵒᵖ := Finite.of_equiv _ equivToOpposite
instance {J : Type w} [Small.{s} J] : Small.{s} Jᵒᵖ := small_of_injective unop_injective

variable {C : Type u} [Category.{v} C] {J : Type w} [Quiver.{t} J]

/-- A diagram in the opposite category, read in `C`. -/
def unreverse (D : Diagram J Cᵒᵖ) : Diagram Jᵒᵖ C where
  obj j := (D.obj j.unop).unop
  map e := (D.map e.unop).unop

/-- Reversing twice gives back the diagram, so nothing changes for its limits. -/
theorem twice {D : Diagram J Cᵒᵖ} (h : HasLimit (reverse (unreverse D))) : HasLimit D := by
  obtain ⟨L, l, hl⟩ := h
  refine ⟨L, fun j => l (op (op j)), fun e => hl.cone e.op.op, fun S a ha => ?_⟩
  obtain ⟨z, hz, only⟩ := hl.mediate S (fun j => a j.unop.unop) fun e => ha e.unop.unop
  exact ⟨z, fun j => hz (op (op j)), fun z' hz' => only z' fun j => hz' j.unop.unop⟩

/-- A colimit of `D` is a limit of the reversed diagram. -/
theorem hasColimit_iff (D : Diagram J C) : HasColimit D ↔ HasLimit (reverse D) :=
  ⟨fun ⟨L, l, h⟩ => ⟨op L, star l, (colimit_iff l).mp h⟩,
    fun ⟨L, l, h⟩ => ⟨L.unop, unstar l, (colimit_iff (unstar l)).mpr h⟩⟩

/-- A limit of a diagram read in `C` gives a colimit in the opposite category. -/
theorem colimitOp {D : Diagram J Cᵒᵖ} (h : HasLimit (unreverse D)) : HasColimit D := by
  obtain ⟨L, l, hl⟩ := h
  refine ⟨op L, fun j => (l (op j)).op, fun e => Quiver.Hom.unop_inj (hl.cone e.op), fun S a ha => ?_⟩
  obtain ⟨z, hz, only⟩ := hl.mediate S.unop (fun j => (a j.unop).unop) fun e =>
    congrArg Quiver.Hom.unop (ha e.unop)
  exact ⟨z.op, fun j => Quiver.Hom.unop_inj (hz (op j)), fun z' hz' =>
    Quiver.Hom.unop_inj (only z'.unop fun j => congrArg Quiver.Hom.unop (hz' j.unop))⟩

/-- cat.cocomplete.cocomplete, the dual of completeness, for finite shapes. -/
theorem finitelyDual : FinitelyCocomplete.{v, u, w, t} C ↔ FinitelyComplete.{v, u, w, t} Cᵒᵖ :=
  ⟨fun h J _ _ _ D => twice ((hasColimit_iff _).mp (h Jᵒᵖ (unreverse D))),
    fun h J _ _ _ D => (hasColimit_iff D).mpr (h Jᵒᵖ (reverse D))⟩

/-- cat.cocomplete.cocomplete, the dual of completeness, for small shapes. -/
theorem smallDual : HasSmallColimits.{v, u, w, t, s} C ↔ Complete.{v, u, w, t, s} Cᵒᵖ :=
  ⟨fun h J _ _ _ D => twice ((hasColimit_iff _).mp (h Jᵒᵖ (unreverse D))),
    fun h J _ _ _ D => (hasColimit_iff D).mpr (h Jᵒᵖ (reverse D))⟩

theorem oppositeCocomplete (h : FinitelyComplete.{v, u, w, t} C) :
    FinitelyCocomplete.{v, u, w, t} Cᵒᵖ :=
  fun J _ _ _ D => colimitOp (h Jᵒᵖ (unreverse D))

end Definitions

/-! ### cat.cocomplete.few-colimits -/

section Few
variable {C : Type u} [Category.{v} C]

/-- cat.cocomplete.few-colimits.proof-by-duality step 1, the line on coequalisers. -/
theorem coequaliserDictionary : HasCoequalisers C ↔ HasEqualisers Cᵒᵖ := by
  constructor
  · intro h X Y f g
    obtain ⟨Q, q, hq⟩ := h Y.unop X.unop f.unop g.unop
    exact ⟨op Q, q.op, (Coequalisers.definition.{u, v, 0, 0}.1 _ _ q).mp hq⟩
  · intro h X Y f g
    obtain ⟨E, e, he⟩ := h (op Y) (op X) f.op g.op
    exact ⟨E.unop, e.unop, (Coequalisers.definition.{u, v, 0, 0}.1 f g e.unop).mpr he⟩

/-- cat.cocomplete.few-colimits.proof-by-duality step 1, the line on coproducts of families. -/
theorem familyDictionary :
    (∀ (I : Type s) (X : I → C), ∃ (P : C) (i : ∀ j, X j ⟶ P), FamilyCoproduct i) ↔
      ∀ (I : Type s) (X : I → Cᵒᵖ), ∃ (P : Cᵒᵖ) (p : ∀ j, P ⟶ X j), FamilyProduct p := by
  constructor
  · intro h I X
    obtain ⟨P, i, hi⟩ := h I fun j => (X j).unop
    exact ⟨op P, fun j => (i j).op, (FiniteProducts.dictionary i).mp hi⟩
  · intro h I X
    obtain ⟨P, p, hp⟩ := h I fun j => op (X j)
    exact ⟨P.unop, fun j => (p j).unop, (FiniteProducts.dictionary fun j => (p j).unop).mpr hp⟩

variable {J : Type w} [Quiver.{t} J] (D : Diagram J C) {S T : C} {σ : ∀ e : Edge J, D.obj e.1 ⟶ S}
  {i : ∀ j, D.obj j ⟶ T}

/-- cat.cocomplete.few-colimits.proof-by-duality step 2 (construction). -/
theorem colimitOfCoequaliser (hS : FamilyCoproduct σ) (hT : FamilyCoproduct i) {v w : S ⟶ T}
    (hv : ∀ e, σ e ≫ v = i e.1) (hw : ∀ e, σ e ≫ w = D.map e.2.2 ≫ i e.2.1) {L : C} {q : T ⟶ L}
    (hq : Coequaliser v w q) : Colimit D fun j => i j ≫ q := by
  -- `T` is a product of the objects of the reversed diagram.
  have hP : FamilyProduct (X := (reverse D).obj) fun j => (i j.unop).op := by
    intro Z a
    obtain ⟨z, hz, only⟩ := (FiniteProducts.dictionary i).mp hT Z fun j => a (op j)
    exact ⟨z, fun j => hz j.unop, fun z' hz' => only z' fun j => hz' (op j)⟩
  -- `S` is a product of the targets of its edges.
  have hQ : FamilyProduct (X := fun e : Edge Jᵒᵖ => (reverse D).obj e.2.1) fun e => (σ (flip e)).op := by
    intro Z a
    obtain ⟨z, hz, only⟩ := (FiniteProducts.dictionary σ).mp hS Z fun e => a (flip.symm e)
    exact ⟨z, fun e => hz (flip e), fun z' hz' => only z' fun e => hz' (flip.symm e)⟩
  -- `v` and `w` are the two arrows of the theorem on limits.
  have reads : Reads (reverse D) (fun j => (i j.unop).op) (fun e => (σ (flip e)).op) v.op :=
    fun e => congrArg Quiver.Hom.op (hv (flip e))
  have sends : Sends (reverse D) (fun j => (i j.unop).op) (fun e => (σ (flip e)).op) w.op :=
    fun e => congrArg Quiver.Hom.op (hw (flip e))
  exact (colimit_iff _).mpr (limitOfEqualiser (reverse D) hP hQ reads sends
    ((Coequalisers.definition.{u, v, 0, 0}.1 v w q).mp hq))

omit [Quiver J] in
/-- cat.cocomplete.few-colimits.proof-by-duality, clauses 1 to 3. -/
theorem fewColimits :
    (∀ {J : Type w} [Quiver.{t} J] (D : Diagram J C) {S T : C} {σ : ∀ e : Edge J, D.obj e.1 ⟶ S}
      {i : ∀ j, D.obj j ⟶ T}, FamilyCoproduct σ → FamilyCoproduct i →
      (∃! v : S ⟶ T, ∀ e, σ e ≫ v = i e.1) ∧ (∃! w : S ⟶ T, ∀ e, σ e ≫ w = D.map e.2.2 ≫ i e.2.1) ∧
      ∀ {v w : S ⟶ T}, (∀ e, σ e ≫ v = i e.1) → (∀ e, σ e ≫ w = D.map e.2.2 ≫ i e.2.1) →
        ∀ {L : C} {q : T ⟶ L}, Coequaliser v w q → Colimit D fun j => i j ≫ q) ∧
    (FinitelyCocomplete.{v, u, w, t} C ↔
      (∃ I : C, Initial I) ∧ HasBinaryCoproducts C ∧ HasCoequalisers C) ∧
    (HasSmallColimits.{v, u, s, s, s} C ↔
      (∀ (I : Type s) (X : I → C), ∃ (P : C) (i : ∀ j, X j ⟶ P), FamilyCoproduct i) ∧
        HasCoequalisers C) ∧
    (HasSmallColimits.{v, u, s, s, s} C → HasSmallColimits.{v, u, w, t, s} C ∧
      FinitelyCocomplete.{v, u, w, t} C) := by
  refine ⟨fun D S T σ i hS hT => ⟨hS T fun e => i e.1, hS T fun e => D.map e.2.2 ≫ i e.2.1,
    fun hv hw _ _ hq => colimitOfCoequaliser D hS hT hv hw hq⟩, ?_, ?_, fun h => ?_⟩
  · -- Step 3.
    rw [finitelyDual, (finiteLimits Cᵒᵖ).1, FiniteProducts.endDictionary, FiniteProducts.binaryDictionary,
      coequaliserDictionary]
  · -- Step 4.
    rw [smallDual, (smallLimits.{v, u, 0, 0, s} Cᵒᵖ).1, familyDictionary, coequaliserDictionary]
  · have all := (smallLimits.{v, u, w, t, s} Cᵒᵖ).2 (smallDual.mp h)
    exact ⟨smallDual.mpr all.1, finitelyDual.mpr all.2.2⟩

end Few

/-! ### Colimits in an order -/

section Orders
variable {P : Type u} [Preorder P]

/-- Clause 1 of cat.complete.poset read for upper bounds. -/
theorem colimits_iff {J : Type w} [Quiver.{t} J] (D : Diagram J P) (l : P) :
    (∃ a : ∀ j, D.obj j ⟶ l, Colimit D a) ↔ IsLUB (Set.range D.obj) l := by
  have cocones (b : P) : (∃ a : ∀ j, D.obj j ⟶ b, Cocone D a) ↔ b ∈ upperBounds (Set.range D.obj) := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨a, _⟩ _ ⟨j, rfl⟩
      exact leOfHom (a j)
    · exact ⟨fun j => homOfLE (h ⟨j, rfl⟩), fun _ => Subsingleton.elim _ _⟩
  constructor
  · rintro ⟨a, h⟩
    refine ⟨(cocones l).mp ⟨a, h.cocone⟩, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := (cocones b).mpr hb
    exact leOfHom (h.mediate b c hc).choose
  · rintro ⟨above, least⟩
    obtain ⟨a, ha⟩ := (cocones l).mpr above
    refine ⟨a, ha, fun b c hc => ?_⟩
    have le : l ≤ b := least ((cocones b).mp ⟨c, hc⟩)
    exact ⟨homOfLE le, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- Enough for completeness, for shapes in any universes. -/
theorem completeOf (h : ∀ S : Set P, Small.{s} S → ∃ m, IsGLB S m) : Complete.{u, u, w, t, s} P := by
  intro J _ _ _ D
  obtain ⟨m, hm⟩ := h (Set.range D.obj) inferInstance
  exact ⟨m, (CompleteCategories.limits_iff D m).mpr hm⟩

/-- Any arrow is a coequaliser of two equal arrows. -/
theorem coequalisers : HasCoequalisers P := fun X Y f g => by
  obtain rfl : f = g := Subsingleton.elim _ _
  exact ⟨Y, 𝟙 Y, Coequalisers.definition.{u, u, 0, 0}.2.1 f⟩

end Orders

/-- cat.cocomplete.cocomplete, the remarks. Finite diagrams are small, the two conditions are those of
the opposite category, the small instances, and the natural numbers. -/
theorem cocomplete :
    (∀ {C : Type u} [Category.{v} C],
      (FinitelyCocomplete.{v, u, w, t} C ↔ FinitelyComplete.{v, u, w, t} Cᵒᵖ) ∧
      (HasSmallColimits.{v, u, w, t, s} C ↔ Complete.{v, u, w, t, s} Cᵒᵖ) ∧
      (HasSmallColimits.{v, u, w, t, s} C → FinitelyCocomplete.{v, u, w, t} C) ∧
      (FinitelyCocomplete.{v, u, w, t} C →
        (∃ I : C, Initial I) ∧ HasBinaryCoproducts C ∧ HasCoequalisers C)) ∧
    Initial (0 : ℕ) ∧ (∀ m n : ℕ, Coproduct (homOfLE (le_max_left m n)) (homOfLE (le_max_right m n))) ∧
    HasCoequalisers ℕ ∧ FinitelyCocomplete.{0, 0, w, t} ℕ ∧
    (¬ ∃ (V : ℕ) (a : ∀ j, (family fun n : ℕ => n).obj j ⟶ V), Cocone (family fun n : ℕ => n) a) ∧
    ¬ HasSmallColimits.{0, 0, 0, 0, s} ℕ := by
  have zero : Initial (0 : ℕ) := (TerminalObjects.initial_iff 0).mpr Nat.zero_le
  have larger (m n : ℕ) : Coproduct (homOfLE (le_max_left m n)) (homOfLE (le_max_right m n)) :=
    (FiniteProducts.order_coproduct _ _).mpr fun _ => max_le
  have none : ¬ ∃ (V : ℕ) (a : ∀ j, (family fun n : ℕ => n).obj j ⟶ V),
      Cocone (family fun n : ℕ => n) a := by
    rintro ⟨V, a, _⟩
    have : V + 1 ≤ V := leOfHom (a (V + 1 : ℕ))
    omega
  refine ⟨fun {C} _ => ⟨finitelyDual, smallDual, fun h J _ _ _ D => h J D,
      fewColimits.{v, u, w, t, 0}.2.1.mp⟩, zero, larger, coequalisers,
    fewColimits.{0, 0, w, t, 0}.2.1.mpr ⟨⟨0, zero⟩, fun m n => ⟨_, _, _, larger m n⟩, coequalisers⟩,
    none, fun h => ?_⟩
  have : IsEmpty (Edge (Points ℕ)) := ⟨fun e => isEmptyElim e.2.2⟩
  have : Small.{s} (Points ℕ) := inferInstanceAs (Small.{s} ℕ)
  obtain ⟨V, a, ha⟩ := h (Points ℕ) (family fun n : ℕ => n)
  exact none ⟨V, a, ha.cocone⟩

/-! ### cat.cocomplete.from-limits -/

section FromLimits

/-- An element below all, two unrelated elements, and a descending chain above them. -/
inductive Fan
  | zero
  | a
  | b
  | c (n : ℕ)

def Fan.Below : Fan → Fan → Prop
  | .zero, _ => True
  | .a, .a => True
  | .b, .b => True
  | .a, .c _ => True
  | .b, .c _ => True
  | .c m, .c n => n ≤ m
  | _, _ => False

instance : PartialOrder Fan where
  le := Fan.Below
  le_refl x := by cases x <;> simp [Fan.Below]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp only [Fan.Below] <;> first | tauto | omega
  le_antisymm x y := by
    cases x <;> cases y <;> simp only [Fan.Below] <;> first | tauto | (intro h h'; congr 1; omega)

/-- Fan, clause by clause. -/
theorem fan :
    (∀ x : Fan, .zero ≤ x) ∧ (∀ n, Fan.a ≤ .c n ∧ Fan.b ≤ .c n) ∧ ¬ Fan.a ≤ .b ∧ ¬ Fan.b ≤ .a ∧
    ∀ m n, Fan.c m ≤ .c n ↔ n ≤ m :=
  ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩, id, id, fun _ _ => Iff.rfl⟩

theorem fanFinite : (∃ g : Fan, ∀ x, x ≤ g) ∧ ∀ x y : Fan, ∃ m, IsGLB {x, y} m := by
  have top (x : Fan) : x ≤ .c 0 := by cases x <;> first | exact trivial | exact Nat.zero_le _
  -- Of two comparable elements the smaller one is the greatest lower bound.
  have smaller {x y : Fan} (h : x ≤ y) : IsGLB {x, y} x := by
    refine ⟨?_, fun s hs => hs (by simp)⟩
    rintro _ (rfl | rfl)
    · exact le_rfl
    · exact h
  have swap {x y m : Fan} (h : IsGLB {x, y} m) : IsGLB {y, x} m := Set.pair_comm x y ▸ h
  have apart : IsGLB {Fan.a, .b} .zero := by
    refine ⟨fun _ _ => trivial, fun s hs => ?_⟩
    have ha : s ≤ .a := hs (by simp)
    have hb : s ≤ .b := hs (by simp)
    cases s
    · exact trivial
    · exact hb.elim
    · exact ha.elim
    · exact ha.elim
  refine ⟨⟨_, top⟩, fun x y => ?_⟩
  rcases x with _ | _ | _ | m <;> rcases y with _ | _ | _ | n
  all_goals try first
    | exact ⟨_, apart⟩
    | exact ⟨_, swap apart⟩
    | exact ⟨_, smaller trivial⟩
    | exact ⟨_, swap (smaller trivial)⟩
  rcases le_total m n with h | h
  · exact ⟨_, swap (smaller (show Fan.c n ≤ .c m from h))⟩
  · exact ⟨_, smaller (show Fan.c m ≤ .c n from h)⟩

/-- The upper bounds of the two elements are the members of the chain, and none is the least. -/
theorem fanNoCoproduct :
    (∀ x : Fan, Fan.a ≤ x ∧ Fan.b ≤ x ↔ ∃ n, x = .c n) ∧
    ¬ ∃ (m : Fan) (i : .a ⟶ m) (j : .b ⟶ m), Coproduct i j := by
  have above (x : Fan) : Fan.a ≤ x ∧ Fan.b ≤ x ↔ ∃ n, x = .c n := by
    constructor
    · rintro ⟨ha, hb⟩
      cases x with
      | zero => exact ha.elim
      | a => exact hb.elim
      | b => exact ha.elim
      | c n => exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨trivial, trivial⟩
  refine ⟨above, ?_⟩
  rintro ⟨m, i, j, h⟩
  obtain ⟨n, rfl⟩ := (above m).mp ⟨leOfHom i, leOfHom j⟩
  have least := (FiniteProducts.order_coproduct i j).mp h (.c (n + 1)) trivial trivial
  have : n + 1 ≤ n := least
  omega

/-- The reversed ordinals of a universe. Every set of them has a greatest lower bound, and there is no
least one. -/
theorem reversedOrdinals :
    ¬ Small.{s} Ordinal.{s}ᵒᵈ ∧
    (∀ S : Set Ordinal.{s}ᵒᵈ, Small.{s} S → ∃ m, IsGLB S m) ∧
    Complete.{s + 1, s + 1, w, t, s} Ordinal.{s}ᵒᵈ ∧ ¬ ∃ I : Ordinal.{s}ᵒᵈ, Initial I := by
  have bound (S : Set Ordinal.{s}ᵒᵈ) (hS : Small.{s} S) : ∃ m, IsGLB S m := by
    -- A set of ordinals has a least upper bound.
    have small : Small.{s} (OrderDual.toDual ⁻¹' S : Set Ordinal.{s}) := hS
    have bounded : BddAbove (OrderDual.toDual ⁻¹' S : Set Ordinal.{s}) :=
      Ordinal.bddAbove_of_small
    obtain ⟨m, hm⟩ : ∃ m, IsLUB (OrderDual.toDual ⁻¹' S : Set Ordinal.{s}) m := by
      -- The least of the upper bounds.
      obtain ⟨m, hm, least⟩ := Ordinal.lt_wf.has_min _ bounded
      exact ⟨m, hm, fun u hu => not_lt.mp (least u hu)⟩
    exact ⟨OrderDual.toDual m, fun x hx => hm.1 hx, fun x hx => hm.2 fun y hy => hx hy⟩
  refine ⟨?_, bound, completeOf bound, ?_⟩
  · -- If they formed a set, they would have an upper bound.
    intro h
    have small : Small.{s} (Set.univ : Set Ordinal.{s}) :=
      small_of_injective (β := Ordinal.{s}ᵒᵈ) (f := fun x => OrderDual.toDual x.1)
        fun _ _ h => Subtype.ext h
    obtain ⟨m, hm⟩ := Ordinal.bddAbove_of_small (s := (Set.univ : Set Ordinal.{s}))
    exact absurd (hm (Set.mem_univ (Order.succ m))) (not_le.mpr (Order.lt_succ m))
  · rintro ⟨I, hI⟩
    have below : Order.succ (OrderDual.ofDual I) ≤ OrderDual.ofDual I :=
      (TerminalObjects.initial_iff I).mp hI (OrderDual.toDual (Order.succ (OrderDual.ofDual I)))
    exact absurd (Order.lt_succ (OrderDual.ofDual I)) (not_lt.mpr below)

/-- cat.cocomplete.from-limits.witness, the three examples, with the statement on opposite categories
and the case of a small partial order. -/
theorem fromLimits :
    (FinitelyComplete.{0, 0, w, t} Below ∧ (¬ ∃ I : Below, Initial I) ∧
      ¬ FinitelyCocomplete.{0, 0, w, t} Below) ∧
    (FinitelyComplete.{0, 0, w, t} Fan ∧ Initial Fan.zero ∧
      (∀ x : Fan, Fan.a ≤ x ∧ Fan.b ≤ x ↔ ∃ n, x = .c n) ∧
      (¬ ∃ (m : Fan) (i : .a ⟶ m) (j : .b ⟶ m), Coproduct i j) ∧
      ¬ FinitelyCocomplete.{0, 0, w, t} Fan) ∧
    (¬ Small.{s} Ordinal.{s}ᵒᵈ ∧ Complete.{s + 1, s + 1, w, t, s} Ordinal.{s}ᵒᵈ ∧
      (¬ ∃ I : Ordinal.{s}ᵒᵈ, Initial I) ∧ ¬ FinitelyCocomplete.{s + 1, s + 1, w, t} Ordinal.{s}ᵒᵈ) ∧
    (∀ {C : Type u} [Category.{v} C], FinitelyComplete.{v, u, w, t} C →
      ¬ FinitelyCocomplete.{v, u, w, t} C →
      FinitelyCocomplete.{v, u, w, t} Cᵒᵖ ∧ ¬ FinitelyComplete.{v, u, w, t} Cᵒᵖ) ∧
    ∀ (P : Type u) [PartialOrder P] [Small.{s} P], Complete.{u, u, u, t, s} P →
      (∀ S : Set P, ∃ m, IsLUB S m) ∧ HasSmallColimits.{u, u, w, t, s} P := by
  have below : ¬ ∃ I : Below, Initial I := fun ⟨I, hI⟩ =>
    belowNoLeast ⟨I, (TerminalObjects.initial_iff I).mp hI⟩
  have few {C : Type u} [Category.{v} C] (h : FinitelyCocomplete.{v, u, w, t} C) :=
    fewColimits.{v, u, w, t, 0}.2.1.mp h
  refine ⟨⟨CompleteCategories.finite_iff.mpr belowFinite, below,
      fun h => below (fewColimits.{0, 0, w, t, 0}.2.1.mp h).1⟩,
    ⟨CompleteCategories.finite_iff.mpr fanFinite, (TerminalObjects.initial_iff _).mpr fan.1,
      fanNoCoproduct.1, fanNoCoproduct.2,
      fun h => fanNoCoproduct.2 ((fewColimits.{0, 0, w, t, 0}.2.1.mp h).2.1 .a .b)⟩,
    ⟨reversedOrdinals.{w, t, s}.1, reversedOrdinals.2.2.1, reversedOrdinals.{w, t, s}.2.2.2,
      fun h => reversedOrdinals.{w, t, s}.2.2.2 (fewColimits.{s + 1, s + 1, w, t, 0}.2.1.mp h).1⟩,
    fun {C} _ h h' => ⟨oppositeCocomplete h, fun h'' => h' (finitelyDual.mpr h'')⟩, fun P _ _ h => ?_⟩
  have lattice := CompleteCategories.completeLattice.{u, t, s} (P := P)
  have all := lattice.2.mp (lattice.1.mp h)
  refine ⟨fun S => (all S).2, fun J _ _ _ D => ?_⟩
  obtain ⟨m, hm⟩ := (all (Set.range D.obj)).2
  exact ⟨m, (colimits_iff D m).mpr hm⟩

end FromLimits

/-! ### cat.cocomplete.disjoint-unions -/

section Unions

/-- cat.cocomplete.disjoint-unions.proof step 1 (sets). The sets and the test set lie in any
universes. -/
theorem setCopairing {J : Type w} (X : J → Type v) {S : Type s} (a : ∀ j, X j → S) :
    ∃! u : (Σ j, X j) → S, ∀ j, (fun x => u ⟨j, x⟩) = a j := by
  refine ⟨fun p => a p.1 p.2, fun _ => rfl, fun u' hu' => funext ?_⟩
  rintro ⟨j, x⟩
  exact congrFun (hu' j) x

variable {J : Type w} (X : J → Type v) [∀ j, TopologicalSpace (X j)]

/-- cat.cocomplete.disjoint-unions.proof step 2 (topology). Inverse images commute with unions and
intersections. -/
@[reducible] def unionTopology : TopologicalSpace (Σ j, X j) where
  IsOpen U := ∀ j, IsOpen ((fun x => (⟨j, x⟩ : Σ j, X j)) ⁻¹' U)
  isOpen_univ _ := by
    rw [Set.preimage_univ]
    exact isOpen_univ
  isOpen_inter U V hU hV j := by
    rw [Set.preimage_inter]
    exact (hU j).inter (hV j)
  isOpen_sUnion F hF j := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun U hU => hF U hU j

theorem injectionContinuous (j : J) :
    letI := unionTopology X
    Continuous fun x => (⟨j, x⟩ : Σ j, X j) :=
  letI := unionTopology X
  continuous_def.mpr fun _ hU => hU j

/-- Every union of parts is open. One part is the case `A = {j}`. -/
theorem partsOpen (A : Set J) : IsOpen[unionTopology X] {p : Σ j, X j | p.1 ∈ A} := by
  intro j
  by_cases h : j ∈ A
  · have : ((fun x => (⟨j, x⟩ : Σ j, X j)) ⁻¹' {p | p.1 ∈ A}) = Set.univ := Set.eq_univ_of_forall fun _ => h
    rw [this]
    exact isOpen_univ
  · have : ((fun x => (⟨j, x⟩ : Σ j, X j)) ⁻¹' {p | p.1 ∈ A}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ => h
    rw [this]
    exact isOpen_empty

/-- cat.cocomplete.disjoint-unions.proof step 3 (continuous). -/
theorem continuousOut {S : Type s} [TopologicalSpace S] (u : (Σ j, X j) → S) :
    letI := unionTopology X
    Continuous u ↔ ∀ j, Continuous fun x => u ⟨j, x⟩ := by
  let _ := unionTopology X
  refine ⟨fun h j => h.comp (injectionContinuous X j), fun h => continuous_def.mpr fun W hW j => ?_⟩
  have same : (fun x => (⟨j, x⟩ : Σ j, X j)) ⁻¹' (u ⁻¹' W) = (fun x => u ⟨j, x⟩) ⁻¹' W := rfl
  rw [same]
  exact hW.preimage (h j)

/-- The disjoint union of spaces, as an object, with its injections. -/
def unionTop {J : Type u} (X : J → TopCat.{u}) : TopCat.{u} :=
  @TopCat.of (Σ j, X j) (unionTopology fun j => X j)

def intoTop {J : Type u} (X : J → TopCat.{u}) (j : J) : X j ⟶ unionTop X :=
  @TopCat.ofHom _ _ _ (unionTopology fun j => X j)
    (@ContinuousMap.mk _ _ _ (unionTopology fun j => X j) (fun x => ⟨j, x⟩)
      (injectionContinuous (fun j => X j) j))

theorem setCoproduct {J : Type u} (X : J → Type u) :
    FamilyCoproduct (C := Type u) (P := Σ j, X j) (X := X) fun j => ↾(fun x => ⟨j, x⟩) := by
  intro S a
  obtain ⟨z, hz, only⟩ := setCopairing X fun j x => a j x
  refine ⟨↾z, fun j => ?_, fun z' hz' => ?_⟩
  · ext x
    exact congrFun (hz j) x
  · ext p
    exact congrFun (only (fun p => z' p) fun j => funext fun x => types_congr_hom (hz' j) x) p

theorem spaceCoproduct {J : Type u} (X : J → TopCat.{u}) : FamilyCoproduct (intoTop X) := by
  intro S a
  obtain ⟨z, hz, only⟩ := setCopairing (fun j => X j) fun j x => a j x
  have continuous : @Continuous _ _ (unionTopology fun j => X j) _ z :=
    (continuousOut (fun j => X j) z).mpr fun j => by
      rw [hz j]
      exact (a j).hom.continuous
  refine ⟨@TopCat.ofHom _ _ (unionTopology fun j => X j) _
    (@ContinuousMap.mk _ _ (unionTopology fun j => X j) _ z continuous), fun j => ?_, fun z' hz' => ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun x => congrFun (hz j) x
  · exact ConcreteCategory.hom_ext _ _ fun p => congrFun (only (fun p => z' p) fun j =>
      funext fun x => ConcreteCategory.congr_hom (hz' j) x) p

/-- cat.cocomplete.disjoint-unions.proof, clauses 1 and 2 and the remarks. -/
theorem disjointUnions :
    ((∀ {J : Type w} (X : J → Type v) {S : Type s} (a : ∀ j, X j → S),
        ∃! u : (Σ j, X j) → S, ∀ j, (fun x => u ⟨j, x⟩) = a j) ∧
      ∀ {J : Type u} (X : J → Type u),
        FamilyCoproduct (C := Type u) (P := Σ j, X j) (X := X) fun j => ↾(fun x => ⟨j, x⟩)) ∧
    ((∀ {J : Type w} (X : J → Type v) [∀ j, TopologicalSpace (X j)],
        (∀ U, IsOpen[unionTopology X] U ↔ ∀ j, IsOpen {x | (⟨j, x⟩ : Σ j, X j) ∈ U}) ∧
        (∀ j, @Continuous _ _ _ (unionTopology X) fun x => (⟨j, x⟩ : Σ j, X j)) ∧
        (∀ A : Set J, IsOpen[unionTopology X] {p : Σ j, X j | p.1 ∈ A}) ∧
        ∀ {S : Type s} [TopologicalSpace S] (u : (Σ j, X j) → S),
          @Continuous _ _ (unionTopology X) _ u ↔ ∀ j, Continuous fun x => u ⟨j, x⟩) ∧
      ∀ {J : Type u} (X : J → TopCat.{u}), FamilyCoproduct (intoTop X)) ∧
    (∀ (J : Type w) (X : Type v), ∃ e : (Σ _ : J, X) ≃ J × X, ∀ j x, e ⟨j, x⟩ = (j, x)) ∧
    ∀ {J : Type u} [IsEmpty J] (X : J → Type u), IsEmpty (Σ j, X j) ∧ Initial (Σ j, X j) := by
  refine ⟨⟨setCopairing, setCoproduct⟩, ⟨fun X _ => ⟨fun _ => Iff.rfl, injectionContinuous X, partsOpen X,
    continuousOut X⟩, spaceCoproduct⟩, fun J X => ⟨Equiv.sigmaEquivProd J X, fun _ _ => rfl⟩,
    fun X => ⟨⟨fun p => isEmptyElim p.1⟩, fun S => ?_⟩⟩
  obtain ⟨z, _, only⟩ := setCoproduct X S fun j => isEmptyElim j
  exact ⟨z, fun z' => only z' fun j => isEmptyElim j⟩

end Unions

/-! ### cat.cocomplete.abelian -/

section Abelian
open Coequalisers (N)
open EqualiserExamples (agreeGroup)

section Maps
variable {A : Type w} {B : Type u} [CommGroup A] [CommGroup B] (f g : A →* B)

/-- cat.cocomplete.abelian.proof step 1 (image). In the multiplicative notation of Lean's groups the
difference is `f a * (g a)⁻¹`. It is a homomorphism because `B` is abelian. -/
def difference : A →* B where
  toFun a := f a * (g a)⁻¹
  map_one' := by rw [map_one, map_one, inv_one, mul_one]
  map_mul' a a' := by rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]

/-- The image is the smallest normal subgroup that contains the differences. -/
theorem imageClosure : N f g = (difference f g).range := by
  -- Every subgroup of an abelian group is normal.
  have normal : (difference f g).range.Normal :=
    ⟨fun n hn b => by rwa [mul_comm b n, mul_inv_cancel_right]⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.subset_normalClosure ⟨a, rfl⟩

/-- cat.cocomplete.abelian.proof step 2 (groups). Homomorphisms into any group, abelian or not. -/
theorem differenceFactor {W : Type s} [Group W] (k : B →* W) :
    (QuotientGroup.mk' (difference f g).range).comp f = (QuotientGroup.mk' (difference f g).range).comp g ∧
    (k.comp f = k.comp g →
      ∃! u : B ⧸ (difference f g).range →* W, u.comp (QuotientGroup.mk' _) = k) := by
  have general := Coequalisers.projection f g
  have mediate := fun h => Coequalisers.factor f g k h
  -- Replace the normal closure by the image.
  have all : ∀ (M : Subgroup B) (_ : M.Normal), N f g = M →
      (QuotientGroup.mk' M).comp f = (QuotientGroup.mk' M).comp g ∧
      (k.comp f = k.comp g → ∃! u : B ⧸ M →* W, u.comp (QuotientGroup.mk' M) = k) := by
    rintro M _ rfl
    exact ⟨general, mediate⟩
  exact all _ inferInstance (imageClosure f g)

end Maps

/-- The coequaliser in the category of all groups. -/
theorem amongGroups {A B : CommGrpCat.{u}} (f g : A ⟶ B) :
    Coequaliser (C := GrpCat.{u}) (X := GrpCat.of A) (Y := GrpCat.of B)
      (Q := GrpCat.of (B ⧸ (difference f.hom g.hom).range)) (GrpCat.ofHom f.hom) (GrpCat.ofHom g.hom)
      (GrpCat.ofHom (QuotientGroup.mk' (difference f.hom g.hom).range)) := by
  refine ⟨GrpCat.hom_ext (differenceFactor f.hom g.hom (1 : B →* B)).1, fun S k hk => ?_⟩
  obtain ⟨r, hr, only⟩ :=
    (differenceFactor f.hom g.hom k.hom).2 (congrArg GrpCat.Hom.hom hk)
  exact ⟨GrpCat.ofHom r, GrpCat.hom_ext hr,
    fun s hs => GrpCat.hom_ext (only s.hom (congrArg GrpCat.Hom.hom hs))⟩

/-- cat.cocomplete.abelian.proof step 3 (abelian). -/
theorem abCoequaliser {A B : CommGrpCat.{u}} (f g : A ⟶ B) :
    Coequaliser (Q := CommGrpCat.of (B ⧸ (difference f.hom g.hom).range)) f g
      (CommGrpCat.ofHom (QuotientGroup.mk' (difference f.hom g.hom).range)) := by
  refine ⟨CommGrpCat.hom_ext (differenceFactor f.hom g.hom (1 : B →* B)).1, fun S k hk => ?_⟩
  obtain ⟨r, hr, only⟩ :=
    (differenceFactor f.hom g.hom k.hom).2 (congrArg CommGrpCat.Hom.hom hk)
  exact ⟨CommGrpCat.ofHom r, CommGrpCat.hom_ext hr,
    fun s hs => CommGrpCat.hom_ext (only s.hom (congrArg CommGrpCat.Hom.hom hs))⟩

/-- Multiplication by `m` on the integers. -/
def times (m : ℤ) : Multiplicative ℤ →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft m)

/-- cat.cocomplete.abelian, the example. The image consists of the multiples of 3, and the quotient has
three elements. -/
theorem threeClasses :
    (∀ n : ℤ, (times 2 (.ofAdd n)).toAdd = 2 * n ∧ (times 5 (.ofAdd n)).toAdd = 5 * n ∧
      (difference (times 2) (times 5) (.ofAdd n)).toAdd = -3 * n) ∧
    (∀ m : ℤ, Multiplicative.ofAdd m ∈ (difference (times 2) (times 5)).range ↔ 3 ∣ m) ∧
    Nonempty (Multiplicative ℤ ⧸ (difference (times 2) (times 5)).range ≃* Multiplicative (ZMod 3)) ∧
    Nat.card (Multiplicative ℤ ⧸ (difference (times 2) (times 5)).range) = 3 := by
  have value (n : ℤ) : (difference (times 2) (times 5) (.ofAdd n)).toAdd = -3 * n := by
    change 2 * n + -(5 * n) = -3 * n
    ring
  have image (m : ℤ) : Multiplicative.ofAdd m ∈ (difference (times 2) (times 5)).range ↔ 3 ∣ m := by
    constructor
    · rintro ⟨n, hn⟩
      have : -3 * n.toAdd = m := (value n.toAdd).symm.trans (congrArg Multiplicative.toAdd hn)
      exact ⟨-n.toAdd, by omega⟩
    · rintro ⟨n, rfl⟩
      refine ⟨.ofAdd (-n), Multiplicative.toAdd.injective ((value (-n)).trans ?_)⟩
      change -3 * -n = 3 * n
      ring
  let r : Multiplicative ℤ →* Multiplicative (ZMod 3) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 3))
  have kernel : r.ker = (difference (times 2) (times 5)).range := by
    ext m
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m.toAdd 3).trans (image m.toAdd).symm
  have onto : Function.Surjective r := ZMod.intCast_surjective
  have e : Multiplicative ℤ ⧸ (difference (times 2) (times 5)).range ≃* Multiplicative (ZMod 3) :=
    (QuotientGroup.quotientMulEquivOfEq kernel.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective r onto)
  refine ⟨fun n => ⟨rfl, rfl, value n⟩, image, ⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  exact Nat.card_zmod 3

/-- cat.cocomplete.abelian, the remark on groups in general. For the 3-cycle `c` in `S₃`, the identity and
the conjugation with `c`, the values `f a * (g a)⁻¹` are `1` and `c`. They are not a subgroup. -/
theorem valuesInS3 :
    let c : Equiv.Perm (Fin 3) := finRotate 3
    let f : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) := MonoidHom.id _
    let g : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) := (MulAut.conj c).toMonoidHom
    c.IsThreeCycle ∧ (∀ a, g a = c * a * c⁻¹) ∧ Set.range (fun a => f a * (g a)⁻¹) = {1, c} ∧
      ¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set _) = Set.range fun a => f a * (g a)⁻¹ := by
  intro c f g
  have values : Set.range (fun a => f a * (g a)⁻¹) = {1, c} := by
    ext x
    have table : ∀ x : Equiv.Perm (Fin 3), (∃ a, a * (finRotate 3 * a * (finRotate 3)⁻¹)⁻¹ = x) ↔
        x = 1 ∨ x = finRotate 3 := by decide
    exact table x
  refine ⟨card_support_eq_three_iff.mp (by decide), fun _ => rfl, values, ?_⟩
  rintro ⟨H, hH⟩
  rw [values] at hH
  have hc : c ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact .inr rfl
  have square : c * c ∈ (H : Set (Equiv.Perm (Fin 3))) := H.mul_mem hc hc
  rw [hH] at square
  have missing : ¬ (finRotate 3 * finRotate 3 = 1 ∨ finRotate 3 * finRotate 3 = finRotate 3) := by decide
  exact missing square

/-- cat.cocomplete.abelian.proof, all steps, and the example. -/
theorem abelian :
    (∀ {A : Type w} {B : Type u} [CommGroup A] [CommGroup B] (f g : A →* B),
      (∀ a, difference f g a = f a * (g a)⁻¹) ∧ N f g = (difference f g).range ∧
      ∀ {W : Type s} [Group W] (k : B →* W),
        (QuotientGroup.mk' (difference f g).range).comp f =
          (QuotientGroup.mk' (difference f g).range).comp g ∧
        (k.comp f = k.comp g →
          ∃! u : B ⧸ (difference f g).range →* W, u.comp (QuotientGroup.mk' _) = k)) ∧
    (∀ {A B : CommGrpCat.{u}} (f g : A ⟶ B),
      Coequaliser (Q := CommGrpCat.of (B ⧸ (difference f.hom g.hom).range)) f g
        (CommGrpCat.ofHom (QuotientGroup.mk' (difference f.hom g.hom).range)) ∧
      Coequaliser (C := GrpCat.{u}) (X := GrpCat.of A) (Y := GrpCat.of B)
        (Q := GrpCat.of (B ⧸ (difference f.hom g.hom).range)) (GrpCat.ofHom f.hom)
        (GrpCat.ofHom g.hom) (GrpCat.ofHom (QuotientGroup.mk' (difference f.hom g.hom).range))) ∧
    ((∀ n : ℤ, (times 2 (.ofAdd n)).toAdd = 2 * n ∧ (times 5 (.ofAdd n)).toAdd = 5 * n ∧
        (difference (times 2) (times 5) (.ofAdd n)).toAdd = -3 * n) ∧
      (∀ m : ℤ, Multiplicative.ofAdd m ∈ (difference (times 2) (times 5)).range ↔ 3 ∣ m) ∧
      Nonempty (Multiplicative ℤ ⧸ (difference (times 2) (times 5)).range ≃*
        Multiplicative (ZMod 3)) ∧
      Nat.card (Multiplicative ℤ ⧸ (difference (times 2) (times 5)).range) = 3) :=
  ⟨fun f g => ⟨fun _ => rfl, imageClosure f g, differenceFactor f g⟩,
    fun f g => ⟨abCoequaliser f g, amongGroups f g⟩, threeClasses⟩

end Abelian

end Arche.Lessons.Category.Cocomplete
