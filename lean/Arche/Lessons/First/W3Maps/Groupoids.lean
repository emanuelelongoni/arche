import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Certificates for `cat.maps`: isomorphisms as a torsor, the action groupoid, and three applications.
In Lean `f ≫ g` is the prose `g ∘ f`, first `f` and then `g`. The multiplication of `Aut A` in
Mathlib is `(a * b) = b ≫ a`, so `a * b` is the prose `ab = a ∘ b`, first `b` and then `a`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Maps.Groupoids

open CategoryTheory

universe u v w

/-! ### Isomorphisms between two objects -/

section Torsor
variable {C : Type u} [Category.{v} C] {A B : C}

/-- Step 1: `b · j = b ∘ j` is an action of `Aut B` on `Iso(A, B)`. -/
instance leftAction : MulAction (Aut B) (A ≅ B) where
  smul b j := j ≪≫ b.asIso
  one_smul j := Iso.ext (Category.comp_id j.hom)
  mul_smul b b' j := Iso.ext (Category.assoc j.hom b'.asIso.hom b.asIso.hom).symm

/-- Step 3: `j · a = j ∘ a` is a right action of `Aut A`, that is, an action of the opposite
group. -/
instance rightAction : MulAction (Aut A)ᵐᵒᵖ (A ≅ B) where
  smul a j := a.unop.asIso ≪≫ j
  one_smul j := Iso.ext (Category.id_comp j.hom)
  mul_smul a' a j := Iso.ext (Category.assoc a'.unop.asIso.hom a.unop.asIso.hom j.hom)

/-- Step 1: the left action is free. Compose with `j⁻¹` on the right. -/
theorem left_free {b : Aut B} {j : A ≅ B} (h : b • j = j) : b = 1 := by
  have e : j ≪≫ b.asIso = j := h
  exact Aut.ext <| calc
    b.asIso = j.symm ≪≫ (j ≪≫ b.asIso) := by simp
    _ = j.symm ≪≫ j := by rw [e]
    _ = Iso.refl B := by simp

/-- Step 2: `b = k ∘ j⁻¹` carries `j` to `k`. -/
theorem left_transitive (j k : A ≅ B) : ∃ b : Aut B, b • j = k :=
  ⟨.of (j.symm ≪≫ k), by change j ≪≫ (j.symm ≪≫ k) = k; simp⟩

/-- Step 3: the right action is free. Compose with `j⁻¹` on the left. -/
theorem right_free {a : Aut A} {j : A ≅ B} (h : MulOpposite.op a • j = j) : a = 1 := by
  have e : a.asIso ≪≫ j = j := h
  exact Aut.ext <| calc
    a.asIso = (a.asIso ≪≫ j) ≪≫ j.symm := by simp
    _ = j ≪≫ j.symm := by rw [e]
    _ = Iso.refl A := by simp

/-- Step 3: `a = j⁻¹ ∘ k` carries `j` to `k`. -/
theorem right_transitive (j k : A ≅ B) : ∃ a : Aut A, MulOpposite.op a • j = k :=
  ⟨.of (k ≪≫ j.symm), by change (k ≪≫ j.symm) ≪≫ j = k; simp⟩

/-- Step 4: `c_j(a) = j ∘ a ∘ j⁻¹`, with the inverse map `b ↦ j⁻¹ ∘ b ∘ j`. -/
def conj (j : A ≅ B) : Aut A ≃* Aut B where
  toFun a := .of (j.symm ≪≫ a.asIso ≪≫ j)
  invFun b := .of (j ≪≫ b.asIso ≪≫ j.symm)
  left_inv a := by ext; simp
  right_inv b := by ext; simp
  map_mul' a a' := by
    -- the middle `j⁻¹ ∘ j` cancels
    ext
    simp

/-- Step 4: the effect of another choice of `j`. -/
theorem conj_smul (b : Aut B) (j : A ≅ B) (a : Aut A) : conj (b • j) a = b * conj j a * b⁻¹ := by
  have inverse : (j ≪≫ b.asIso).symm = b.asIso.symm ≪≫ j.symm := rfl
  apply Aut.ext
  change (j ≪≫ b.asIso).symm ≪≫ a.asIso ≪≫ (j ≪≫ b.asIso) =
    b.asIso.symm ≪≫ (j.symm ≪≫ a.asIso ≪≫ j) ≪≫ b.asIso
  rw [inverse]
  simp only [Iso.trans_assoc]

/-- Step 5: `a ↦ j ∘ a` is a bijection. -/
theorem right_bijective (j : A ≅ B) :
    Function.Bijective (fun a : Aut A => MulOpposite.op a • j) := by
  refine ⟨fun a a' h => ?_, right_transitive j⟩
  have h' : MulOpposite.op a • j = MulOpposite.op a' • j := h
  have fixed : MulOpposite.op (a * a'⁻¹) • j = j := by
    rw [MulOpposite.op_mul, mul_smul, h', ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel]
    exact one_smul _ j
  exact mul_inv_eq_one.mp (right_free fixed)

/-- Step 5: `b ↦ b ∘ j` is a bijection. -/
theorem left_bijective (j : A ≅ B) : Function.Bijective (fun b : Aut B => b • j) := by
  refine ⟨fun b b' h => ?_, left_transitive j⟩
  have h' : b • j = b' • j := h
  have fixed : (b'⁻¹ * b) • j = j := by rw [mul_smul, h', ← mul_smul, inv_mul_cancel, one_smul]
  exact (inv_mul_eq_one.mp (left_free fixed)).symm

/-- cat.maps.isomorphisms-torsor.proof: parts (a), (b) and (c). -/
theorem isomorphisms_torsor (A B : C) :
    -- (a) the two rules, which are actions by the instances above, are free
    ((∀ (b : Aut B) (j : A ≅ B), (b • j).hom = j.hom ≫ b.asIso.hom) ∧
      (∀ (b : Aut B) (j : A ≅ B), b • j = j → b = 1) ∧
      (∀ (a : Aut A) (j : A ≅ B), (MulOpposite.op a • j).hom = a.asIso.hom ≫ j.hom) ∧
      (∀ (a : Aut A) (j : A ≅ B), MulOpposite.op a • j = j → a = 1) ∧
      (Nonempty (A ≅ B) → MulAction.IsPretransitive (Aut B) (A ≅ B) ∧
        MulAction.IsPretransitive (Aut A)ᵐᵒᵖ (A ≅ B))) ∧
    -- (b)
    (∃ c : (A ≅ B) → (Aut A ≃* Aut B),
      (∀ j a, (c j a).asIso.hom = j.inv ≫ a.asIso.hom ≫ j.hom) ∧
      ∀ (b : Aut B) (j : A ≅ B) (a : Aut A), c (b • j) a = b * c j a * b⁻¹) ∧
    -- (c)
    (Nonempty (A ≅ B) → Finite (Aut A) → Finite (Aut B) ∧ Finite (A ≅ B) ∧
      Nat.card (Aut A) = Nat.card (A ≅ B) ∧ Nat.card (Aut B) = Nat.card (A ≅ B)) := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ => left_free, fun _ _ => rfl, fun _ _ => right_free,
    fun _ => ⟨⟨left_transitive⟩, ⟨fun j k => ?_⟩⟩⟩, ⟨conj, fun _ _ => rfl, conj_smul⟩, ?_⟩
  · obtain ⟨a, ha⟩ := right_transitive j k
    exact ⟨_, ha⟩
  · rintro ⟨j⟩ _
    let r := Equiv.ofBijective _ (right_bijective j)
    let l := Equiv.ofBijective _ (left_bijective j)
    have : Finite (A ≅ B) := .of_equiv _ r
    exact ⟨.of_equiv _ l.symm, this, Nat.card_congr r, Nat.card_congr l⟩

/-- cat.maps.isomorphisms-torsor.proof, the closing remark: if `A ≅ B`, the isomorphism `c_j` does
not depend on `j` exactly if `Aut B` is commutative. -/
theorem conj_independent_iff (h : Nonempty (A ≅ B)) :
    (∀ j k : A ≅ B, conj j = conj k) ↔ ∀ b b' : Aut B, b * b' = b' * b := by
  obtain ⟨j⟩ := h
  constructor
  · intro same b b'
    obtain ⟨a, rfl⟩ := (conj j).surjective b'
    have := conj_smul b j a
    rw [same (b • j) j] at this
    exact (eq_mul_inv_iff_mul_eq.mp this).symm
  · intro comm j k
    obtain ⟨b, rfl⟩ := left_transitive j k
    ext1 a
    rw [conj_smul, comm b, mul_inv_cancel_right]

end Torsor

/-! ### The action groupoid -/

section ActionGroupoid

/-- The objects: the elements of `X`. The group is named only to tell the actions apart. -/
@[ext] structure Point (G : Type u) (X : Type v) where
  pt : X

variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

/-- The arrows `x → y`: the triples `(y, g, x)` with `g · x = y`. -/
@[ext] structure Triple (x y : Point G X) where
  triple : X × G × X
  target : triple.1 = y.pt
  source : triple.2.2 = x.pt
  carries : triple.2.1 • x.pt = y.pt

/-- The arrow `(y, g, x)`. -/
def Triple.mk' {x y : Point G X} (g : G) (h : g • x.pt = y.pt) : Triple x y :=
  ⟨(y.pt, g, x.pt), rfl, rfl, h⟩

/-- The group element in the middle of a triple. -/
def Triple.el {x y : Point G X} (f : Triple x y) : G := f.triple.2.1

theorem Triple.triple_eq {x y : Point G X} (f : Triple x y) : f.triple = (y.pt, f.el, x.pt) :=
  Prod.ext f.target (Prod.ext rfl f.source)

theorem Triple.ext_el {x y : Point G X} {f f' : Triple x y} (h : f.el = f'.el) : f = f' :=
  Triple.ext (by rw [f.triple_eq, f'.triple_eq, h])

/-- Step 1: the triples form a groupoid. -/
instance actionGroupoid : Groupoid (Point G X) where
  Hom := Triple
  id x := .mk' 1 (one_smul G x.pt)
  comp {x y z} f g := .mk' (g.el * f.el) (by
    calc (g.el * f.el) • x.pt = g.el • (f.el • x.pt) := mul_smul _ _ _
      _ = g.el • y.pt := congrArg _ f.carries
      _ = z.pt := g.carries)
  id_comp f := Triple.ext_el (mul_one f.el)
  comp_id f := Triple.ext_el (one_mul f.el)
  assoc f g h := Triple.ext_el (mul_assoc h.el g.el f.el).symm
  inv {x y} f := .mk' f.el⁻¹ (inv_smul_eq_iff.mpr f.carries.symm)
  inv_comp f := Triple.ext_el (mul_inv_cancel f.el)
  comp_inv f := Triple.ext_el (inv_mul_cancel f.el)

/-- Step 2: isomorphic points. -/
theorem isomorphic_iff (x y : Point G X) :
    Nonempty (x ≅ y) ↔ y.pt ∈ MulAction.orbit G x.pt := by
  have arrows : Nonempty (x ≅ y) ↔ Nonempty (x ⟶ y) :=
    ⟨fun ⟨i⟩ => ⟨i.hom⟩, fun ⟨f⟩ => ⟨asIso f⟩⟩
  rw [arrows]
  exact ⟨fun ⟨f⟩ => ⟨Triple.el f, Triple.carries f⟩, fun ⟨g, h⟩ => ⟨Triple.mk' g h⟩⟩

/-- Step 3: `(x, g, x) ↦ g` is an isomorphism from `Aut x` to the stabiliser. -/
noncomputable def autEquiv (x : Point G X) : Aut x ≃* MulAction.stabilizer G x.pt where
  toFun a := ⟨Triple.el a.asIso.hom, Triple.carries a.asIso.hom⟩
  invFun s := .of (asIso (Triple.mk' s.1 s.2 : x ⟶ x))
  left_inv _ := Aut.ext (Iso.ext (Triple.ext_el rfl))
  right_inv _ := rfl
  map_mul' _ _ := rfl

open Pointwise in
/-- Step 4: the arrows from `x` to `y = k · x` have their group elements in `k G_x`. -/
theorem arrow_iff {x y : Point G X} {k : G} (hk : y.pt = k • x.pt) (g : G) :
    (∃ f : x ⟶ y, Triple.triple f = (y.pt, g, x.pt)) ↔
      g ∈ k • (MulAction.stabilizer G x.pt : Set G) := by
  let j : x ≅ y := asIso (Triple.mk' k hk.symm : x ⟶ y)
  constructor
  · rintro ⟨f, hf⟩
    -- the arrow is `j ∘ a` for an automorphism `a` of `x`
    obtain ⟨a, ha⟩ := right_transitive j (asIso f)
    have mid : k * Triple.el a.asIso.hom = Triple.el f :=
      congrArg (fun i : x ≅ y => Triple.el i.hom) ha
    have hg : Triple.el f = g := congrArg (fun t => t.2.1) hf
    exact ⟨_, (autEquiv x a).2, mid.trans hg⟩
  · rintro ⟨s, hs, rfl⟩
    let a : Aut x := (autEquiv x).symm ⟨s, hs⟩
    exact ⟨(MulOpposite.op a • j).hom, rfl⟩

open Pointwise in
/-- cat.maps.action-groupoid.proof: parts (a) to (d). -/
theorem action_groupoid :
    -- (a) the arrows, identities and composites are those of the prose, and arrows are invertible
    ((∀ (x y : Point G X) (t : X × G × X), (∃ f : x ⟶ y, Triple.triple f = t) ↔
        ∃ g : G, g • x.pt = y.pt ∧ t = (y.pt, g, x.pt)) ∧
      (∀ (x y : Point G X) (f f' : x ⟶ y), Triple.triple f = Triple.triple f' → f = f') ∧
      (∀ x : Point G X, Triple.triple (𝟙 x) = (x.pt, 1, x.pt)) ∧
      (∀ (x y z : Point G X) (f : x ⟶ y) (f' : y ⟶ z) (g h : G),
        Triple.triple f = (y.pt, g, x.pt) → Triple.triple f' = (z.pt, h, y.pt) →
        Triple.triple (f ≫ f') = (z.pt, h * g, x.pt)) ∧
      (∀ (x y : Point G X) (f : x ⟶ y), IsIso f)) ∧
    -- (b)
    (∀ x y : Point G X, Nonempty (x ≅ y) ↔ y.pt ∈ MulAction.orbit G x.pt) ∧
    -- (c)
    (∀ x : Point G X, ∃ φ : Aut x ≃* MulAction.stabilizer G x.pt,
      ∀ a, Triple.triple a.asIso.hom = (x.pt, (φ a : G), x.pt)) ∧
    -- (d)
    (∀ (x y : Point G X) (k : G), y.pt = k • x.pt → ∀ g : G,
      (∃ f : x ⟶ y, Triple.triple f = (y.pt, g, x.pt)) ↔
        g ∈ k • (MulAction.stabilizer G x.pt : Set G)) := by
  refine ⟨⟨fun x y t => ⟨?_, ?_⟩, fun _ _ _ _ h => Triple.ext h, fun _ => rfl, ?_,
    fun _ _ f => inferInstance⟩, isomorphic_iff,
    fun x => ⟨autEquiv x, fun a => Triple.triple_eq a.asIso.hom⟩, fun _ _ _ => arrow_iff⟩
  · rintro ⟨f, rfl⟩
    exact ⟨Triple.el f, Triple.carries f, Triple.triple_eq f⟩
  · rintro ⟨g, h, rfl⟩
    exact ⟨Triple.mk' g h, rfl⟩
  · intro x y z f f' g h hf hf'
    obtain rfl : Triple.el f = g := congrArg (fun t => t.2.1) hf
    obtain rfl : Triple.el f' = h := congrArg (fun t => t.2.1) hf'
    rfl

/-- cat.maps.action-groupoid.proof, the remark: conjugation by the arrow `(y, k, x)` is conjugation
by `k`, and `G_{k · x} = k G_x k⁻¹`. -/
theorem conj_by_arrow (x : X) (k : G) :
    (∀ a : Aut (⟨x⟩ : Point G X), Triple.el (conj (B := (⟨k • x⟩ : Point G X))
      (asIso (Triple.mk' k rfl : (⟨x⟩ : Point G X) ⟶ ⟨k • x⟩)) a).asIso.hom =
        k * Triple.el a.asIso.hom * k⁻¹) ∧
    ∀ g : G, g ∈ MulAction.stabilizer G (k • x) ↔ ∃ s ∈ MulAction.stabilizer G x, g = k * s * k⁻¹ := by
  let j : (⟨x⟩ : Point G X) ≅ ⟨k • x⟩ := asIso (Triple.mk' k rfl : (⟨x⟩ : Point G X) ⟶ ⟨k • x⟩)
  have inverse : Triple.el j.inv = k⁻¹ :=
    eq_inv_of_mul_eq_one_left (congrArg Triple.el j.hom_inv_id)
  have formula (a : Aut (⟨x⟩ : Point G X)) :
      Triple.el (conj j a).asIso.hom = k * Triple.el a.asIso.hom * k⁻¹ := by
    rw [← inverse]; rfl
  refine ⟨formula, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := (conj j).surjective ((autEquiv ⟨k • x⟩).symm ⟨g, hg⟩)
    refine ⟨Triple.el a.asIso.hom, (autEquiv _ a).2, ?_⟩
    rw [← formula, ha]; rfl
  · rintro ⟨s, hs, rfl⟩
    have := (autEquiv _ (conj j ((autEquiv ⟨x⟩).symm ⟨s, hs⟩))).2
    have e := formula ((autEquiv ⟨x⟩).symm ⟨s, hs⟩)
    change Triple.el _ • (k • x) = k • x at this
    rw [e] at this
    exact this

end ActionGroupoid

/-! ### Cups and saucers -/

section Cups

theorem card_perm {A : Type u} (h : Nat.card A = 3) : Nat.card (Aut A) = 6 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  rw [Nat.card_congr (Aut.isoEquiv.trans equivEquivIso.symm), Nat.card_perm, h]
  rfl

/-- A third cup. -/
theorem third {A : Type u} (h : Nat.card A = 3) (p q : A) : ∃ r, r ≠ p ∧ r ≠ q := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite A
  by_contra none
  have all : (Finset.univ : Finset A) ⊆ {p, q} := fun r _ => by
    by_contra out
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
    exact none ⟨r, out⟩
  have := (Finset.card_le_card all).trans Finset.card_le_two
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

theorem nontrivial_of_card {G : Type u} [Group G] (h : 1 < Nat.card G) : ∃ g : G, g ≠ 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Finite.one_lt_card_iff_nontrivial.mp h
  exact exists_ne 1

/-- What `cat.maps.eg-cups` says of three cups `A` and three saucers `B`. -/
def ThreeCups (A B : Type u) : Prop :=
    -- the isomorphisms are the ways to put one cup on each saucer; the three counts
    (∀ f : A ⟶ B, IsIso f ↔ ∀ s : B, ∃! c : A, f c = s) ∧
    Nat.card (A ≅ B) = 6 ∧ Nat.card (Aut A) = 6 ∧ Nat.card (Aut B) = 6 ∧
    -- one permutation does nothing; no matching is left alone by all permutations of either side
    (∃! a : Aut A, ∀ c : A, a.asIso.hom c = c) ∧
    (¬ ∃ j : A ≅ B, ∀ a : Aut A, MulOpposite.op a • j = j) ∧
    (¬ ∃ j : A ≅ B, ∀ b : Aut B, b • j = j) ∧
    -- every other way is reached from `j`, on either side
    (∀ j k : A ≅ B, (∃! a : Aut A, MulOpposite.op a • j = k) ∧ ∃! b : Aut B, b • j = k) ∧
    -- the exchange `a` of two cups, and the exchange `b` of the saucers that carry them
    (∀ p q : A, p ≠ q → ∃ a : Aut A, a.asIso.hom p = q ∧ a.asIso.hom q = p ∧
      (∀ c, c ≠ p → c ≠ q → a.asIso.hom c = c) ∧
      ∀ j : A ≅ B, ∃ b : Aut B, b.asIso.hom = j.inv ≫ a.asIso.hom ≫ j.hom ∧
        MulOpposite.op a • j = b • j ∧
        b.asIso.hom (j.hom p) = j.hom q ∧ b.asIso.hom (j.hom q) = j.hom p ∧
        (∀ s, s ≠ j.hom p → s ≠ j.hom q → b.asIso.hom s = s) ∧
        -- some `k` gives another exchange of saucers; some `k ≠ j` gives the same one
        (∃ k : A ≅ B, conj k a ≠ conj j a) ∧ ∃ k : A ≅ B, k ≠ j ∧ conj k a = conj j a)

/-- cat.maps.eg-cups, the first part. -/
theorem cups (A B : Type u) (hA : Nat.card A = 3) (hB : Nat.card B = 3) : ThreeCups A B := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have cA := card_perm hA
  have cB := card_perm hB
  have finA : Finite (Aut A) := Nat.finite_of_card_ne_zero (by omega)
  have some : Nonempty (A ≅ B) :=
    (Finite.card_eq.mp (hA.trans hB.symm)).map Equiv.toIso
  refine ⟨fun f => ?_, ?_, cA, cB, ⟨1, fun _ => rfl, fun a ha => ?_⟩, ?_, ?_, fun j k => ⟨?_, ?_⟩,
    fun p q hpq => ?_⟩
  · rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
  · rw [← ((isomorphisms_torsor A B).2.2 some finA).2.2.1, cA]
  · exact Aut.ext (Iso.ext (ConcreteCategory.hom_ext _ _ ha))
  · rintro ⟨j, hj⟩
    obtain ⟨a, ha⟩ := nontrivial_of_card (G := Aut A) (by omega)
    exact ha (right_free (hj a))
  · rintro ⟨j, hj⟩
    obtain ⟨b, hb⟩ := nontrivial_of_card (G := Aut B) (by omega)
    exact hb (left_free (hj b))
  · exact (right_bijective j).existsUnique k
  · exact (left_bijective j).existsUnique k
  · let sw (x y : A) : Aut A := .of (Equiv.swap x y).toIso
    have sw_apply (x y c : A) : (sw x y).asIso.hom c = Equiv.swap x y c := rfl
    have conj_apply (j : A ≅ B) (a : Aut A) (c : A) :
        (conj j a).asIso.hom (j.hom c) = j.hom (a.asIso.hom c) := by
      change j.hom (a.asIso.hom (j.inv (j.hom c))) = _
      rw [Iso.hom_inv_id_apply]
    refine ⟨sw p q, Equiv.swap_apply_left p q, Equiv.swap_apply_right p q,
      fun c => Equiv.swap_apply_of_ne_of_ne, fun j => ⟨conj j (sw p q), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change (sw p q).asIso ≪≫ j = j ≪≫ (j.symm ≪≫ (sw p q).asIso ≪≫ j)
      simp
    · rw [conj_apply, sw_apply, Equiv.swap_apply_left]
    · rw [conj_apply, sw_apply, Equiv.swap_apply_right]
    · intro s hp hq
      obtain ⟨c, rfl⟩ := j.toEquiv.surjective s
      change (conj j (sw p q)).asIso.hom (j.hom c) = j.hom c
      rw [conj_apply, sw_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h => hp (congrArg j.hom h)) (fun h => hq (congrArg j.hom h))]
    · -- let `k` put the cup `p` where `j` puts a third cup `r`
      obtain ⟨r, hrp, hrq⟩ := third hA p q
      refine ⟨MulOpposite.op (sw p r) • j, fun same => ?_⟩
      have kp : (MulOpposite.op (sw p r) • j).hom p = j.hom r :=
        congrArg j.hom (Equiv.swap_apply_left p r)
      have kq : (MulOpposite.op (sw p r) • j).hom q = j.hom q :=
        congrArg j.hom (Equiv.swap_apply_of_ne_of_ne hpq.symm hrq.symm)
      have left := conj_apply (MulOpposite.op (sw p r) • j) (sw p q) p
      rw [sw_apply, Equiv.swap_apply_left, kp, kq, same, conj_apply, sw_apply,
        Equiv.swap_apply_of_ne_of_ne hrp hrq] at left
      exact hrq (j.toEquiv.injective left)
    · -- let `k` be `b ∘ j` with the exchange `b` itself
      refine ⟨conj j (sw p q) • j, fun same => ?_, by rw [conj_smul, mul_inv_cancel_right]⟩
      have move := conj_apply j (sw p q) p
      rw [left_free same, sw_apply, Equiv.swap_apply_left] at move
      exact hpq (j.toEquiv.injective move)

/-- `x` generates the group. -/
abbrev Generates {G : Type u} [Group G] (x : G) : Prop := ∀ z, z ∈ Subgroup.zpowers x

/-- The generators of a group of order five with a generator `y`. -/
theorem generates_iff {B : Type u} [Group B] (hB : Nat.card B = 5) {y : B} (hy : Generates y)
    (b : B) : Generates b ↔ ∃! k : Fin 4, b = y ^ (k.val + 1) := by
  classical
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have order : orderOf y = 5 := (orderOf_eq_card_of_forall_mem_zpowers hy).trans hB
  constructor
  · intro hb
    have ne : b ≠ 1 := by
      rintro rfl
      have := hb y
      rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
      rw [this, orderOf_one] at order
      omega
    obtain ⟨n, hn, hpow⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hy b))
    rw [Finset.mem_range, order] at hn
    have : n ≠ 0 := by
      rintro rfl
      exact ne (hpow.symm.trans (pow_zero y))
    refine ⟨⟨n - 1, by omega⟩, ?_, fun k hk => ?_⟩
    · change b = y ^ (n - 1 + 1)
      rw [Nat.sub_add_cancel (by omega)]
      exact hpow.symm
    · have := pow_injOn_Iio_orderOf (x := y) (Set.mem_Iio.mpr (by omega : n < orderOf y))
        (Set.mem_Iio.mpr (by omega : k.val + 1 < orderOf y)) (hpow.trans hk)
      ext
      change k.val = n - 1
      omega
  · rintro ⟨k, rfl, -⟩ z
    refine mem_zpowers_of_prime_card hB fun h => ?_
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
    omega

/-- An isomorphism of cyclic groups of order five is given by the image of the generator. -/
theorem existsUnique_iso {A B : Type u} [Group A] [Group B] (hA : Nat.card A = 5)
    (hB : Nat.card B = 5) {x : A} (hx : Generates x) {b : B} (hb : Generates b) :
    ∃! j : GrpCat.of A ≅ GrpCat.of B, j.hom x = b := by
  have order : orderOf x = orderOf b := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, orderOf_eq_card_of_forall_mem_zpowers hb, hA, hB]
  let i : GrpCat.of A ≅ GrpCat.of B := (mulEquivOfOrderOfEq hx hb order).toGrpIso
  have hi : i.hom x = b := mulEquivOfOrderOfEq_apply_gen hx hb order
  refine ⟨i, hi, fun j hj => ?_⟩
  ext z
  obtain ⟨n, rfl⟩ := hx z
  change j.hom.hom (x ^ n) = i.hom.hom (x ^ n)
  rw [map_zpow, map_zpow]
  exact congrArg (· ^ n) (hj.trans hi.symm)

/-- An isomorphism sends generators to generators. -/
theorem generates_image {A B : Type u} [Group A] [Group B] {x : A} (hx : Generates x)
    (j : GrpCat.of A ≅ GrpCat.of B) : Generates (j.hom x : B) := by
  intro z
  obtain ⟨w, rfl⟩ := j.groupIsoToMulEquiv.surjective z
  obtain ⟨n, rfl⟩ := hx w
  exact ⟨n, (map_zpow j.hom.hom x n).symm⟩

/-- The isomorphisms `A → B` are listed by the four images `y, y², y³, y⁴` of `x`. -/
theorem list_isos {A B : Type u} [Group A] [Group B] (hA : Nat.card A = 5) (hB : Nat.card B = 5)
    {x : A} (hx : Generates x) {y : B} (hy : Generates y) :
    ∃ e : Fin 4 ≃ (GrpCat.of A ≅ GrpCat.of B), ∀ k, (e k).hom x = y ^ (k.val + 1) := by
  have gen (k : Fin 4) : Generates (y ^ (k.val + 1)) := by
    refine (generates_iff hB hy _).mpr ⟨k, rfl, fun l hl => ?_⟩
    have order : orderOf y = 5 := (orderOf_eq_card_of_forall_mem_zpowers hy).trans hB
    have := pow_injOn_Iio_orderOf (x := y) (Set.mem_Iio.mpr (by omega : k.val + 1 < orderOf y))
      (Set.mem_Iio.mpr (by omega : l.val + 1 < orderOf y)) hl
    omega
  choose e he _ using fun k => existsUnique_iso hA hB hx (gen k)
  have he' (k : Fin 4) : (e k).hom x = y ^ (k.val + 1) := he k
  refine ⟨Equiv.ofBijective e ⟨fun k l h => ?_, fun j => ?_⟩, he'⟩
  · exact ((generates_iff hB hy _).mp (gen k)).unique rfl ((he' k).symm.trans (h ▸ he' l))
  · obtain ⟨k, hk, -⟩ := (generates_iff hB hy _).mp (generates_image hx j)
    exact ⟨k, (existsUnique_iso hA hB hx (gen k)).unique (he' k) hk⟩

/-- What `cat.maps.eg-cups` says of two groups of order five with generators `x` and `y`. -/
def OrderFive (A B : Type u) [Group A] [Group B] (x : A) (y : B) : Prop :=
    -- the generators of `B` are the four different elements `y, y², y³, y⁴`
    (∀ b : B, Generates b ↔ ∃! k : Fin 4, b = y ^ (k.val + 1)) ∧
    -- an isomorphism sends `x` to a generator, and each choice gives one
    (∀ j : GrpCat.of A ≅ GrpCat.of B, Generates (j.hom x : B)) ∧
    (∀ b : B, Generates b → ∃! j : GrpCat.of A ≅ GrpCat.of B, j.hom x = b) ∧
    Nat.card (GrpCat.of A ≅ GrpCat.of B) = 4 ∧
    -- the automorphisms `z ↦ z ^ k` of `A`, for `k = 1, 2, 3, 4`
    Nat.card (Aut (GrpCat.of A)) = 4 ∧
    (∃ e : Fin 4 ≃ Aut (GrpCat.of A), ∀ (k : Fin 4) (z : A),
      (e k).asIso.hom z = z ^ (k.val + 1)) ∧
    -- `y²` is a generator too, and `x ↦ y²` is another isomorphism than `x ↦ y`
    Generates (y ^ 2) ∧ ∃ j j' : GrpCat.of A ≅ GrpCat.of B,
      j.hom x = y ∧ j'.hom x = y ^ 2 ∧ j ≠ j'

/-- cat.maps.eg-cups, the second part. -/
theorem order_five (A B : Type u) [Group A] [Group B] (hA : Nat.card A = 5) (hB : Nat.card B = 5)
    (x : A) (y : B) (hx : Generates x) (hy : Generates y) : OrderFive A B x y := by
  obtain ⟨e, he⟩ := list_isos hA hB hx hy
  obtain ⟨a, ha⟩ := list_isos hA hA hx hx
  refine ⟨generates_iff hB hy, generates_image hx, fun b hb => existsUnique_iso hA hB hx hb,
    by rw [← Nat.card_congr e, Nat.card_fin],
    by rw [← Nat.card_congr (a.trans Aut.isoEquiv.symm), Nat.card_fin],
    ⟨a.trans Aut.isoEquiv.symm, fun k z => ?_⟩, ?_, e 0, e 1, ?_, he 1, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := hx z
    change (a k).hom.hom (x ^ n) = (x ^ n) ^ (k.val + 1)
    rw [map_zpow, ← zpow_natCast, zpow_comm, zpow_natCast]
    exact congrArg (· ^ n) (ha k)
  · have := generates_image hx (e 1)
    rwa [he 1] at this
  · exact (he 0).trans (pow_one y)
  · exact absurd (e.injective h) (by decide)

/-- cat.maps.eg-cups: both parts. -/
theorem eg_cups :
    (∀ A B : Type u, Nat.card A = 3 → Nat.card B = 3 → ThreeCups A B) ∧
    (∀ (A B : Type u) [Group A] [Group B], Nat.card A = 5 → Nat.card B = 5 →
      ∀ (x : A) (y : B), Generates x → Generates y → OrderFive A B x y) :=
  ⟨cups, order_five⟩

end Cups

/-! ### Groups of order three and four -/

section FalseSymmetries

/-- cat.maps.false-symmetries: the claim. -/
def SymmetriesDetermine : Prop :=
  ∀ (C : Type u) [Category.{v} C] (A B : C), Nonempty (Aut A ≃* Aut B) → Nonempty (A ≅ B)

/-- The group `ℤ/n` as an object of the category of groups. -/
abbrev Cyc (n : ℕ) : GrpCat.{0} := GrpCat.of (Multiplicative (ZMod n))

/-- The map `z ↦ -z` as an automorphism of `ℤ/n`. -/
def neg (n : ℕ) : Aut (Cyc n) := .of (MulEquiv.inv (Multiplicative (ZMod n))).toGrpIso

theorem neg_apply (n : ℕ) (z : ZMod n) :
    (neg n).asIso.hom (Multiplicative.ofAdd z) = Multiplicative.ofAdd (-z) := rfl

/-- Generators of `ℤ/n`, in terms of the multiplication of the ring `ℤ/n`. -/
theorem generator_iff (n : ℕ) (g : ZMod n) :
    (∀ z, z ∈ AddSubgroup.zmultiples g) ↔ ∃ k : ZMod n, k * g = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, hk⟩ z
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (z * k)
    refine ⟨m, ?_⟩
    change m • g = z
    rw [zsmul_eq_mul, hm, mul_assoc, hk, mul_one]

/-- An automorphism is determined by the image of the generator `1`, which is a generator. -/
theorem automorphisms (n : ℕ) (two : ∀ g : ZMod n, (∃ k, k * g = 1) → g = 1 ∨ g = -1)
    (a : Aut (Cyc n)) : a = 1 ∨ a = neg n := by
  let f : ZMod n →+ ZMod n := MonoidHom.toAdditive a.asIso.hom.hom
  have determined (z : ZMod n) : f z = z * f 1 := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    rw [← zsmul_eq_mul, ← map_zsmul, zsmul_one]
  have onto : Function.Surjective f := a.asIso.groupIsoToMulEquiv.surjective
  have unit : ∃ k, k * f 1 = 1 := by
    obtain ⟨k, hk⟩ := onto 1
    exact ⟨k, (determined k).symm.trans hk⟩
  rcases two _ unit with h | h
  · left
    have same (z : ZMod n) : f z = z := by rw [determined, h, mul_one]
    exact Aut.ext (Iso.ext (ConcreteCategory.hom_ext _ _ same))
  · right
    have opposite (z : ZMod n) : f z = -z := by rw [determined, h, mul_neg, mul_one]
    exact Aut.ext (Iso.ext (ConcreteCategory.hom_ext _ _ opposite))

theorem card_automorphisms (n : ℕ) (two : ∀ g : ZMod n, (∃ k, k * g = 1) → g = 1 ∨ g = -1)
    (ne : (1 : ZMod n) ≠ -1) : Nat.card (Aut (Cyc n)) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨1, neg n, fun h => ne ?_, ?_⟩
  · exact congrArg (fun a : Aut (Cyc n) => a.asIso.hom (Multiplicative.ofAdd (1 : ZMod n))) h
  · exact Set.eq_univ_of_forall fun a => automorphisms n two a

/-- The last paragraph: in the category of sets, non-empty finite sets with isomorphic groups of
permutations are isomorphic. -/
theorem sets_determined (A B : Type u) [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (h : Nonempty (Aut A ≃* Aut B)) : Nonempty (A ≅ B) := by
  have count (S : Type u) [Finite S] : Nat.card (Aut S) = (Nat.card S).factorial := by
    rw [Nat.card_congr (Aut.isoEquiv.trans equivEquivIso.symm), Nat.card_perm]
  obtain ⟨e⟩ := h
  have same : (Nat.card A).factorial = (Nat.card B).factorial := by
    rw [← count, ← count, Nat.card_congr e.toEquiv]
  have pos : 0 < Nat.card A := Nat.card_pos
  have pos' : 0 < Nat.card B := Nat.card_pos
  have : Nat.card A = Nat.card B := by
    rcases lt_trichotomy (Nat.card A) (Nat.card B) with l | l | l
    · exact absurd same ((Nat.factorial_lt pos).mpr l).ne
    · exact l
    · exact absurd same ((Nat.factorial_lt pos').mpr l).ne'
  exact (Finite.card_eq.mp this).map Equiv.toIso

/-- cat.maps.false-symmetries.witness: the two groups, the refutation, and the remarks on sets. -/
theorem false_symmetries :
    -- the generators of the two groups
    ((∀ g : ZMod 3, (∀ z, z ∈ AddSubgroup.zmultiples g) ↔ g = 1 ∨ g = 2) ∧ (2 : ZMod 3) = -1) ∧
    ((∀ g : ZMod 4, (∀ z, z ∈ AddSubgroup.zmultiples g) ↔ g = 1 ∨ g = 3) ∧ (3 : ZMod 4) = -1) ∧
    -- the automorphisms are `z ↦ z` and `z ↦ -z`
    (∀ a : Aut (Cyc 3), a = 1 ∨ a = neg 3) ∧ (∀ a : Aut (Cyc 4), a = 1 ∨ a = neg 4) ∧
    Nat.card (Aut (Cyc 3)) = 2 ∧ Nat.card (Aut (Cyc 4)) = 2 ∧
    -- the automorphism groups are isomorphic, the groups are not, and the claim is false
    Nonempty (Aut (Cyc 3) ≃* Aut (Cyc 4)) ∧ ¬ Nonempty (Cyc 3 ≅ Cyc 4) ∧
    ¬ SymmetriesDetermine.{1, 0} ∧
    -- sets: the empty set and a point, and the finite sets that are not empty
    (Nat.card (Aut PEmpty.{u + 1}) = 1 ∧ Nat.card (Aut PUnit.{u + 1}) = 1 ∧
      Nonempty (Aut PEmpty.{u + 1} ≃* Aut PUnit.{u + 1}) ∧
      ¬ Nonempty (PEmpty.{u + 1} ≅ PUnit.{u + 1})) ∧
    (∀ (A B : Type u) [Finite A] [Finite B] [Nonempty A] [Nonempty B],
      Nonempty (Aut A ≃* Aut B) → Nonempty (A ≅ B)) := by
  have two3 : ∀ g : ZMod 3, (∃ k, k * g = 1) → g = 1 ∨ g = -1 := by decide
  have two4 : ∀ g : ZMod 4, (∃ k, k * g = 1) → g = 1 ∨ g = -1 := by decide
  have c3 := card_automorphisms 3 two3 (by decide)
  have c4 := card_automorphisms 4 two4 (by decide)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have same : Nonempty (Aut (Cyc 3) ≃* Aut (Cyc 4)) := ⟨mulEquivOfPrimeCardEq c3 c4⟩
  have different : ¬ Nonempty (Cyc 3 ≅ Cyc 4) := by
    rintro ⟨i⟩
    have : Nat.card (ZMod 3) = Nat.card (ZMod 4) := Nat.card_congr i.groupIsoToMulEquiv.toEquiv
    rw [Nat.card_zmod, Nat.card_zmod] at this
    omega
  have sub (S : Type u) [Subsingleton S] : Subsingleton (Aut S) :=
    ⟨fun a b => Aut.ext (Iso.ext (ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _))⟩
  have s0 := sub PEmpty
  have s1 := sub PUnit
  refine ⟨⟨fun g => (generator_iff 3 g).trans (by revert g; decide), by decide⟩,
    ⟨fun g => (generator_iff 4 g).trans (by revert g; decide), by decide⟩,
    automorphisms 3 two3, automorphisms 4 two4, c3, c4, same, different,
    fun claim => different (claim _ _ _ same),
    ⟨Nat.card_unique, Nat.card_unique, ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩, ?_⟩, sets_determined⟩
  rintro ⟨i⟩
  exact (i.inv PUnit.unit).elim

end FalseSymmetries

/-! ### Counting arrows -/

section Counting

/-- All arrows of a category, each with its source and its target. -/
def Arrows (C : Type u) [Category.{v} C] : Type (max u v) := Σ p : C × C, (p.1 ⟶ p.2)

variable {C : Type u} [Groupoid.{v} C]

theorem finite_hom [Finite (Arrows C)] (x y : C) : Finite (x ⟶ y) :=
  Finite.of_injective (β := Arrows C) (fun f => ⟨(x, y), f⟩) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

theorem card_iso (x y : C) : Nat.card (x ≅ y) = Nat.card (x ⟶ y) :=
  Nat.card_congr (Groupoid.isoEquivHom x y)

theorem card_aut (x : C) : Nat.card (Aut x) = Nat.card (x ⟶ x) :=
  (Nat.card_congr Aut.isoEquiv).trans (card_iso x x)

/-- Step 1: a connected groupoid has `n² m` arrows. -/
theorem connected_count (conn : ∀ x y : C, Nonempty (x ⟶ y)) (c : C) [Finite C] [Finite (Aut c)] :
    Finite (Arrows C) ∧ Nat.card (Arrows C) = Nat.card C ^ 2 * Nat.card (Aut c) ∧
      ∀ x : C, Nat.card (Aut x) = Nat.card (Aut c) := by
  have iso (x y : C) : Nonempty (x ≅ y) := (conn x y).map fun f => asIso f
  have auts (x : C) : Finite (Aut x) ∧ Nat.card (Aut x) = Nat.card (Aut c) := by
    obtain ⟨fin, -, h, h'⟩ := (isomorphisms_torsor c x).2.2 (iso c x) inferInstance
    exact ⟨fin, h'.trans h.symm⟩
  have homs (x y : C) : Finite (x ⟶ y) ∧ Nat.card (x ⟶ y) = Nat.card (Aut c) := by
    obtain ⟨-, fin, h, -⟩ := (isomorphisms_torsor x y).2.2 (iso x y) (auts x).1
    exact ⟨.of_equiv _ (Groupoid.isoEquivHom x y), by rw [← card_iso, ← h, (auts x).2]⟩
  have (p : C × C) : Finite (p.1 ⟶ p.2) := (homs p.1 p.2).1
  have := Fintype.ofFinite C
  have fin : Finite (Σ p : C × C, (p.1 ⟶ p.2)) := inferInstance
  refine ⟨fin, ?_, fun x => (auts x).2⟩
  rw [Arrows, Nat.card_sigma, Finset.sum_congr rfl fun p _ => (homs p.1 p.2).2, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, smul_eq_mul, Nat.card_eq_fintype_card (α := C), sq]

/-- Step 3: without an arrow from `x` to `y` all arrows are automorphisms. -/
theorem apart_count (two : Nat.card C = 2) {x y : C} (ne : x ≠ y) (none : IsEmpty (x ⟶ y))
    [Finite (x ⟶ x)] [Finite (y ⟶ y)] :
    Nat.card (Arrows C) = Nat.card (Aut x) + Nat.card (Aut y) := by
  classical
  have none' : IsEmpty (y ⟶ x) := ⟨fun f => none.false (Groupoid.inv f)⟩
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite C
  have univ : (Finset.univ : Finset C) = {x, y} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_pair ne, ← Nat.card_eq_fintype_card, two]
  have all (z : C) : z = x ∨ z = y := by simpa [univ] using Finset.mem_univ z
  have (p : C × C) : Finite (p.1 ⟶ p.2) := by
    obtain ⟨s, t⟩ := p
    rcases all s with rfl | rfl <;> rcases all t with rfl | rfl <;> dsimp only <;> infer_instance
  rw [Arrows, Nat.card_sigma, Fintype.sum_prod_type, univ, Finset.sum_pair ne, Finset.sum_pair ne,
    Finset.sum_pair ne, card_aut, card_aut]
  simp

/-- Steps 2 and 3: the two cases of a groupoid with two objects and twelve arrows. -/
theorem twelve (two : Nat.card C = 2) (count : Nat.card (Arrows C) = 12) {x y : C} (ne : x ≠ y) :
    (Nonempty (x ⟶ y) → Nat.card (Aut x) = 3 ∧ Nat.card (Aut y) = 3) ∧
    (IsEmpty (x ⟶ y) → 1 ≤ Nat.card (Aut x) ∧ 1 ≤ Nat.card (Aut y) ∧
      Nat.card (Aut x) + Nat.card (Aut y) = 12) := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Arrows C) := Nat.finite_of_card_ne_zero (by omega)
  have homs (s t : C) : Finite (s ⟶ t) := finite_hom s t
  have auts (s : C) : Finite (Aut s) :=
    .of_equiv _ (Aut.isoEquiv.trans (Groupoid.isoEquivHom s s)).symm
  constructor
  · rintro ⟨f⟩
    have all (z : C) : z = x ∨ z = y := by
      by_contra out
      rw [not_or] at out
      have := Fintype.ofFinite C
      have := Finset.card_le_univ ({z, x, y} : Finset C)
      rw [Finset.card_eq_three.mpr ⟨z, x, y, out.1, out.2, ne, rfl⟩, ← Nat.card_eq_fintype_card,
        two] at this
      omega
    have conn (s t : C) : Nonempty (s ⟶ t) := by
      rcases all s with rfl | rfl <;> rcases all t with rfl | rfl
      · exact ⟨𝟙 _⟩
      · exact ⟨f⟩
      · exact ⟨Groupoid.inv f⟩
      · exact ⟨𝟙 _⟩
    obtain ⟨-, h, same⟩ := connected_count conn x
    rw [count, two] at h
    have := same y
    omega
  · intro none
    exact ⟨Nat.card_pos, Nat.card_pos, (apart_count two ne none).symm.trans count⟩

/-- Step 2: two objects and a copy of `G` as the arrows from each object to each object. -/
def Full (_G : Type) : Type := Bool

instance (G : Type) [Group G] : Groupoid.{0} (Full G) where
  Hom _ _ := G
  id _ := (1 : G)
  comp f g := (g * f : G)
  id_comp f := mul_one (M := G) f
  comp_id f := one_mul (M := G) f
  assoc f g h := (mul_assoc (G := G) h g f).symm
  inv f := (f⁻¹ : G)
  inv_comp f := mul_inv_cancel (G := G) f
  comp_inv f := inv_mul_cancel (G := G) f

/-- Step 3: two objects with the groups `P` and `Q`, and no arrows between them. -/
def Apart (_P _Q : Type) : Type := Bool

/-- The arrows of `Apart P Q`. -/
def Apart.Hom (P Q : Type) : Bool → Bool → Type
  | true, true => P
  | false, false => Q
  | true, false => Empty
  | false, true => Empty

instance (P Q : Type) [Group P] [Group Q] : Groupoid.{0} (Apart P Q) where
  Hom := Apart.Hom P Q
  id | true => (1 : P)
     | false => (1 : Q)
  comp {x y z} f g := match x, y, z, f, g with
    | true, true, true, f, g => @HMul.hMul P P P _ g f
    | false, false, false, f, g => @HMul.hMul Q Q Q _ g f
  id_comp {x y} f := match x, y, f with
    | true, true, f => mul_one (M := P) f
    | false, false, f => mul_one (M := Q) f
  comp_id {x y} f := match x, y, f with
    | true, true, f => one_mul (M := P) f
    | false, false, f => one_mul (M := Q) f
  assoc {w x y z} f g h := match w, x, y, z, f, g, h with
    | true, true, true, true, f, g, h => (mul_assoc (G := P) h g f).symm
    | false, false, false, false, f, g, h => (mul_assoc (G := Q) h g f).symm
  inv {x y} f := match x, y, f with
    | true, true, f => (f⁻¹ : P)
    | false, false, f => (f⁻¹ : Q)
  inv_comp {x y} f := match x, y, f with
    | true, true, f => mul_inv_cancel (G := P) f
    | false, false, f => mul_inv_cancel (G := Q) f
  comp_inv {x y} f := match x, y, f with
    | true, true, f => inv_mul_cancel (G := P) f
    | false, false, f => inv_mul_cancel (G := Q) f

theorem card_bool : Nat.card Bool = 2 := by simp

/-- Step 2: the connected case occurs. -/
theorem connected_occurs : ∃ (D : Type) (_ : Groupoid.{0} D) (x y : D), x ≠ y ∧ Nat.card D = 2 ∧
    Nat.card (Arrows D) = 12 ∧ Nonempty (x ⟶ y) ∧ Nat.card (Aut x) = 3 ∧ Nat.card (Aut y) = 3 := by
  let G := Multiplicative (ZMod 3)
  let D := Full G
  have aut (x : D) : Nat.card (Aut x) = 3 := (card_aut x).trans (Nat.card_zmod 3)
  have : Finite D := inferInstanceAs (Finite Bool)
  let x : D := true
  let y : D := false
  have ne : x ≠ y := Bool.noConfusion
  have : Finite (Aut x) := Nat.finite_of_card_ne_zero (by rw [aut]; omega)
  have count := (connected_count (C := D) (fun _ _ => ⟨(1 : G)⟩) x).2.1
  have two : Nat.card D = 2 := card_bool
  rw [aut, two] at count
  exact ⟨D, inferInstance, x, y, ne, two, count, ⟨(1 : G)⟩, aut x, aut y⟩

/-- Step 3: every pair of positive integers occurs, here with cyclic groups. -/
theorem apart_occurs (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ (D : Type) (_ : Groupoid.{0} D) (x y : D), x ≠ y ∧ Nat.card D = 2 ∧
      Nat.card (Arrows D) = p + q ∧ IsEmpty (x ⟶ y) ∧ Nat.card (Aut x) = p ∧
      Nat.card (Aut y) = q := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  let D := Apart (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let x : D := true
  let y : D := false
  have ax : Nat.card (Aut x) = p := (card_aut x).trans (Nat.card_zmod p)
  have ay : Nat.card (Aut y) = q := (card_aut y).trans (Nat.card_zmod q)
  have : Finite (x ⟶ x) := inferInstanceAs (Finite (ZMod p))
  have : Finite (y ⟶ y) := inferInstanceAs (Finite (ZMod q))
  have none : IsEmpty (x ⟶ y) := inferInstanceAs (IsEmpty Empty)
  have ne : x ≠ y := Bool.noConfusion
  have two : Nat.card D = 2 := card_bool
  exact ⟨D, inferInstance, x, y, ne, two, by rw [apart_count two ne none, ax, ay], none, ax, ay⟩

/-- x.cat.maps.count-arrows.solution: parts (a) and (b). -/
theorem count_arrows :
    -- (a)
    (∀ (C : Type u) [Groupoid.{v} C] (n m : ℕ) (c : C), 0 < n → 0 < m →
      (∀ x y : C, Nonempty (x ⟶ y)) → Nat.card C = n → Nat.card (Aut c) = m →
      Finite (Arrows C) ∧ Nat.card (Arrows C) = n ^ 2 * m) ∧
    -- (b) the possible orders
    (∀ (C : Type u) [Groupoid.{v} C] (x y : C), x ≠ y → Nat.card C = 2 →
      Nat.card (Arrows C) = 12 →
      (Nat.card (Aut x) = 3 ∧ Nat.card (Aut y) = 3) ∨
      (1 ≤ Nat.card (Aut x) ∧ 1 ≤ Nat.card (Aut y) ∧
        Nat.card (Aut x) + Nat.card (Aut y) = 12)) ∧
    -- (b) every pair on the list occurs
    (∀ p q : ℕ, (p = 3 ∧ q = 3) ∨ (1 ≤ p ∧ 1 ≤ q ∧ p + q = 12) →
      ∃ (D : Type) (_ : Groupoid.{0} D) (x y : D), x ≠ y ∧ Nat.card D = 2 ∧
        Nat.card (Arrows D) = 12 ∧ Nat.card (Aut x) = p ∧ Nat.card (Aut y) = q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro C _ n m c hn hm conn rfl rfl
    have : Finite C := Nat.finite_of_card_ne_zero (by omega)
    have : Finite (Aut c) := Nat.finite_of_card_ne_zero (by omega)
    exact ⟨(connected_count conn c).1, (connected_count conn c).2.1⟩
  · intro C _ x y ne two count
    rcases isEmpty_or_nonempty (x ⟶ y) with h | h
    · exact .inr ((twelve two count ne).2 h)
    · exact .inl ((twelve two count ne).1 h)
  · rintro p q (⟨rfl, rfl⟩ | ⟨hp, hq, sum⟩)
    · obtain ⟨D, i, x, y, ne, two, count, -, hx, hy⟩ := connected_occurs
      exact ⟨D, i, x, y, ne, two, count, hx, hy⟩
    · obtain ⟨D, i, x, y, ne, two, count, -, hx, hy⟩ := apart_occurs p q hp hq
      exact ⟨D, i, x, y, ne, two, count.trans sum, hx, hy⟩

end Counting

end Arche.Lessons.First.W3Maps.Groupoids
