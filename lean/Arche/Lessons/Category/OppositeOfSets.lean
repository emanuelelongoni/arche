import Arche.Lessons.Category.StructuredCategories
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Opposites
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.BooleanAlgebra.Set

/-!
Power sets, complete atomic Boolean algebras and the opposite of the category of sets (issue 490). In
Lean, `f ≫ g` is the prose `g ∘ f`. `IsLUB S s` says `s = ⋁ S`. Joins of atoms and the matching of
arrows are computed by hand. Mathlib's atomic lattices, order isomorphisms with sets of atoms, complete
lattice homomorphisms and equivalences of categories are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.OppositeOfSets

open CategoryTheory Arche.Lessons.Category.ConcreteCategories
open Arche.Lessons.Category.StructuredCategories

universe v

/-- cat.examples.preimages. A minimal element among those different from `0`. -/
def IsAt {A : Type v} [BooleanAlgebra A] (p : A) : Prop := p ≠ ⊥ ∧ ∀ b, b ≠ ⊥ → b ≤ p → b = p

section PowerSets

variable {X Y Z : Type v}

/-- cat.examples.preimages.proof step 1. The union contains every member and lies in every upper
bound. -/
theorem union_lub (S : Set (Set X)) : IsLUB S {x | ∃ V ∈ S, x ∈ V} :=
  ⟨fun V hV _ hx => ⟨V, hV, hx⟩, fun _ hW _ ⟨_, hV, hx⟩ => hW hV hx⟩

/-- cat.examples.preimages.proof step 1. The intersection. -/
theorem inter_glb (S : Set (Set X)) : IsGLB S {x | ∀ V ∈ S, x ∈ V} :=
  ⟨fun V hV _ hx => hx V hV, fun _ hW _ hx _ hV => hW hV hx⟩

/-- cat.examples.preimages.proof step 1. The atoms are the one-element sets. -/
theorem atom_iff (V : Set X) : IsAt V ↔ ∃ x, V = {x} := by
  constructor
  · rintro ⟨nonempty, least⟩
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp nonempty
    have some : ({x} : Set X) ≠ ⊥ := (Set.singleton_nonempty x).ne_empty
    exact ⟨x, (least {x} some (Set.singleton_subset_iff.mpr hx)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(Set.singleton_nonempty x).ne_empty, fun W nonempty hW => ?_⟩
    obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp nonempty
    have same : y = x := hW hy
    exact Set.Subset.antisymm hW (Set.singleton_subset_iff.mpr (same ▸ hy))

/-- cat.examples.preimages.proof step 1. Below every non-empty set there is a one-element set. -/
theorem power_completeAtomic (X : Type v) : CompleteAtomic (Set X) := by
  refine ⟨fun S => ⟨⟨_, union_lub S⟩, ⟨_, inter_glb S⟩⟩, fun V nonempty => ?_⟩
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp nonempty
  exact ⟨{x}, Set.singleton_subset_iff.mpr hx, (atom_iff {x}).mpr ⟨x, rfl⟩⟩

/-- cat.examples.preimages, part 2. The preimage map `u⁻¹`. -/
def pre (u : X → Y) : Set Y → Set X := fun V => {x | u x ∈ V}

/-- cat.examples.preimages.proof step 2. -/
theorem pre_complete (u : X → Y) : CompleteMap (pre u) := by
  refine ⟨fun V => rfl, fun S s hs => ?_, fun S s hs => ?_⟩
  · have join : pre u s = {x | ∃ W ∈ pre u '' S, x ∈ W} := by
      rw [hs.unique (union_lub S)]
      ext x
      constructor
      · rintro ⟨V, hV, hx⟩
        exact ⟨pre u V, ⟨V, hV, rfl⟩, hx⟩
      · rintro ⟨_, ⟨V, hV, rfl⟩, hx⟩
        exact ⟨V, hV, hx⟩
    rw [join]
    exact union_lub _
  · have meet : pre u s = {x | ∀ W ∈ pre u '' S, x ∈ W} := by
      rw [hs.unique (inter_glb S)]
      ext x
      constructor
      · rintro hx _ ⟨V, hV, rfl⟩
        exact hx V hV
      · exact fun hx V hV => hx (pre u V) ⟨V, hV, rfl⟩
    rw [meet]
    exact inter_glb _

/-- cat.examples.preimages.proof steps 3 and 4. A set is the union of its one-element subsets, and a
complete homomorphism preserves this union. -/
theorem from_singles {h : Set Y → Set X} (hh : CompleteMap h) (V : Set Y) (x : X) :
    x ∈ h V ↔ ∃ y ∈ V, x ∈ h {y} := by
  have whole : IsLUB {W : Set Y | ∃ y ∈ V, W = {y}} V := by
    refine ⟨?_, fun W hW y hy => hW ⟨y, hy, rfl⟩ rfl⟩
    rintro _ ⟨y, hy, rfl⟩ _ rfl
    exact hy
  have kept := (hh.join _ V whole).unique (union_lub _)
  rw [kept]
  constructor
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hx⟩
    exact ⟨y, hy, hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨h {y}, ⟨{y}, ⟨y, hy, rfl⟩, rfl⟩, hx⟩

/-- cat.examples.preimages.proof step 3. The sets `h {y}` cut `X` into disjoint pieces. Only `0`, `1`,
meets of two sets and the unions of one-element sets are used. -/
theorem pieces {h : Set Y → Set X} (hb : BoolMap h)
    (singles : ∀ V x, x ∈ h V ↔ ∃ y ∈ V, x ∈ h {y}) (x : X) : ∃! y, x ∈ h {y} := by
  have cover : x ∈ h Set.univ := by
    have top : h Set.univ = Set.univ := hb.top
    rw [top]
    trivial
  obtain ⟨y, _, hy⟩ := (singles Set.univ x).mp cover
  refine ⟨y, hy, fun y' hy' => ?_⟩
  by_contra different
  have disjoint : ({y'} : Set Y) ⊓ {y} = ⊥ := by
    ext z
    exact ⟨fun ⟨one, two⟩ => different (one.symm.trans two), False.elim⟩
  have both : x ∈ h ({y'} ⊓ {y}) := by
    rw [hb.meet]
    exact ⟨hy', hy⟩
  rw [disjoint, hb.bot] at both
  exact both

/-- cat.examples.preimages.proof steps 3–5. The function `u`, the equation `h = u⁻¹`, and uniqueness. -/
theorem from_pieces {h : Set Y → Set X} (hb : BoolMap h)
    (singles : ∀ V x, x ∈ h V ↔ ∃ y ∈ V, x ∈ h {y}) :
    ∃ u : X → Y, h = pre u ∧ (∀ w, h = pre w → w = u) ∧ ∀ x y, x ∈ h {y} ↔ y = u x := by
  -- Step 3.
  choose u hu only using pieces hb singles
  have value (x : X) (y : Y) : x ∈ h {y} ↔ y = u x :=
    ⟨only x y, by rintro rfl; exact hu x⟩
  refine ⟨u, ?_, fun w hw => ?_, value⟩
  · -- Step 4. Both maps preserve the union of the one-element subsets and agree on them.
    funext V
    ext x
    rw [singles V x, from_singles (pre_complete u) V x]
    have agree (y : Y) : x ∈ h {y} ↔ x ∈ pre u {y} := (value x y).trans eq_comm
    simp only [agree]
  · -- Step 5.
    funext x
    have mine : x ∈ h {w x} := by
      rw [hw]
      exact rfl
    exact (value x (w x)).mp mine

/-- cat.examples.preimages.proof, last remark. For finite `Y` only finite unions occur, so a
homomorphism of Boolean algebras is enough. -/
theorem from_finite_singles [Finite Y] {h : Set Y → Set X} (hb : BoolMap h) (V : Set Y) (x : X) :
    x ∈ h V ↔ ∃ y ∈ V, x ∈ h {y} := by
  refine Set.Finite.induction_on V V.toFinite ?_ fun {y W} _ _ step => ?_
  · have none : h ∅ = ∅ := hb.bot
    rw [none]
    exact ⟨False.elim, fun ⟨_, hy, _⟩ => hy.elim⟩
  · have join : h (insert y W) = h {y} ⊔ h W := hb.join {y} W
    rw [join]
    constructor
    · rintro (hx | hx)
      · exact ⟨y, Or.inl rfl, hx⟩
      · obtain ⟨z, hz, hx⟩ := step.mp hx
        exact ⟨z, Or.inr hz, hx⟩
    · rintro ⟨z, rfl | hz, hx⟩
      · exact Or.inl hx
      · exact Or.inr (step.mpr ⟨z, hz, hx⟩)

/-- cat.examples.preimages.proof steps 1–6 and the two closing remarks. -/
theorem preimages (X Y : Type v) :
    (CompleteAtomic (Set X) ∧
      (∀ S : Set (Set X), IsLUB S {x | ∃ V ∈ S, x ∈ V} ∧ IsGLB S {x | ∀ V ∈ S, x ∈ V}) ∧
      ∀ V : Set X, IsAt V ↔ ∃ x, V = {x}) ∧
    (∀ u : X → Y, CompleteMap (pre u)) ∧
    (∀ h : Set Y → Set X, CompleteMap h →
      ∃ u : X → Y, h = pre u ∧ (∀ w, h = pre w → w = u) ∧ ∀ x y, x ∈ h {y} ↔ y = u x) ∧
    (pre (fun x : X => x) = (fun V => V) ∧
      ∀ (Z : Type v) (u : X → Y) (w : Y → Z), pre (w ∘ u) = pre u ∘ pre w) ∧
    (Finite Y → ∀ h : Set Y → Set X, BoolMap h → CompleteMap h) ∧
    (IsEmpty Y → Nonempty X → ¬ ∃ h : Set Y → Set X, CompleteMap h) := by
  refine ⟨⟨power_completeAtomic X, fun S => ⟨union_lub S, inter_glb S⟩, atom_iff⟩, pre_complete,
    fun h hh => from_pieces (completeMap_boolMap hh) (from_singles hh),
    ⟨rfl, fun _ _ _ => rfl⟩, fun _ h hb => ?_, ?_⟩
  · obtain ⟨u, rfl, _⟩ := from_pieces hb (from_finite_singles hb)
    exact pre_complete u
  · rintro none ⟨x⟩ ⟨h, hh⟩
    -- The least and the greatest element are the same, and their images are not.
    have same : (⊥ : Set Y) = ⊤ := Set.eq_empty_of_isEmpty _ |>.symm
    have clash : (⊥ : Set X) = ⊤ := by
      rw [← (completeMap_boolMap hh).bot, same, (completeMap_boolMap hh).top]
    have impossible : x ∈ (⊥ : Set X) := by
      rw [clash]
      trivial
    exact impossible

/-- cat.examples.preimages. Functions are matched with complete homomorphisms. -/
theorem pre_bijective (X Y : Type v) :
    Function.Bijective (fun u : X → Y => (⟨pre u, pre_complete u⟩ : {h // CompleteMap h})) := by
  constructor
  · intro u w e
    obtain ⟨_, _, only, _⟩ := (preimages X Y).2.2.1 (pre u) (pre_complete u)
    exact (only u rfl).trans (only w (congrArg Subtype.val e)).symm
  · rintro ⟨h, hh⟩
    obtain ⟨u, rfl, _⟩ := (preimages X Y).2.2.1 h hh
    exact ⟨u, rfl⟩

/-- cat.examples.preimages, the example. -/
theorem preimages_count :
    Nat.card (Set (Fin 3)) = 8 ∧ Nat.card (Set (Fin 2)) = 4 ∧
    Nat.card {h : Set (Fin 3) → Set (Fin 2) // CompleteMap h} = 9 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ (pre_bijective (Fin 2) (Fin 3)))]
  simp

end PowerSets

section Atoms

variable {A : Type v} [BooleanAlgebra A]

/-- cat.examples.atoms. The set of atoms. -/
def At (A : Type v) [BooleanAlgebra A] : Type v := {p : A // IsAt p}

/-- cat.examples.atoms. The set `β(a)` of the atoms below `a`. -/
def below (a : A) : Set (At A) := {p | p.1 ≤ a}

/-- `s` is the join of the set `S` of atoms. -/
def Joins (S : Set (At A)) (s : A) : Prop := IsLUB (Subtype.val '' S) s

/-- cat.examples.atoms.proof, before step 1. The meet with an atom is `0` or the atom. -/
theorem meet_atom {p : A} (hp : IsAt p) (x : A) : p ⊓ x = ⊥ ∨ p ⊓ x = p := by
  by_cases h : p ⊓ x = ⊥
  · exact Or.inl h
  · exact Or.inr (hp.2 _ h inf_le_left)

/-- cat.examples.atoms.proof step 1. Every element is the join of the atoms below it. -/
theorem recover (hA : CompleteAtomic A) (a : A) : Joins (below a) a := by
  obtain ⟨b, hb⟩ := (hA.1 (Subtype.val '' below a)).1
  have b_le : b ≤ a := hb.2 (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  have outside : a ⊓ bᶜ = ⊥ := by
    by_contra h
    obtain ⟨p, hp, atom⟩ := hA.2 _ h
    have inB : p ≤ b := hb.1 ⟨⟨p, atom⟩, hp.trans inf_le_left, rfl⟩
    have inCompl : p ≤ bᶜ := hp.trans inf_le_right
    have zero : p ≤ ⊥ := (le_inf inB inCompl).trans (inf_compl_eq_bot).le
    exact atom.1 (le_bot_iff.mp zero)
  have a_le : a ≤ b := by
    calc
      a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = a ⊓ b ⊔ a ⊓ bᶜ := inf_sup_left _ _ _
      _ = a ⊓ b := by rw [outside, sup_bot_eq]
      _ ≤ b := inf_le_right
  have equal : a = b := le_antisymm a_le b_le
  rwa [← equal] at hb

/-- cat.examples.atoms.proof step 2. The complement of an atom outside `S` lies above all of `S`. -/
theorem separate {S : Set (At A)} {s : A} (hs : Joins S s) : below s = S := by
  ext p
  refine ⟨fun hp => ?_, fun hp => hs.1 ⟨p, hp, rfl⟩⟩
  by_contra outside
  have bound : p.1ᶜ ∈ upperBounds (Subtype.val '' S) := by
    rintro _ ⟨q, hq, rfl⟩
    have zero : q.1 ⊓ p.1 = ⊥ := by
      by_contra h
      have one : q.1 ⊓ p.1 = p.1 := p.2.2 _ h inf_le_right
      have two : q.1 ⊓ p.1 = q.1 := q.2.2 _ h inf_le_left
      have same : p = q := Subtype.ext (one.symm.trans two)
      exact outside (same ▸ hq)
    calc
      q.1 = q.1 ⊓ (p.1 ⊔ p.1ᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = q.1 ⊓ p.1 ⊔ q.1 ⊓ p.1ᶜ := inf_sup_left _ _ _
      _ = q.1 ⊓ p.1ᶜ := by rw [zero, bot_sup_eq]
      _ ≤ p.1ᶜ := inf_le_right
  have s_le : s ≤ p.1ᶜ := hs.2 bound
  have under : p.1 ≤ p.1ᶜ := le_trans hp s_le
  have zero : p.1 ≤ ⊥ := (le_inf le_rfl under).trans (inf_compl_eq_bot).le
  exact p.2.1 (le_bot_iff.mp zero)

/-- cat.examples.atoms.proof step 4. `β` preserves and reflects the order. -/
theorem below_order (hA : CompleteAtomic A) (a b : A) : a ≤ b ↔ below a ⊆ below b := by
  constructor
  · exact fun h p hp => le_trans hp h
  · intro h
    exact (recover hA a).2 (by rintro _ ⟨p, hp, rfl⟩; exact h hp)

/-- cat.examples.atoms.proof step 4, as in grp.order.isomorphism-invariants, part 1. A map with an
inverse that preserves and reflects the order preserves all least upper bounds. -/
theorem keeps_lub {P Q : Type v} [PartialOrder P] [PartialOrder Q] {f : P → Q} {g : Q → P}
    (order : ∀ a b, a ≤ b ↔ f a ≤ f b) (fg : ∀ q, f (g q) = q) (S : Set P) (s : P) (hs : IsLUB S s) :
    IsLUB (f '' S) (f s) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (order a s).mp (hs.1 ha)
  · have bound : s ≤ g q := hs.2 fun a ha => (order a _).mpr (by rw [fg]; exact hq ⟨a, ha, rfl⟩)
    rw [← fg q]
    exact (order _ _).mp bound

theorem keeps_glb {P Q : Type v} [PartialOrder P] [PartialOrder Q] {f : P → Q} {g : Q → P}
    (order : ∀ a b, a ≤ b ↔ f a ≤ f b) (fg : ∀ q, f (g q) = q) (S : Set P) (s : P) (hs : IsGLB S s) :
    IsGLB (f '' S) (f s) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (order s a).mp (hs.1 ha)
  · have bound : g q ≤ s := hs.2 fun a ha => (order _ a).mpr (by rw [fg]; exact hq ⟨a, ha, rfl⟩)
    rw [← fg q]
    exact (order _ _).mp bound

/-- cat.examples.atoms.proof steps 1–5. -/
theorem atoms (hA : CompleteAtomic A) :
    (∀ a : A, Joins (below a) a) ∧ (∀ (S : Set (At A)) (s : A), Joins S s → below s = S) ∧
    ∃ join : Set (At A) → A, (∀ S, Joins S (join S)) ∧
      (∀ a, join (below a) = a) ∧ (∀ S, below (join S) = S) ∧
      (∀ a b : A, a ≤ b ↔ below a ⊆ below b) ∧
      CompleteMap (below : A → Set (At A)) ∧ CompleteMap join := by
  refine ⟨recover hA, fun S s => separate, ?_⟩
  choose join hjoin using fun S : Set (At A) => (hA.1 (Subtype.val '' S)).1
  -- Step 3.
  have back (a : A) : join (below a) = a := (hjoin (below a)).unique (recover hA a)
  have forth (S : Set (At A)) : below (join S) = S := separate (hjoin S)
  -- Step 4.
  have order := below_order hA
  have order' (S T : Set (At A)) : S ≤ T ↔ join S ≤ join T := by
    rw [order, forth, forth]
  -- Step 5.
  have compl (a : A) : below aᶜ = (below a)ᶜ := by
    have meet : below a ∩ below aᶜ = ∅ := by
      ext p
      refine ⟨fun ⟨h, h'⟩ => ?_, False.elim⟩
      have zero : p.1 ≤ ⊥ := (le_inf h h').trans (inf_compl_eq_bot).le
      exact p.2.1 (le_bot_iff.mp zero)
    have join_univ : below a ∪ below aᶜ = Set.univ := by
      have lub := keeps_lub (f := below) order forth {a, aᶜ} (a ⊔ aᶜ) isLUB_pair
      rw [Set.image_pair] at lub
      have two : below a ∪ below aᶜ = below (a ⊔ aᶜ) := isLUB_pair.unique lub
      rw [two, sup_compl_eq_top]
      exact Set.eq_univ_of_forall fun p => (le_top : p.1 ≤ ⊤)
    ext p
    refine ⟨fun h h' => ?_, fun h => ?_⟩
    · have both : p ∈ below a ∩ below aᶜ := ⟨h', h⟩
      rw [meet] at both
      exact both
    · have either : p ∈ below a ∪ below aᶜ := by rw [join_univ]; trivial
      exact either.resolve_left h
  have compl' (S : Set (At A)) : join Sᶜ = (join S)ᶜ := by
    rw [← back (join S)ᶜ, compl, forth]
  exact ⟨join, hjoin, back, forth, order,
    ⟨compl, fun S s => keeps_lub (g := join) order forth S s, fun S s => keeps_glb (g := join) order forth S s⟩,
    ⟨compl', fun S s => keeps_lub (g := below) order' back S s, fun S s => keeps_glb (g := below) order' back S s⟩⟩

end Atoms

section Category

/-- An object of the category of complete atomic Boolean algebras. -/
structure CAB : Type (v + 1) where
  carrier : Type v
  [alg : BooleanAlgebra carrier]
  complete : CompleteAtomic carrier

attribute [instance] CAB.alg

/-- cat.examples.rings-and-boolean-algebras, part 3. The category `CABool`. -/
instance : Category.{v} CAB.{v} :=
  (cat (rings_and_boolean_algebras.2.2 CAB.{v} (fun A => A.carrier) fun A => A.complete)).toCategory

/-- The function under an arrow. -/
abbrev CAB.fn {A B : CAB.{v}} (f : A ⟶ B) : A.carrier → B.carrier := Arrow.fn f

theorem CAB.map {A B : CAB.{v}} (f : A ⟶ B) : CompleteMap (CAB.fn f) := Arrow.adm f

theorem CAB.eq {A B : CAB.{v}} {f g : A ⟶ B} (h : CAB.fn f = CAB.fn g) : f = g :=
  Arrow.eq fun x => congrFun h x

/-- cat.examples.preimages, part 1. The object `𝒫(X)`. -/
def pow (X : Type v) : CAB.{v} := ⟨Set X, power_completeAtomic X⟩

/-- cat.examples.atoms, part 2. The isomorphism `β_A` in `CABool`. -/
theorem atoms_iso (A : CAB.{v}) :
    ∃ i : A ≅ pow (At A.carrier), CAB.fn i.hom = below ∧ ∀ S, Joins S (CAB.fn i.inv S) := by
  obtain ⟨_, _, join, hjoin, back, forth, _, one, two⟩ := atoms A.complete
  exact ⟨⟨⟨below, one⟩, ⟨join, two⟩, CAB.eq (funext back), CAB.eq (funext forth)⟩, rfl, hjoin⟩

/-- cat.examples.atoms.proof steps 1–5, with part 2 as an isomorphism in `CABool`, and the smallest
case. -/
theorem atoms_theorem (A : CAB.{v}) :
    (∀ a : A.carrier, Joins (below a) a) ∧
    (∀ (S : Set (At A.carrier)) (s : A.carrier), Joins S s → below s = S) ∧
    (∃ i : A ≅ pow (At A.carrier), CAB.fn i.hom = below ∧ ∀ S, Joins S (CAB.fn i.inv S)) ∧
    ((⊥ : A.carrier) = ⊤ → (∀ a b : A.carrier, a = b) ∧ IsEmpty (At A.carrier)) := by
  obtain ⟨one, two, _⟩ := atoms A.complete
  refine ⟨one, two, atoms_iso A, fun h => ?_⟩
  have zero (a : A.carrier) : a = ⊥ := le_bot_iff.mp (le_top.trans h.ge)
  exact ⟨fun a b => (zero a).trans (zero b).symm, ⟨fun p => p.2.1 (zero p.1)⟩⟩

open Opposite

/-- cat.examples.opposite-of-sets, part 1. The arrow `u★ : Y ⟶ X` of `Setᵒᵖ` goes to `u⁻¹`. -/
def inverseImage {X Y : (Type v)ᵒᵖ} (u : Y ⟶ X) : pow Y.unop ⟶ pow X.unop :=
  ⟨pre fun x => u.unop x, pre_complete _⟩

/-- cat.examples.opposite-of-sets.proof step 1. -/
theorem power_sets :
    (∀ X : (Type v)ᵒᵖ, inverseImage (𝟙 X) = 𝟙 (pow X.unop)) ∧
    (∀ (Z Y X : (Type v)ᵒᵖ) (w : Z ⟶ Y) (u : Y ⟶ X),
      inverseImage (w ≫ u) = inverseImage w ≫ inverseImage u) ∧
    ∀ Y X : (Type v)ᵒᵖ, Function.Bijective (inverseImage : (Y ⟶ X) → (pow Y.unop ⟶ pow X.unop)) := by
  refine ⟨fun X => CAB.eq (preimages X.unop X.unop).2.2.2.1.1,
    fun Z Y X w u => CAB.eq ((preimages X.unop Y.unop).2.2.2.1.2 Z.unop _ _), fun Y X => ⟨?_, ?_⟩⟩
  · intro u w e
    have same := (pre_bijective X.unop Y.unop).1 (Subtype.ext (congrArg CAB.fn e))
    exact Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun x => congrFun same x)
  · intro h
    obtain ⟨u, hu⟩ := (pre_bijective X.unop Y.unop).2 ⟨CAB.fn h, CAB.map h⟩
    exact ⟨(↾u).op, CAB.eq (congrArg Subtype.val hu)⟩

/-- cat.examples.opposite-of-sets.proof step 3. The equation `β_B ∘ h = u⁻¹ ∘ β_A`. -/
def Matches {A B : CAB.{v}} (h : A ⟶ B) (u : At B.carrier → At A.carrier) : Prop :=
  below ∘ CAB.fn h = pre u ∘ below

/-- cat.examples.opposite-of-sets.proof step 4. The equation says `q ≤ h(a)` iff `u(q) ≤ a`. -/
theorem matches_iff {A B : CAB.{v}} (h : A ⟶ B) (u : At B.carrier → At A.carrier) :
    Matches h u ↔ ∀ q a, q.1 ≤ CAB.fn h a ↔ (u q).1 ≤ a :=
  ⟨fun e q a => Set.ext_iff.mp (congrFun e a) q, fun e => funext fun a => Set.ext fun q => e q a⟩

/-- cat.examples.opposite-of-sets.proof step 3. Carry the arrow over to power sets. -/
theorem transport (A B : CAB.{v}) :
    (∀ h : A ⟶ B, ∃! u : At B.carrier → At A.carrier, Matches h u) ∧
    ∀ u : At B.carrier → At A.carrier, ∃! h : A ⟶ B, Matches h u := by
  obtain ⟨i, hi, _⟩ := atoms_iso A
  obtain ⟨j, hj, _⟩ := atoms_iso B
  have carry (h : A ⟶ B) (u : At B.carrier → At A.carrier) :
      Matches h u ↔ CAB.fn (i.inv ≫ h ≫ j.hom) = pre u := by
    have other : Matches h u ↔ h ≫ j.hom = i.hom ≫ (⟨pre u, pre_complete u⟩ : pow _ ⟶ pow _) := by
      unfold Matches
      rw [← hi, ← hj]
      exact ⟨fun e => CAB.eq e, fun e => congrArg CAB.fn e⟩
    rw [other, ← Iso.inv_comp_eq]
    exact ⟨fun e => congrArg CAB.fn e, fun e => CAB.eq e⟩
  constructor
  · intro h
    obtain ⟨u, hu, only, _⟩ := (preimages (At B.carrier) (At A.carrier)).2.2.1 _
      (CAB.map (i.inv ≫ h ≫ j.hom))
    exact ⟨u, (carry h u).mpr hu, fun w hw => only w ((carry h w).mp hw)⟩
  · intro u
    let g : pow (At A.carrier) ⟶ pow (At B.carrier) := ⟨pre u, pre_complete u⟩
    refine ⟨i.hom ≫ g ≫ j.inv, (carry _ u).mpr ?_, fun h hh => ?_⟩
    · have there : i.inv ≫ (i.hom ≫ g ≫ j.inv) ≫ j.hom = g := by
        rw [Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id, i.inv_hom_id_assoc]
      rw [there]
    · have image : i.inv ≫ h ≫ j.hom = g := CAB.eq ((carry h u).mp hh)
      rw [← image, Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id, i.hom_inv_id_assoc]

/-- cat.examples.opposite-of-sets.proof step 4. The two formulas. -/
theorem formulas {A B : CAB.{v}} {h : A ⟶ B} {u : At B.carrier → At A.carrier} (e : Matches h u) :
    (∀ q p, q.1 ≤ CAB.fn h p.1 ↔ p = u q) ∧ ∀ a, Joins {q | (u q).1 ≤ a} (CAB.fn h a) := by
  have read := (matches_iff h u).mp e
  constructor
  · intro q p
    rw [read]
    exact ⟨fun le => Subtype.ext (p.2.2 _ (u q).2.1 le).symm, by rintro rfl; exact le_rfl⟩
  · intro a
    have same : {q | (u q).1 ≤ a} = below (CAB.fn h a) := Set.ext fun q => (read q a).symm
    rw [same]
    exact recover B.complete _

/-- cat.examples.opposite-of-sets.proof step 5. Composites correspond in the reverse order. -/
theorem composites {A B D : CAB.{v}} {h : A ⟶ B} {k : B ⟶ D} {u : At B.carrier → At A.carrier}
    {w : At D.carrier → At B.carrier} (hu : Matches h u) (kw : Matches k w) :
    Matches (h ≫ k) (u ∘ w) := by
  calc
    below ∘ CAB.fn (h ≫ k) = (below ∘ CAB.fn k) ∘ CAB.fn h := rfl
    _ = (pre w ∘ below) ∘ CAB.fn h := by rw [kw]
    _ = pre w ∘ (below ∘ CAB.fn h) := rfl
    _ = pre w ∘ (pre u ∘ below) := by rw [hu]
    _ = pre (u ∘ w) ∘ below := rfl

/-- cat.examples.opposite-of-sets.proof steps 1–5, and the example of translation. -/
theorem opposite_of_sets :
    ((∀ X : (Type v)ᵒᵖ, inverseImage (𝟙 X) = 𝟙 (pow X.unop)) ∧
      (∀ (Z Y X : (Type v)ᵒᵖ) (w : Z ⟶ Y) (u : Y ⟶ X),
        inverseImage (w ≫ u) = inverseImage w ≫ inverseImage u) ∧
      ∀ Y X : (Type v)ᵒᵖ,
        Function.Bijective (inverseImage : (Y ⟶ X) → (pow Y.unop ⟶ pow X.unop))) ∧
    (∀ A : CAB.{v}, Nonempty (A ≅ pow (At A.carrier))) ∧
    (∀ A B : CAB.{v},
      (∀ h : A ⟶ B, ∃! u : At B.carrier → At A.carrier, Matches h u) ∧
      (∀ u : At B.carrier → At A.carrier, ∃! h : A ⟶ B, Matches h u) ∧
      ∀ (h : A ⟶ B) (u : At B.carrier → At A.carrier), Matches h u →
        (∀ q p, q.1 ≤ CAB.fn h p.1 ↔ p = u q) ∧ ∀ a, Joins {q | (u q).1 ≤ a} (CAB.fn h a)) ∧
    (∀ (A B D : CAB.{v}) (h : A ⟶ B) (k : B ⟶ D) (u : At B.carrier → At A.carrier)
      (w : At D.carrier → At B.carrier), Matches h u → Matches k w → Matches (h ≫ k) (u ∘ w)) ∧
    ∀ A : CAB.{v}, (∃! _ : At A.carrier, True) → ∀ B : CAB.{v}, ∃! _ : A ⟶ B, True := by
  refine ⟨power_sets, fun A => ?_, fun A B => ?_, fun _ _ _ _ _ _ _ => composites, ?_⟩
  · obtain ⟨i, _⟩ := atoms_iso A
    exact ⟨i⟩
  · exact ⟨(transport A B).1, (transport A B).2, fun _ _ => formulas⟩
  · rintro A ⟨p, _, only⟩ B
    obtain ⟨h, _, one⟩ := (transport A B).2 fun _ => p
    refine ⟨h, trivial, fun k _ => one k ?_⟩
    obtain ⟨u, hu, _⟩ := (transport A B).1 k
    have constant : u = fun _ => p := funext fun q => only (u q) trivial
    rwa [constant] at hu

end Category

section Divisors

/-- cat.examples.atoms, the example. The divisors `1, 2, 3, 6` of `6`. This is
not an abbreviation, so that the usual order of numbers is not found. -/
def Six : Type := {d : ℕ // d ∈ ({1, 2, 3, 6} : Finset ℕ)}

instance : DecidableEq Six := inferInstanceAs (DecidableEq {d : ℕ // d ∈ ({1, 2, 3, 6} : Finset ℕ)})

instance : Fintype Six := inferInstanceAs (Fintype {d : ℕ // d ∈ ({1, 2, 3, 6} : Finset ℕ)})

/-- Divisibility, with `gcd`, `lcm` and the complement `6 / d`. -/
@[reducible] def six : BooleanAlgebra Six where
  le a b := a.1 ∣ b.1
  lt a b := a.1 ∣ b.1 ∧ ¬ b.1 ∣ a.1
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge := by decide
  le_antisymm := by decide
  sup a b := ⟨Nat.lcm a.1 b.1, by revert a b; decide⟩
  inf a b := ⟨Nat.gcd a.1 b.1, by revert a b; decide⟩
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_inf := by decide
  compl a := ⟨6 / a.1, by revert a; decide⟩
  top := ⟨6, by decide⟩
  bot := ⟨1, by decide⟩
  inf_compl_le_bot := by decide
  top_le_sup_compl := by decide
  le_top := by decide
  bot_le := by decide

def one : Six := ⟨1, by decide⟩

instance (p : Six) : Decidable (p ≠ one ∧ ∀ b : Six, b ≠ one → b.1 ∣ p.1 → b = p) := inferInstance

/-- cat.examples.atoms, the example. The four divisors are compared one by one. -/
theorem six_atoms (p : Six) :
    (p ≠ one ∧ ∀ b : Six, b ≠ one → b.1 ∣ p.1 → b = p) ↔ p.1 = 2 ∨ p.1 = 3 := by
  revert p
  decide

/-- A finite Boolean algebra is complete and atomic. -/
theorem finite_completeAtomic {A : Type v} [BooleanAlgebra A] [Finite A] : CompleteAtomic A := by
  refine ⟨fun S => ⟨⟨S.toFinite.toFinset.sup id, ?_, ?_⟩, ⟨S.toFinite.toFinset.inf id, ?_, ?_⟩⟩, ?_⟩
  · exact fun a ha => Finset.le_sup (f := id) (S.toFinite.mem_toFinset.mpr ha)
  · exact fun b hb => Finset.sup_le fun a ha => hb (S.toFinite.mem_toFinset.mp ha)
  · exact fun a ha => Finset.inf_le (f := id) (S.toFinite.mem_toFinset.mpr ha)
  · exact fun b hb => Finset.le_inf fun a ha => hb (S.toFinite.mem_toFinset.mp ha)
  · intro x hx
    obtain ⟨p, le, nonzero, least⟩ := (Set.toFinite {y : A | y ≠ ⊥}).exists_le_minimal hx
    exact ⟨p, le, nonzero, fun b hb hp => le_antisymm hp (least hb hp)⟩

/-- cat.examples.atoms, the example. The order is divisibility, the algebra is complete and atomic, the
atoms are `2` and `3`, `2` lies below `2` and `6`, and `3` lies below `3` and `6`. -/
theorem divisors_of_six :
    let _ := six
    (∀ a b : Six, a ≤ b ↔ a.1 ∣ b.1) ∧ (⊥ : Six).1 = 1 ∧ CompleteAtomic Six ∧
    (∀ p : Six, IsAt p ↔ p.1 = 2 ∨ p.1 = 3) ∧
    ∀ a p : Six, (p.1 = 2 → (p ≤ a ↔ a.1 = 2 ∨ a.1 = 6)) ∧ (p.1 = 3 → (p ≤ a ↔ a.1 = 3 ∨ a.1 = 6)) := by
  let _ := six
  refine ⟨fun _ _ => Iff.rfl, rfl, finite_completeAtomic, ?_, ?_⟩
  · exact six_atoms
  · change ∀ a p : Six, (p.1 = 2 → (p.1 ∣ a.1 ↔ a.1 = 2 ∨ a.1 = 6)) ∧
      (p.1 = 3 → (p.1 ∣ a.1 ↔ a.1 = 3 ∨ a.1 = 6))
    decide

end Divisors

end Arche.Lessons.Category.OppositeOfSets
