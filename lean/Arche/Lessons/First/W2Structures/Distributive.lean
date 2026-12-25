import Arche.Lessons.First.W2Structures.Subdirect

/-! # Distributive lattices

A lattice is an algebra with the two symbols `meet` and `join` (`OneClass.latAlg`), so the
definition of a subdirectly irreducible algebra and Birkhoff's theorem from `Subdirect` apply. -/

namespace Arche.Lessons.First.W2Structures.Distributive
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.Subdirect
universe v w x

section
variable {L : Type v} [DistribLattice L]

/-- Step 1. The meet with `a` is a homomorphism, by the distributive law. -/
def meetHom (a : L) : Hom (latAlg L) (latAlg L) where
  toFun := (fun y : L => y ⊓ a : L → L)
  map_op
    | .meet, _ => inf_inf_distrib_right (α := L) _ _ _
    | .join, _ => inf_sup_right (α := L) _ _ _

/-- Step 1. The join with `a` is a homomorphism, by the dual law. -/
def joinHom (a : L) : Hom (latAlg L) (latAlg L) where
  toFun := (fun y : L => y ⊔ a : L → L)
  map_op
    | .meet, _ => sup_inf_right (α := L) _ _ _
    | .join, _ => sup_sup_distrib_right (α := L) _ _ _

/-- Step 2. Together the two maps are injective. -/
lemma together {a y z : L} (h : y ⊓ a = z ⊓ a) (k : y ⊔ a = z ⊔ a) : y = z :=
  calc y = y ⊓ (y ⊔ a) := inf_sup_self.symm
    _ = y ⊓ (z ⊔ a) := by rw [k]
    _ = (y ⊓ z) ⊔ (y ⊓ a) := inf_sup_left _ _ _
    _ = (y ⊓ z) ⊔ (z ⊓ a) := by rw [h]
    _ = z ⊓ (y ⊔ a) := by rw [inf_sup_left, inf_comm y z]
    _ = z ⊓ (z ⊔ a) := by rw [k]
    _ = z := inf_sup_self

/-- Step 3. In an irreducible lattice each element is the greatest or the least one. -/
lemma greatest_or_least (h : Irreducible (latAlg L)) (a : L) : (∀ y, y ≤ a) ∨ ∀ y, a ≤ y := by
  obtain ⟨α, hα, e⟩ := h {ker (meetHom a), ker (joinHom a)} ((eq_eqCong_iff _).mpr fun (y z : L) r =>
    together (a := a) (r (ker (meetHom a)) (Or.inl rfl)) (r (ker (joinHom a)) (Or.inr rfl)))
  rcases hα with rfl | rfl
  · -- the map `y ↦ y ⊓ a` takes the value `a` at `y ⊔ a` and at `a`
    refine Or.inl fun y => sup_eq_right.mp ?_
    refine (ker_eq_iff (meetHom a)).mp e ?_
    change (y ⊔ a) ⊓ a = a ⊓ a
    rw [inf_idem, inf_eq_right]
    exact le_sup_right
  · refine Or.inr fun y => inf_eq_right.mp ?_
    refine (ker_eq_iff (joinHom a)).mp e ?_
    change (y ⊓ a) ⊔ a = a ⊔ a
    rw [sup_idem, sup_eq_right]
    exact inf_le_right

/-- Step 3. -/
lemma card_of_irreducible (h : Irreducible (latAlg L)) : Nat.card L = 2 := by
  have two : ∃ y z : L, y ≠ z := by
    by_contra k
    push Not at k
    exact not_irreducible_of_subsingleton _ k h
  obtain ⟨y, z, ne⟩ := two
  refine Nat.card_eq_two_iff.mpr ⟨y, z, ne, Set.eq_univ_of_forall fun t => ?_⟩
  have key {p q : L} (hp : (∀ r, r ≤ p) ∨ ∀ r, p ≤ r) (hq : (∀ r, r ≤ q) ∨ ∀ r, q ≤ r)
      (ne : p ≠ q) : ((∀ r, r ≤ p) ∧ ∀ r, q ≤ r) ∨ ((∀ r, r ≤ q) ∧ ∀ r, p ≤ r) := by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact (ne (le_antisymm (hq p) (hp q))).elim
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hq, hp⟩
    · exact (ne (le_antisymm (hp q) (hq p))).elim
  -- of the two elements one is the greatest and one the least; so is `t` one of these
  rcases greatest_or_least h t with ht | ht <;>
    rcases key (greatest_or_least h y) (greatest_or_least h z) ne with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (le_antisymm (a t) (ht y))
  · exact Or.inr (le_antisymm (a t) (ht z))
  · exact Or.inr (le_antisymm (ht z) (b t))
  · exact Or.inl (le_antisymm (ht y) (b t))
end

/-- Step 4. An algebra with two elements is subdirectly irreducible. -/
lemma irreducible_of_card {σ : Signature} (A : Alg.{_,v} σ) (h : Nat.card A = 2) :
    Irreducible A := by
  obtain ⟨y, z, ne, all⟩ := Nat.card_eq_two_iff.mp h
  have mem (t : A) : t = y ∨ t = z := by
    have : t ∈ ({y, z} : Set A) := all ▸ Set.mem_univ t
    exact this
  -- the relation that is not equality relates all elements
  refine (irreducible_iff_least A).mpr
    ⟨inter ∅, fun e => ne ((eq_eqCong_iff _).mp e y z fun _ h => h.elim), fun β hβ a b _ => ?_⟩
  have yz : β.rel y z := by
    by_contra k
    refine hβ ((eq_eqCong_iff β).mpr fun c d r => ?_)
    rcases mem c with rfl | rfl <;> rcases mem d with rfl | rfl
    · rfl
    · exact (k r).elim
    · exact (k (β.equiv.symm r)).elim
    · rfl
  rcases mem a with rfl | rfl <;> rcases mem b with rfl | rfl
  · exact β.equiv.refl _
  · exact yz
  · exact β.equiv.symm yz
  · exact β.equiv.refl _

/-! ## Quotients of distributive lattices -/
section
variable {L : Type v} [DistribLattice L] (α : Cong (latAlg L))

lemma proj_inf (y z : L) :
    α.quotient.op .meet ![α.proj y, α.proj z] = α.proj (y ⊓ z : L) := by
  refine Eq.trans ?_ (α.proj.map_op LatSym.meet ![y, z]).symm
  exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

lemma proj_sup (y z : L) :
    α.quotient.op .join ![α.proj y, α.proj z] = α.proj (y ⊔ z : L) := by
  refine Eq.trans ?_ (α.proj.map_op LatSym.join ![y, z]).symm
  exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

/-- Step 5. The laws pass to the classes, so a quotient is a distributive lattice. -/
lemma quotient_distributive :
    ∃ D : DistribLattice α.quotient.carrier, @latAlg α.quotient.carrier D.toLattice = α.quotient := by
  let _ : Min α.quotient.carrier := ⟨fun p q => α.quotient.op .meet ![p, q]⟩
  let _ : Max α.quotient.carrier := ⟨fun p q => α.quotient.op .join ![p, q]⟩
  have inf (y z : L) : α.proj y ⊓ α.proj z = α.proj (y ⊓ z : L) := proj_inf α y z
  have sup (y z : L) : α.proj y ⊔ α.proj z = α.proj (y ⊔ z : L) := proj_sup α y z
  have sur := α.proj_surjective
  let lat : Lattice α.quotient.carrier := Lattice.mk'
    (sur.forall₂.mpr fun (y z : L) =>
      (sup y z).trans ((congrArg α.proj (sup_comm y z)).trans (sup z y).symm))
    (sur.forall₃.mpr fun (y z t : L) => (congrArg (· ⊔ α.proj t) (sup y z)).trans <|
      (sup _ t).trans <| (congrArg α.proj (sup_assoc y z t)).trans <|
      (sup y _).symm.trans (congrArg (α.proj y ⊔ ·) (sup z t).symm))
    (sur.forall₂.mpr fun (y z : L) =>
      (inf y z).trans ((congrArg α.proj (inf_comm y z)).trans (inf z y).symm))
    (sur.forall₃.mpr fun (y z t : L) => (congrArg (· ⊓ α.proj t) (inf y z)).trans <|
      (inf _ t).trans <| (congrArg α.proj (inf_assoc y z t)).trans <|
      (inf y _).symm.trans (congrArg (α.proj y ⊓ ·) (inf z t).symm))
    (sur.forall₂.mpr fun (y z : L) => (congrArg (α.proj y ⊔ ·) (inf y z)).trans <|
      (sup y _).trans (congrArg α.proj (sup_inf_self (a := y) (b := z))))
    (sur.forall₂.mpr fun (y z : L) => (congrArg (α.proj y ⊓ ·) (sup y z)).trans <|
      (inf y _).trans (congrArg α.proj (inf_sup_self (a := y) (b := z))))
  refine ⟨@DistribLattice.ofInfSupLe _ lat (sur.forall₃.mpr fun (y z t : L) => le_of_eq ?_), ?_⟩
  · have e : α.proj y ⊓ (α.proj z ⊔ α.proj t) = α.proj y ⊓ α.proj z ⊔ α.proj y ⊓ α.proj t :=
      (congrArg (α.proj y ⊓ ·) (sup z t)).trans <| (inf y _).trans <|
      (congrArg α.proj (inf_sup_left y z t)).trans <| (sup _ _).symm.trans <|
      congrArg₂ (· ⊔ ·) (inf y z).symm (inf y t).symm
    exact e
  · refine congrArg (Alg.mk α.quotient.carrier) ?_
    funext c a
    cases c
    · change α.quotient.op LatSym.meet ![a (0 : Fin 2), a (1 : Fin 2)] = _
      exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    · change α.quotient.op LatSym.join ![a (0 : Fin 2), a (1 : Fin 2)] = _
      exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
end

/-- Step 5. A lattice with two elements is the chain `0 < 1`. -/
lemma two_chain (Q : Type v) [Lattice Q] (h : Nat.card Q = 2) :
    Isomorphic (latAlg Q) (latAlg (Fin 2)) := by
  classical
  obtain ⟨y, z, ne, all⟩ := Nat.card_eq_two_iff.mp h
  have mem (t : Q) : t = y ∨ t = z := by
    have : t ∈ ({y, z} : Set Q) := all ▸ Set.mem_univ t
    exact this
  -- name the elements so that `b < t`
  obtain ⟨b, t, lt, mem⟩ : ∃ b t : Q, b < t ∧ ∀ q, q = b ∨ q = t := by
    rcases mem (y ⊓ z) with e | e
    · exact ⟨y, z, lt_of_le_of_ne (inf_eq_left.mp e) ne, mem⟩
    · exact ⟨z, y, lt_of_le_of_ne (inf_eq_right.mp e) ne.symm, fun q => (mem q).symm⟩
  let e (q : Q) : Fin 2 := if q = t then 1 else 0
  have et : e t = 1 := ite_eq_left rfl
  have eb : e b = 0 := ite_eq_right lt.ne
  have hi : ∀ p q : Q, e (p ⊓ q) = e p ⊓ e q := by
    intro p q
    rcases mem p with rfl | rfl <;> rcases mem q with rfl | rfl <;>
      simp [inf_of_le_left lt.le, inf_of_le_right lt.le, et, eb]
  have hs : ∀ p q : Q, e (p ⊔ q) = e p ⊔ e q := by
    intro p q
    rcases mem p with rfl | rfl <;> rcases mem q with rfl | rfl <;>
      simp [sup_of_le_left lt.le, sup_of_le_right lt.le, et, eb]
  refine ⟨⟨e, fun | .meet, _ => hi _ _ | .join, _ => hs _ _⟩, ?_, ?_⟩
  · intro p q (r : e p = e q)
    rcases mem p with rfl | rfl <;> rcases mem q with rfl | rfl
    · rfl
    · rw [et, eb] at r; exact absurd r (by decide)
    · rw [et, eb] at r; exact absurd r (by decide)
    · rfl
  · intro (i : Fin 2)
    rcases (Fin.exists_fin_two.mp ⟨i, rfl⟩ : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨b, eb⟩
    · exact ⟨t, et⟩

section
variable (L : Type v) [DistribLattice L]

/-- Step 5. An injective homomorphism `L → {0, 1}^S`. -/
lemma into_cube : ∃ (S : Type v) (f : Hom (latAlg L) (prod fun _ : S => latAlg (Fin 2))),
    Function.Injective f := by
  obtain ⟨S, α, irr, e⟩ := birkhoff (latAlg L)
  have iso (s : S) : Isomorphic (α s).quotient (latAlg (Fin 2)) := by
    obtain ⟨D, hD⟩ := quotient_distributive (α s)
    have h := irr s
    rw [← hD] at h ⊢
    exact two_chain _ (card_of_irreducible h)
  choose g hg using iso
  refine ⟨S, tuple fun s => (g s).comp (α s).proj, fun a b h => ?_⟩
  exact ((representation_of_family α).mpr e).1 (funext fun s => (hg s).1 (congrFun h s))

/-- Step 5. A family of zeros and ones is a subset: minima become intersections, maxima unions. -/
def cubeToSets (S : Type w) : Hom (prod fun _ : S => latAlg (Fin 2)) (latAlg (Set S)) where
  toFun z := {s | z s = (1 : Fin 2)}
  map_op
    | .meet, a => Set.ext fun s =>
        (by decide : ∀ i j : Fin 2, i ⊓ j = 1 ↔ i = 1 ∧ j = 1) (a (0 : Fin 2) s) (a (1 : Fin 2) s)
    | .join, a => Set.ext fun s =>
        (by decide : ∀ i j : Fin 2, i ⊔ j = 1 ↔ i = 1 ∨ j = 1) (a (0 : Fin 2) s) (a (1 : Fin 2) s)

lemma cubeToSets_injective (S : Type w) : Function.Injective (cubeToSets S) := by
  intro y z h
  funext s
  exact (by decide : ∀ i j : Fin 2, (i = 1 ↔ j = 1) → i = j) (y s) (z s) (Set.ext_iff.mp h s)

/-- `alg.structures.distributive.proof`. (a) A distributive lattice is subdirectly irreducible if and
only if it has exactly two elements. (b) A distributive lattice has an injective map into the
subsets of a set that sends meets to intersections and joins to unions. -/
theorem distributive :
    (Irreducible (latAlg L) ↔ Nat.card L = 2) ∧
    ∃ (S : Type v) (f : L → Set S), Function.Injective f ∧
      (∀ y z, f (y ⊓ z) = f y ∩ f z) ∧ ∀ y z, f (y ⊔ z) = f y ∪ f z := by
  refine ⟨⟨card_of_irreducible, irreducible_of_card (latAlg L)⟩, ?_⟩
  obtain ⟨S, f, hf⟩ := into_cube L
  let g := (cubeToSets S).comp f
  exact ⟨S, g, (cubeToSets_injective S).comp hf, fun y z => g.map_op .meet ![y, z],
    fun y z => g.map_op .join ![y, z]⟩

/-- The remarks in `alg.structures.distributive.proof`: an identity that holds for the subsets of
every set, or only in the lattice `{0, 1}`, holds in every distributive lattice. -/
theorem identities {X : Type x} (t t' : Term latSig X) :
    ((∀ S : Type v, Holds (latAlg (Set S)) t t') → Holds (latAlg L) t t') ∧
    (Holds (latAlg (Fin 2)) t t' → Holds (latAlg L) t t') := by
  obtain ⟨S, f, hf⟩ := into_cube L
  constructor
  · intro h a
    refine hf (cubeToSets_injective S ?_)
    have := h S fun y => cubeToSets S (f (a y))
    rwa [← (cubeToSets S).map_value, ← (cubeToSets S).map_value, ← f.map_value, ← f.map_value] at this
  · intro h a
    refine hf (funext fun s => ?_)
    have := h fun y => f (a y) s
    have e (u : Term latSig X) : f (value a u) s = value (fun y => f (a y) s) u :=
      ((projection (fun _ : S => latAlg (Fin 2)) s).comp f).map_value a u
    rw [e, e, this]
end

end Arche.Lessons.First.W2Structures.Distributive
