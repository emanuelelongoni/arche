import Arche.Lessons.Species.Operations

/-!
The rules for sums and products of species, up to isomorphism: the classes of species form a
commutative semiring. Used in the ring of virtual species.
-/

namespace Arche.Lessons.Species.SumProduct
open Shared Shared.Joyal

variable {F G H K : Joyal} {U V : Type} [Finite U] [Finite V]

/-- Sums respect isomorphism. -/
def addCongr (e : Iso F G) (f : Iso H K) : Iso (add F H) (add G K) :=
  ⟨fun U _ => Equiv.sumCongr (e.app U) (f.app U), by
    rintro U V _ _ σ (a | a)
    · exact congrArg Sum.inl (e.nat σ a)
    · exact congrArg Sum.inr (f.nat σ a)⟩

/-- Products respect isomorphism. -/
def mulCongr (e : Iso F G) (f : Iso H K) : Iso (mul F H) (mul G K) :=
  ⟨fun U _ => Equiv.sigmaCongrRight fun A => Equiv.prodCongr (e.app A) (f.app (Aᶜ : Set U)), by
    rintro U V _ _ σ ⟨A, a, b⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (e.nat _ a) (f.nat _ b)))⟩

def addComm (F G : Joyal) : Iso (add F G) (add G F) :=
  ⟨fun _ _ => Equiv.sumComm _ _, by rintro U V _ _ σ (a | a) <;> rfl⟩

def addAssoc (F G H : Joyal) : Iso (add (add F G) H) (add F (add G H)) :=
  ⟨fun _ _ => Equiv.sumAssoc _ _ _, by rintro U V _ _ σ ((a | a) | a) <;> rfl⟩

def zeroAdd (F : Joyal) : Iso (add zero F) F :=
  ⟨fun _ _ => Equiv.emptySum Empty _, by rintro U V _ _ σ (a | a); exacts [a.elim, rfl]⟩

/-- `F · 0` has no structures. -/
def zeroMul (F : Joyal) : Iso (mul zero F) zero :=
  ⟨fun _ _ => ⟨fun s => s.2.1, fun a => a.elim, fun s => s.2.1.elim, fun a => a.elim⟩,
    fun _ s => s.2.1.elim⟩

/-- The product distributes over the sum. -/
def addMul (F G H : Joyal) : Iso (mul (add F G) H) (add (mul F H) (mul G H)) :=
  ⟨fun U _ => ⟨fun s => s.2.1.elim (fun a => .inl ⟨s.1, a, s.2.2⟩) (fun a => .inr ⟨s.1, a, s.2.2⟩),
      Sum.elim (fun s => ⟨s.1, .inl s.2.1, s.2.2⟩) (fun s => ⟨s.1, .inr s.2.1, s.2.2⟩),
      by rintro ⟨A, a | a, b⟩ <;> rfl, by rintro (⟨A, a, b⟩ | ⟨A, a, b⟩) <;> rfl⟩,
    by rintro U V _ _ σ ⟨A, a | a, b⟩ <;> rfl⟩

/-- Exchange the two parts of the decomposition. -/
def swap (s : (mul F G).Str U) : (mul G F).Str U :=
  ⟨s.1ᶜ, s.2.2, F.map (castSet (compl_compl s.1).symm) s.2.1⟩

lemma swap_swap (s : (mul F G).Str U) : swap (swap s) = s :=
  mul_ext (compl_compl s.1) (F.map_map_self (fun _ => rfl) _) (G.map_map_self (fun _ => rfl) _)

def mulComm (F G : Joyal) : Iso (mul F G) (mul G F) :=
  ⟨fun _ _ => ⟨swap, swap, swap_swap, swap_swap⟩, fun σ s => by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    refine F.map_square (fun x => ?_) s.2.1
    rfl⟩

/-- The complement of the empty part is everything. -/
def complEmpty {A : Set U} (h : IsEmpty A) : (Aᶜ : Set U) ≃ U :=
  ⟨Subtype.val, fun x => ⟨x, fun hx => h.elim ⟨x, hx⟩⟩, fun _ => rfl, fun _ => rfl⟩

def oneMul (F : Joyal) : Iso (mul one F) F :=
  ⟨fun U _ => ⟨fun s => F.map (complEmpty s.2.1.1) s.2.2,
      fun a => ⟨∅, ⟨⟨fun x => x.2⟩⟩, F.map (complEmpty ⟨fun x => x.2⟩).symm a⟩,
      fun s => mul_ext (Set.isEmpty_coe_sort.mp s.2.1.1).symm rfl (F.map_three (fun _ => rfl) _),
      fun a => F.map_map_symm _ a⟩,
    fun σ s => by
      refine F.map_square (fun x => ?_) s.2.2
      rfl⟩

/-- From `(A = B ⊔ C, D)` to `(B, C ⊔ D)`. -/
def assocTo (s : (mul (mul F G) H).Str U) : (mul F (mul G H)).Str U :=
  ⟨{x | ∃ h : x ∈ s.1, ⟨x, h⟩ ∈ s.2.1.1},
    F.map ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x, x.2.choose⟩, x.2.choose_spec⟩,
      fun _ => rfl, fun _ => rfl⟩ s.2.1.2.1,
    ⟨{x | x.1 ∈ s.1},
      G.map ⟨fun x => ⟨⟨x.1.1, fun h => x.2 h.choose_spec⟩, x.1.2⟩,
        fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 ⟨x.2, h⟩⟩, fun _ => rfl, fun _ => rfl⟩ s.2.1.2.2,
      H.map ⟨fun x => ⟨⟨x.1, fun h => x.2 h.choose⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩ s.2.2⟩⟩

/-- From `(B, C ⊔ D)` to `(A = B ⊔ C, D)`. -/
def assocFrom (s : (mul F (mul G H)).Str U) : (mul (mul F G) H).Str U :=
  ⟨{x | ∀ h : x ∉ s.1, ⟨x, h⟩ ∈ s.2.2.1},
    ⟨{x | x.1 ∈ s.1},
      F.map ⟨fun x => ⟨⟨x.1, fun h => (h x.2).elim⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩ s.2.1,
      G.map ⟨fun x => ⟨⟨x.1.1, fun _ => x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2 x.2⟩,
        fun _ => rfl, fun _ => rfl⟩ s.2.2.2.1⟩,
    H.map ⟨fun x => ⟨x.1.1, fun h => x.2 (h x.1.2)⟩,
      fun x => ⟨⟨x.1, fun h => x.2 fun h' => (h' h).elim⟩, fun h => x.2 fun _ => h⟩,
        fun _ => rfl, fun _ => rfl⟩ s.2.2.2.2⟩

lemma assoc_left (s : (mul (mul F G) H).Str U) : assocFrom (assocTo s) = s := by
  have h : (assocFrom (assocTo s)).1 = s.1 := by
    ext x
    constructor
    · intro h
      by_contra hx
      exact hx (h fun h => hx h.choose)
    · intro hx _; exact hx
  refine mul_ext h (mul_ext ?_ ?_ ?_) ?_
  · ext x
    exact ⟨fun h => h.choose_spec, fun h => ⟨x.2, h⟩⟩
  · exact F.map_four (fun _ => rfl) _
  · exact G.map_four (fun _ => rfl) _
  · exact H.map_three (fun _ => rfl) _

lemma assoc_right (s : (mul F (mul G H)).Str U) : assocTo (assocFrom s) = s := by
  have h : (assocTo (assocFrom s)).1 = s.1 := by
    ext x
    exact ⟨fun h => h.choose_spec, fun h => ⟨fun h' => (h' h).elim, h⟩⟩
  refine mul_ext h ?_ (mul_ext ?_ ?_ ?_)
  · exact F.map_three (fun _ => rfl) _
  · ext x
    exact ⟨fun h => h x.2, fun h _ => h⟩
  · exact G.map_four (fun _ => rfl) _
  · exact H.map_four (fun _ => rfl) _

def mulAssoc (F G H : Joyal) : Iso (mul (mul F G) H) (mul F (mul G H)) :=
  ⟨fun _ _ => ⟨assocTo, assocFrom, assoc_left, assoc_right⟩, fun σ s => by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))))
    · refine F.map_square (fun x => ?_) s.2.1.2.1
      rfl
    · refine G.map_square (fun x => ?_) s.2.1.2.2
      rfl
    · refine H.map_square (fun x => ?_) s.2.2
      rfl⟩

/-! ### The semiring of classes -/

instance isoSetoid : Setoid Joyal :=
  ⟨fun F G => Nonempty (Iso F G), fun F => ⟨.refl F⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Species up to isomorphism. -/
def Class : Type 1 := Quotient isoSetoid

/-- The class of a species. -/
def cls (F : Joyal) : Class := Quotient.mk _ F

lemma cls_eq : cls F = cls G ↔ Nonempty (Iso F G) := Quotient.eq (r := isoSetoid)

instance : Zero Class := ⟨cls zero⟩
instance : One Class := ⟨cls one⟩
instance : Add Class := ⟨Quotient.map₂ add fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨addCongr e f⟩⟩

instance : CommSemiring Class where
  mul := Quotient.map₂ mul fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨mulCongr e f⟩
  nsmul := nsmulRec
  add_assoc := by rintro ⟨F⟩ ⟨G⟩ ⟨H⟩; exact Quotient.sound ⟨addAssoc F G H⟩
  add_comm := by rintro ⟨F⟩ ⟨G⟩; exact Quotient.sound ⟨addComm F G⟩
  zero_add := by rintro ⟨F⟩; exact Quotient.sound ⟨zeroAdd F⟩
  add_zero := by rintro ⟨F⟩; exact Quotient.sound ⟨(addComm F zero).trans (zeroAdd F)⟩
  mul_assoc := by rintro ⟨F⟩ ⟨G⟩ ⟨H⟩; exact Quotient.sound ⟨mulAssoc F G H⟩
  mul_comm := by rintro ⟨F⟩ ⟨G⟩; exact Quotient.sound ⟨mulComm F G⟩
  one_mul := by rintro ⟨F⟩; exact Quotient.sound ⟨oneMul F⟩
  mul_one := by rintro ⟨F⟩; exact Quotient.sound ⟨(mulComm F one).trans (oneMul F)⟩
  zero_mul := by rintro ⟨F⟩; exact Quotient.sound ⟨zeroMul F⟩
  mul_zero := by rintro ⟨F⟩; exact Quotient.sound ⟨(mulComm F zero).trans (zeroMul F)⟩
  right_distrib := by rintro ⟨F⟩ ⟨G⟩ ⟨H⟩; exact Quotient.sound ⟨addMul F G H⟩
  left_distrib := by
    rintro ⟨F⟩ ⟨G⟩ ⟨H⟩
    exact Quotient.sound ⟨((mulComm F _).trans (addMul G H F)).trans
      (addCongr (mulComm G F) (mulComm H F))⟩

lemma cls_add (F G : Joyal) : cls (add F G) = cls F + cls G := rfl
lemma cls_mul (F G : Joyal) : cls (mul F G) = cls F * cls G := rfl
lemma cls_one : cls one = 1 := rfl
lemma cls_zero : cls zero = 0 := rfl

end Arche.Lessons.Species.SumProduct
