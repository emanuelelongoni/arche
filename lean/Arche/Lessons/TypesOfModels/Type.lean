import Arche.Lessons.TypesOfModels.Realising
import Arche.Lessons.TruthInStructures.Stone
import Mathlib.Order.BooleanSubalgebra

/-! `logic.types.type.proof`: types, their space, and extensions that realise them. -/

namespace Arche.Lessons.TypesOfModels.Type
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared
open Arche.Lessons.TruthInStructures
universe u v w w'
variable {L : FirstOrder.Language.{u,v}} (T : L.Theory) (n : ℕ)

/-- The basic set `[φ]` of the space of types. -/
def box (φ : L.Formula (Fin n)) : Set (Sn T n) := {p | φ ∈ forms p}

/-- All tuples in all models of `T`. -/
abbrev Tuples := Σ M : Theory.ModelType.{u,v,max u v} T, Fin n → M

/-- The elements for which a formula is true. Two formulas are equivalent when these agree. -/
def truth (φ : L.Formula (Fin n)) : Set (Tuples T n) := {a | φ.Realize a.2}

/-- The Boolean algebra of the classes of equivalent formulas. -/
def classes : BooleanSubalgebra (Set (Tuples T n)) where
  carrier := Set.range (truth T n)
  supClosed' := by
    rintro _ ⟨φ,rfl⟩ _ ⟨ψ,rfl⟩
    exact ⟨φ ⊔ ψ, by ext a; exact Formula.realize_sup⟩
  infClosed' := by
    rintro _ ⟨φ,rfl⟩ _ ⟨ψ,rfl⟩
    exact ⟨φ ⊓ ψ, by ext a; exact Formula.realize_inf⟩
  bot_mem' := ⟨⊥, by ext a; exact Iff.rfl⟩
  compl_mem' := by
    rintro _ ⟨φ,rfl⟩
    exact ⟨φ.not, by ext a; exact Formula.realize_not⟩

/-- The class of a formula. -/
def cls (φ : L.Formula (Fin n)) : classes T n := ⟨truth T n φ,φ,rfl⟩

lemma cls_surjective : Function.Surjective (cls T n) := by
  rintro ⟨_,φ,rfl⟩; exact ⟨φ,rfl⟩

lemma classes_nontrivial (sat : T.IsSatisfiable) : Nontrivial (classes T n) := by
  obtain ⟨M⟩ := sat
  refine ⟨⊥,⊤,fun h => ?_⟩
  have := congrArg Subtype.val h
  exact (Set.ext_iff.mp this ⟨M,fun _ => Classical.arbitrary M⟩).mpr trivial

/-- A complete type gives an ultrafilter of the algebra. -/
noncomputable def toPoint (p : Sn T n) : Stone.Point (classes T n) := by
  refine ⟨{b | ∃ φ ∈ forms p, cls T n φ = b}, ?_⟩
  -- the type is that of some tuple, so membership is truth for that tuple
  obtain ⟨M,a,h⟩ := exists_tuple p
  have mem (b : classes T n) : (∃ φ ∈ forms p, cls T n φ = b) ↔ (⟨M,a⟩ : Tuples T n) ∈ b.val := by
    constructor
    · rintro ⟨φ,hφ,rfl⟩; rw [h] at hφ; exact hφ
    · intro m
      obtain ⟨φ,rfl⟩ := cls_surjective T n b
      exact ⟨φ, by rw [h]; exact m, rfl⟩
  refine ⟨⟨(mem _).mpr trivial, fun m => (mem _).mp m, fun x y => ?_, fun x l => ?_⟩, fun b => ?_⟩
  · exact (mem _).mpr ⟨(mem _).mp x,(mem _).mp y⟩
  · exact (mem _).mpr (l ((mem _).mp x))
  · exact (em ((⟨M,a⟩ : Tuples T n) ∈ b.val)).imp (mem _).mpr (mem _).mpr

lemma toPoint_mem (p : Sn T n) (φ : L.Formula (Fin n)) :
    cls T n φ ∈ (toPoint T n p).val ↔ φ ∈ forms p := by
  refine ⟨fun ⟨ψ,hψ,e⟩ => ?_, fun h => ⟨φ,h,rfl⟩⟩
  obtain ⟨M,a,h⟩ := exists_tuple p
  rw [h] at hψ ⊢
  exact (Set.ext_iff.mp (congrArg Subtype.val e) ⟨M,a⟩).mp hψ

/-- The formulas in an ultrafilter are consistent with `T`, by part (a). -/
lemma toPoint_bijective : Function.Bijective (toPoint T n) := by
  classical
  constructor
  · intro p q h
    apply forms_injective
    ext φ
    rw [← toPoint_mem, h, toPoint_mem]
  · intro F
    let X : Set (L.Formula (Fin n)) := {φ | cls T n φ ∈ F.val}
    have fin (s : Finset (L.Formula (Fin n))) (hs : (s : Set _) ⊆ X) :
        ∃ b ∈ F.val, ∀ a ∈ b.val, ∀ φ ∈ s, φ.Realize a.2 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨⊤,F.property.one,by simp⟩
      | insert ψ s _ ih =>
        obtain ⟨b,hb,all⟩ := ih fun φ h => hs (Finset.mem_insert_of_mem h)
        refine ⟨b ⊓ cls T n ψ,F.property.meet hb (hs (Finset.mem_insert_self _ _)),?_⟩
        rintro a ⟨l,r⟩ φ hφ
        rcases Finset.mem_insert.mp hφ with rfl|h
        · exact r
        · exact all a l φ h
    have type : IsType T X := Realising.ofFinite fun s hs => by
      obtain ⟨b,hb,all⟩ := fin s hs
      have ne : b.val.Nonempty := by
        by_contra e
        have : b = ⊥ := Subtype.ext (Set.not_nonempty_iff_eq_empty.mp e)
        exact F.property.zero (this ▸ hb)
      obtain ⟨⟨M,a⟩,ha⟩ := ne
      exact ⟨M,a,all ⟨M,a⟩ ha⟩
    have complete : IsComplete T X := ⟨type,fun φ => F.property.either (cls T n φ)⟩
    obtain ⟨P,hP⟩ := isComplete_iff.mp complete
    refine ⟨P,Subtype.ext (Set.ext fun b => ?_)⟩
    obtain ⟨φ,rfl⟩ := cls_surjective T n b
    rw [toPoint_mem, hP]; rfl

/-- The open sets of the space of types are the unions of the sets `[φ]`. -/
lemma isOpen_iff (U : Set (Sn T n)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ φ, p ∈ box T n φ ∧ box T n φ ⊆ U := by
  rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff]
  constructor
  · intro h p hp
    obtain ⟨_,⟨σ,rfl⟩,m,s⟩ := h p hp
    refine ⟨Formula.equivSentence.symm σ,?_⟩
    have : box T n (Formula.equivSentence.symm σ) = T.typesWith σ := by
      ext q; simp [box, forms]
    rw [this]; exact ⟨m,s⟩
  · intro h p hp
    obtain ⟨φ,m,s⟩ := h p hp
    exact ⟨_,⟨Formula.equivSentence φ,rfl⟩,m,s⟩

lemma isOpen_iff_union (U : Set (Sn T n)) :
    IsOpen U ↔ ∃ S : Set (L.Formula (Fin n)), U = ⋃ φ ∈ S, box T n φ := by
  rw [isOpen_iff]
  constructor
  · intro h
    refine ⟨{φ | box T n φ ⊆ U}, Set.Subset.antisymm (fun p hp => ?_)
      (Set.iUnion₂_subset fun _ s => s)⟩
    obtain ⟨φ,m,s⟩ := h p hp
    exact Set.mem_iUnion₂.mpr ⟨φ,s,m⟩
  · rintro ⟨S,rfl⟩ p hp
    obtain ⟨φ,s,m⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨φ,m,Set.subset_iUnion₂ (s := fun φ (_ : φ ∈ S) => box T n φ) φ s⟩

lemma preimage_basic (φ : L.Formula (Fin n)) :
    toPoint T n ⁻¹' Stone.basic (cls T n φ) = box T n φ := by
  ext p; exact toPoint_mem T n p φ

/-- logic.types.type.proof, step 2: `S_n(T)` is the Stone space of the algebra of formulas. -/
noncomputable def stone : Sn T n ≃ₜ Stone.Point (classes T n) := by
  refine (_root_.Equiv.ofBijective _ (toPoint_bijective T n)).toHomeomorph fun V => ?_
  change IsOpen (toPoint T n ⁻¹' V) ↔ IsOpen V
  rw [isOpen_iff]
  change _ ↔ ∀ x ∈ V, ∃ b, x ∈ Stone.basic b ∧ Stone.basic b ⊆ V
  have sub (φ) : box T n φ ⊆ toPoint T n ⁻¹' V ↔ Stone.basic (cls T n φ) ⊆ V := by
    rw [← preimage_basic, Set.preimage_subset_preimage_iff (by
      rw [(toPoint_bijective T n).2.range_eq]; exact Set.subset_univ _)]
  constructor
  · intro h x hx
    obtain ⟨p,rfl⟩ := (toPoint_bijective T n).2 x
    obtain ⟨φ,m,s⟩ := h p hx
    exact ⟨_,(toPoint_mem T n p φ).mpr m,(sub φ).mp s⟩
  · intro h p hp
    obtain ⟨b,m,s⟩ := h _ hp
    obtain ⟨φ,rfl⟩ := cls_surjective T n b
    exact ⟨φ,(toPoint_mem T n p φ).mp m,(sub φ).mpr s⟩

/-- logic.types.type (b). -/
theorem space (sat : T.IsSatisfiable) : CompactSpace (Sn T n) ∧ T2Space (Sn T n) ∧
    ∀ C : Set (Sn T n), IsClopen C ↔ ∃ φ, box T n φ = C := by
  let := classes_nontrivial T n sat
  obtain ⟨compact,haus,_,clopens,_⟩ := Stone.stone (classes T n)
  refine ⟨(stone T n).symm.compactSpace,(stone T n).symm.t2Space,fun C => ?_⟩
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (clopens _).mp (h.preimage (stone T n).symm.continuous)
    obtain ⟨φ,rfl⟩ := cls_surjective T n b
    refine ⟨φ,?_⟩
    rw [← preimage_basic, hb]
    ext p
    exact iff_of_eq (congrArg (· ∈ C) ((stone T n).symm_apply_apply p))
  · rintro ⟨φ,rfl⟩
    rw [← preimage_basic]
    exact ((clopens _).mpr ⟨_,rfl⟩).preimage (stone T n).continuous

/-- logic.types.type.proof. The type of a tuple is complete; then parts (a), (b) and (c). -/
theorem certificate (sat : T.IsSatisfiable) :
    (∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (a : Fin n → M), IsComplete T (tp L a)) ∧
    (∀ p : Set (L.Formula (Fin n)), (∀ s : Finset (L.Formula (Fin n)),
      (s : Set (L.Formula (Fin n))) ⊆ p → IsType T (s : Set (L.Formula (Fin n)))) → IsType T p) ∧
    ((∀ p : Set (L.Formula (Fin n)), IsComplete T p ↔ ∃ P : Sn T n, forms P = p) ∧
      Function.Injective (forms : Sn T n → _) ∧
      (∀ U : Set (Sn T n), IsOpen U ↔ ∃ S : Set (L.Formula (Fin n)), U = ⋃ φ ∈ S, box T n φ) ∧
      CompactSpace (Sn T n) ∧ T2Space (Sn T n) ∧
      ∀ C : Set (Sn T n), IsClopen C ↔ ∃ φ, box T n φ = C) ∧
    (∀ (M : Type w) [L.Structure M] [Nonempty M],
      ∃ (N : Type max u v w) (_ : L.Structure N) (f : M ↪ₑ[L] N),
        ∀ (A : Set M) (k : ℕ) (p : Set (L[[A]].Formula (Fin k))),
          IsType (theoryOver L A) p → RealisedAlong f p) :=
  ⟨fun _ _ _ _ a => isComplete_tp a, fun _ => Realising.ofFinite,
    ⟨fun _ => isComplete_iff,forms_injective,isOpen_iff_union T n,space T n sat⟩,
    fun M _ _ => Realising.extension L M⟩

end Arche.Lessons.TypesOfModels.Type
