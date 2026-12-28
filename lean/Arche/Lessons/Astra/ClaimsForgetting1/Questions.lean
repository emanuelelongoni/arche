import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Questions
noncomputable section

open Set
variable {X Y : Type*}

def JoinMap (T : Set Y → Set X) :=
  T ∅ = ∅ ∧ ∀ S U, T (S ∪ U) = T S ∪ T U

lemma singletons {T : Set Y → Set X} (h : JoinMap T) (x : X) {S : Set Y} (hs : S.Finite) :
    x ∈ T S ↔ ∃ y ∈ S, x ∈ T {y} := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp [h.1]
  | @insert a S _ _ ih =>
    rw [show insert a S = {a} ∪ S by rfl,h.2,mem_union,ih]
    simp [or_and_right,exists_or]

def rel (R : Set (X × Y)) : {T : Set Y → Set X // JoinMap T} :=
  ⟨fun S => {x | ∃ y ∈ S, (x,y) ∈ R},by
    constructor
    · simp
    intro S U; ext x
    simp [or_and_right,exists_or]⟩

theorem onlyOr (X Y : Type*) [Finite Y] : Function.Bijective (@rel X Y) := by
  constructor
  · intro R S e
    ext ⟨x,y⟩
    simpa [rel] using Set.ext_iff.mp (congrFun (congrArg Subtype.val e) {y}) x
  rintro ⟨T,h⟩
  refine ⟨{p | p.1 ∈ T {p.2}},Subtype.ext ?_⟩
  funext S
  ext x
  exact (singletons h x (Set.toFinite S)).symm

def BooleanMap (T : Set Y → Set X) :=
  (∀ S U, T (S ∪ U) = T S ∪ T U) ∧ (∀ S U, T (S ∩ U) = T S ∩ T U) ∧
    ∀ S, T Sᶜ = (T S)ᶜ

def pull (f : X → Y) : {T : Set Y → Set X // BooleanMap T} :=
  ⟨Set.preimage f,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem maps (X Y : Type*) [Finite Y] : Function.Bijective (@pull X Y) := by
  constructor
  · intro f g e
    funext x
    have he := Set.ext_iff.mp (congrFun (congrArg Subtype.val e) {g x}) x
    exact he.mpr rfl
  rintro ⟨T,hu,hi,hc⟩
  have top : T univ = univ := by
    have e := hu ∅ (∅ᶜ)
    rw [hc] at e
    simpa using e
  have bot : T ∅ = ∅ := by simpa [top] using hc univ
  have h : JoinMap T := ⟨bot,hu⟩
  have some (x : X) : ∃ y, x ∈ T {y} := by
    simpa using (singletons h x (Set.toFinite univ)).mp (by simp [top])
  choose f hf using some
  refine ⟨f,Subtype.ext ?_⟩
  funext S
  ext x
  change f x ∈ S ↔ x ∈ T S
  rw [singletons h x (Set.toFinite S)]
  refine ⟨fun hx => ⟨_,hx,hf x⟩,?_⟩
  rintro ⟨y,hy,hxy⟩
  by_cases e : f x = y
  · rwa [e]
  have hh : x ∈ T ({f x} ∩ {y}) := by rw [hi]; exact ⟨hf x,hxy⟩
  have dis : ({f x} ∩ {y} : Set Y) = ∅ := Set.disjoint_iff_inter_eq_empty.mp
    (Set.disjoint_singleton.mpr e)
  simp [dis,bot] at hh
end
end Arche.Lessons.Astra.ClaimsForgetting1.Questions
