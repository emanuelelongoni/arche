import Arche.Lessons.LowDegree.BaerSum

namespace Arche.Lessons.Astra.ExtensionsFactorSets1.Factor
open Arche.Sections Arche.Lessons.LowDegree.BaerSum
noncomputable section
universe u v w w'
variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A]
  {G : Type w} {G' : Type w'} [Group G] [Group G']
  {S : GroupExtension (Multiplicative A) G Q}
  {T : GroupExtension (Multiplicative A) G' Q}

/-- Transport the induced action before identifying the two coefficient modules. -/
theorem sameAction (e : S.Equiv T) (s : S.Section) (t : T.Section) (x : Q) (a : A) :
    act s x a = act t x a := by
  apply inj (S := T)
  have he (b : A) : e (inc S b) = inc T b := e.map_inl _
  have hx : T.rightHom (e (s x)) = x := (e.rightHom_map _).trans (s.rightHom_section x)
  rw [← he,show inc S (act s x a) = s x * inc S a * (s x)⁻¹ from
    lift s (s.rightHom_section x) a,map_mul,map_mul,map_inv,he]
  exact (lift t hx a).symm

variable [DistribMulAction Q A]

theorem sections [Acts S] (s : S.Section) (hs : s 1 = 1) :
    (∀ x y, ∃! a : A, inc S a = s x * s y * (s (x*y))⁻¹) ∧
    (∀ x y, inc S (factor s x y) = s x * s y * (s (x*y))⁻¹) ∧
    factor s ∈ Z2 Q A ∧
    (∀ t : S.Section, t 1 = 1 → ∃! c : Q → A, c 1 = 0 ∧
      (∀ x, t x = inc S (c x) * s x) ∧
      ∀ x y, factor t x y = factor s x y + (c x + x • c y - c (x*y))) ∧
    (∀ c : Q → A, c 1 = 0 → ∃ t : S.Section, t 1 = 1 ∧
      (∀ x, t x = inc S (c x) * s x) ∧
      ∀ x y, factor t x y = factor s x y + (c x + x • c y - c (x*y))) ∧
    cls S = QuotientAddGroup.mk (cocyc s hs) := by
  refine ⟨fun x y => (cocycle s hs x y 1).1,entry s,(cocyc s hs).property,
    ?_,?_,anySection s hs⟩
  · intro t ht
    simpa only [act_eq] using Arche.Sections.change s t hs ht
  · intro c hc
    obtain ⟨t,ht,he⟩ := make s hs c hc
    refine ⟨t,ht,he,?_⟩
    simpa only [act_eq] using expand s t c he

theorem transport [Acts S] (e : S.Equiv T) :
    ∃ _ : Acts T, cls S = cls T := by
  obtain ⟨s,_⟩ := normalised S
  let t : T.Section := ⟨fun x => e (s x), fun x => by simp⟩
  have ht : Acts T := by
    constructor
    intro g a
    have h : act t (T.rightHom g) a = T.rightHom g • a :=
      (sameAction e s t _ _).symm.trans (act_eq s _ _)
    rw [← h]
    exact (lift t rfl a).symm
  exact ⟨ht,invariant e⟩

theorem classify [Acts S] [Acts T] :
    Nonempty (S.Equiv T) ↔ cls S = cls T :=
  ⟨fun ⟨e⟩ => invariant e,equivalent⟩

structure Extension (Q : Type u) (A : Type v) [Group Q] [AddCommGroup A]
    [DistribMulAction Q A] where
  mid : Type max u v
  [grp : Group mid]
  seq : GroupExtension (Multiplicative A) mid Q
  [action : Acts seq]

attribute [instance] Extension.grp Extension.action

def relation (Q : Type u) (A : Type v) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :
    Setoid (Extension Q A) where
  r X Y := Nonempty (X.seq.Equiv Y.seq)
  iseqv := ⟨fun _ => classify.mpr rfl, fun h => classify.mpr (classify.mp h).symm,
    fun h k => classify.mpr ((classify.mp h).trans (classify.mp k))⟩

def induced : Quotient (relation Q A) → H2 Q A :=
  Quotient.lift (fun X => cls X.seq) fun _ _ h => classify.mp h

theorem bijection (Q : Type u) (A : Type v) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :
    Function.Bijective (induced (Q := Q) (A := A)) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ X =>
      induction y using Quotient.inductionOn with
      | _ Y =>
        intro h
        exact Quotient.sound ((classify (S := X.seq) (T := Y.seq)).mpr h)
  · intro c
    obtain ⟨M,mg,U,hu,h⟩ := realised c
    exact ⟨Quotient.mk _ ({ mid := M, grp := mg, seq := U, action := hu } : Extension Q A),h⟩

theorem certificate :
    (type_of% (@sections)) ∧ (type_of% (@sameAction)) ∧ (type_of% (@transport)) ∧
    (type_of% (@classify)) ∧ (type_of% (@bijection)) :=
  ⟨@sections,@sameAction,@transport,@classify,@bijection⟩
end
end Arche.Lessons.Astra.ExtensionsFactorSets1.Factor
