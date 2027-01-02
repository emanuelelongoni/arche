import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoModels
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Converse
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Structure

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Iso
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup Shared IsoNumbers IsoModels
universe u v
variable {G : Type u} {F : Type v} [Group G] [Group F] [Finite G] [Finite F]

theorem iff_iso {m n k l : ℕ} [NeZero m] [NeZero n] [NeZero k] [NeZero l] {r s : ℤ}
    {a b : G} {c d : F} (v : Valid m n r) (w : Valid k l s)
    (h : Fits m n r a b) (h' : Fits k l s c d) :
    Nonempty (G ≃* F) ↔ m = k ∧ n = l ∧ HEq (zpowers (unitOf v)) (zpowers (unitOf w)) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨der,ca,_⟩ := Converse.basic v h
    obtain ⟨der',cb,_⟩ := Converse.basic w h'
    have eq := Nat.card_congr ((commutator G).equivMapOfInjective e.toMonoidHom e.injective).toEquiv
    rw [map_commutator_of_surjective (f := e.toMonoidHom) e.surjective,ca,cb] at eq
    clear cb
    subst k
    have eq' := Nat.card_congr e.toEquiv
    rw [h.2.2,h'.2.2] at eq'
    have nl := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) eq'
    subst l
    exact ⟨rfl,rfl,heq_of_eq (invariant h h' v w der der' e)⟩
  · rintro ⟨rfl,rfl,he⟩
    obtain ⟨_,e,_⟩ := construct h h' v w (eq_of_heq he)
    exact ⟨e.symm⟩

structure Triple (N : ℕ) where
  m : ℕ
  n : ℕ
  [pm : NeZero m]
  [pn : NeZero n]
  card : m*n = N
  cop : m.Coprime n
  H : Subgroup (ZMod m)ˣ
  cy : IsCyclic H
  dvd : Nat.card H ∣ n
  loc : Local H

attribute [instance] Triple.pm Triple.pn
variable {N : ℕ}

def Represents (T : Triple N) (G : Type*) [Group G] : Prop :=
  ∃ (r : ℤ) (v : Valid T.m T.n r) (a b : G), Fits T.m T.n r a b ∧ zpowers (unitOf v) = T.H

lemma same {T U : Triple N} (h : Represents T G) (k : Represents U F) :
    Nonempty (G ≃* F) ↔ T = U := by
  obtain ⟨r,v,a,b,h,he⟩ := h
  obtain ⟨s,w,c,d,k,ke⟩ := k
  rw [iff_iso v w h k,he,ke]
  constructor
  · cases T; cases U
    simp only
    rintro ⟨rfl,rfl,h⟩
    cases eq_of_heq h
    rfl
  · rintro rfl
    exact ⟨rfl,rfl,HEq.rfl⟩

lemma realize (T : Triple N) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsZGroup G ∧ Nat.card G = N ∧ Represents T G := by
  obtain ⟨u,hu⟩ := T.H.isCyclic_iff_exists_zpowers_eq.mp T.cy
  let r : ℤ := u.val.val
  have er : u.val = r := by simp [r]
  have loc := T.loc
  have dv := T.dvd
  rw [← hu,Nat.card_zpowers] at dv
  rw [← hu] at loc
  have rel : r ^ T.n ≡ 1 [ZMOD (T.m : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_pow,Int.cast_one,← er,← Units.val_pow_eq_pow_val,orderOf_dvd_iff_pow_eq_one.mp dv]
    rfl
  let v : Valid T.m T.n r := ⟨rel,T.cop,(local_iff u er).mp loc⟩
  obtain ⟨G,g,a,b,h⟩ := FreeWordsAndRelations1.Models.direct T.m T.n r rel
  have : Finite G := Finite.of_surjective _ ((iff_forms h.1.1).mp h.1).2
  refine ⟨G,g,inferInstance,(Converse.basic v h.1).2.2.2,h.1.2.2.trans T.card,r,v,a,b,h.1,?_⟩
  exact (congrArg zpowers (show unitOf v = u from Units.ext er.symm)).trans hu

lemma uniqueTriple (cl : Classified G) (card : Nat.card G = N) : ∃! T : Triple N, Represents T G := by
  obtain ⟨m,n,pm,pn,r,a,b,v,h,_⟩ := cl
  have dv : Nat.card (zpowers (unitOf v)) ∣ n := by
    rw [Nat.card_zpowers]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact FreeWordsAndRelations1.Models.residue m n r v.rel
  let T : Triple N := ⟨m,n,h.2.2.symm.trans card,v.cop,zpowers (unitOf v),inferInstance,
    dv,(local_iff (unitOf v) (r := r) rfl).mpr v.free⟩
  have ht : Represents T G := ⟨r,v,a,b,h,rfl⟩
  exact ⟨T,ht,fun U hu => (same hu ht).mp ⟨MulEquiv.refl G⟩⟩

theorem certificate :
    (∀ {G : Type u} {F : Type v} [Group G] [Group F] [Finite G] [Finite F]
      {m n k l : ℕ} [NeZero m] [NeZero n] [NeZero k] [NeZero l] {r s : ℤ}
      {a b : G} {c d : F} (v : Valid m n r) (w : Valid k l s),
      Fits m n r a b → Fits k l s c d →
      (Nonempty (G ≃* F) ↔ m = k ∧ n = l ∧ HEq (zpowers (unitOf v)) (zpowers (unitOf w)))) ∧
    (∀ {m : ℕ} {r : ℤ} (u : (ZMod m)ˣ), u.val = r →
      (Local (zpowers u) ↔ Int.gcd m (r - 1) = 1)) ∧
    (∀ {N : ℕ} (T : Triple N), ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsZGroup G ∧ Nat.card G = N ∧ Represents T G) ∧
    (∀ {N : ℕ} (G : Type u) [Group G] [Finite G] [IsZGroup G], Nat.card G = N →
      ∃! T : Triple N, Represents T G) ∧
    (∀ {N : ℕ} {G : Type u} {F : Type v} [Group G] [Group F] [Finite G] [Finite F]
      {T U : Triple N}, Represents T G → Represents U F → (Nonempty (G ≃* F) ↔ T = U)) := by
  refine ⟨@iff_iso, @local_iff, @realize, ?_, ?_⟩
  · intro N G _ _ _ card
    exact uniqueTriple (Structure.classify G) card
  · intro N G F _ _ _ _ T U ht hu
    exact same ht hu

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Iso
