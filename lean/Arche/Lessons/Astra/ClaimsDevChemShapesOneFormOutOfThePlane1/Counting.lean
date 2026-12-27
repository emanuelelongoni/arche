import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Counting
open Equiv
abbrev I := Fin 4
abbrev P := Perm I

def act (k : I) (m : Bool) (i : I) := k + if m then -i else i
def proper (p q : P) := ∃ k, ∀ i, p i = q (act k false i)
def mirrored (p q : P) := ∃ k, ∀ i, p i = q (act k true i)

def perm (k : I) (m : Bool) : P where
  toFun := act k m
  invFun := act (if m then k else -k) m
  left_inv := by revert k m; unfold Function.LeftInverse; decide
  right_inv := by revert k m; unfold Function.RightInverse Function.LeftInverse; decide

lemma unique : ∀ k l m n, perm k m = perm l n → k = l ∧ m = n := by
  have h : ∀ k l m n, (∀ i, act k m i = act l n i) → k = l ∧ m = n := by decide
  exact fun k l m n e => h k l m n (fun i => DFunLike.congr_fun e i)

def G (flip : Bool) : Subgroup P where
  carrier := {p | ∃ k m, (m = false ∨ flip = true) ∧ p = perm k m}
  one_mem' := ⟨0,false,Or.inl rfl,by ext i; simp [perm,act]⟩
  mul_mem' := by
    rintro _ _ ⟨k,m,hm,rfl⟩ ⟨l,n,hn,rfl⟩
    refine ⟨act k m l,xor m n,?_,?_⟩
    · cases m <;> cases n <;> simp_all
    apply Equiv.ext; intro i
    change act k m (act l n i) = act (act k m l) (xor m n) i
    cases m <;> cases n <;> simp [act] <;> abel
  inv_mem' := by
    rintro _ ⟨k,m,hm,rfl⟩
    exact ⟨if m then k else -k,m,hm,by ext; rfl⟩

abbrev T := G false
abbrev S := G true

lemma sizes : Nat.card T = 4 ∧ Nat.card S = 8 := by
  let a : I → T := fun k => ⟨perm k false,k,false,Or.inl rfl,rfl⟩
  let b : I × Bool → S := fun x => ⟨perm x.1 x.2,x.1,x.2,Or.inr rfl,rfl⟩
  have ha : Function.Bijective a := by
    refine ⟨fun _ _ e => (unique _ _ _ _ (congrArg Subtype.val e)).1,?_⟩
    rintro ⟨p,k,m,h,rfl⟩
    have : m = false := h.resolve_right (by decide)
    subst m
    exact ⟨k,rfl⟩
  have hb : Function.Bijective b := by
    constructor
    · rintro ⟨k,m⟩ ⟨l,n⟩ e
      obtain ⟨rfl,rfl⟩ := unique k l m n (congrArg Subtype.val e)
      rfl
    · rintro ⟨p,k,m,_,rfl⟩
      exact ⟨(k,m),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective a ha),← Nat.card_congr (Equiv.ofBijective b hb)]
  simp [I]

def Claim : Prop :=
  Nat.card T = 4 ∧ Nat.card S = 8 ∧
  Nat.card (P ⧸ T) = 6 ∧ Nat.card (P ⧸ S) = 3 ∧
  (∀ p q : P, proper p q ↔ (q : P ⧸ T) = p) ∧
  (∀ p q : P, mirrored p q ↔ (q : P ⧸ S) = p ∧ (q : P ⧸ T) ≠ p) ∧
  (∀ p : P, ∃ q, mirrored p q) ∧
  (∀ p q r : P, mirrored p q → mirrored p r → proper q r)

lemma count : Claim := by
  have h (p q : P) (k : I) (m : Bool) :
      (∀ i, p i = q (act k m i)) ↔ q⁻¹ * p = perm k m := by
    rw [inv_mul_eq_iff_eq_mul]
    exact ⟨fun e => Equiv.ext e,fun e i => DFunLike.congr_fun e i⟩
  have ht (p q : P) : proper p q ↔ (q : P ⧸ T) = p := by
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨k,e⟩
      exact ⟨k,false,Or.inl rfl,(h _ _ _ _).mp e⟩
    · rintro ⟨k,m,g,e⟩
      have : m = false := g.resolve_right (by decide)
      subst m
      exact ⟨k,(h _ _ _ _).mpr e⟩
  have all : Nat.card P = 24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    rfl
  obtain ⟨t,s⟩ := sizes
  have a := T.card_eq_card_quotient_mul_card_subgroup
  have b := S.card_eq_card_quotient_mul_card_subgroup
  rw [all,t] at a
  rw [all,s] at b
  refine ⟨t,s,by omega,by omega,ht,?_,?_,?_⟩
  · intro p q
    rw [ne_eq,← ht p q,QuotientGroup.eq]
    constructor
    · rintro ⟨k,e⟩
      refine ⟨⟨k,true,Or.inr rfl,(h _ _ _ _).mp e⟩,?_⟩
      rintro ⟨l,g⟩
      exact (by decide : true ≠ false) (unique k l true false
        (((h _ _ _ _).mp e).symm.trans ((h _ _ _ _).mp g))).2
    · rintro ⟨⟨k,m,_,e⟩,g⟩
      cases m
      · exact (g ⟨k,(h _ _ _ _).mpr e⟩).elim
      exact ⟨k,(h _ _ _ _).mpr e⟩
  · intro p
    refine ⟨p * (perm 0 true)⁻¹,0,(h _ _ _ _).mpr ?_⟩
    simp
  · rintro p q r ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨l-k,fun i => ?_⟩
    have e := (hk (k-i)).symm.trans (hl (k-i))
    simpa [act,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using e
end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Counting
