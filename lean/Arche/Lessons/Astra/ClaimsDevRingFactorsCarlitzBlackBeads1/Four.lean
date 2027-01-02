import Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Bounds
import Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Minimum
import Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Reduction
import Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Split

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Four
open Ideal Arche.Lessons.Next.N1Circle.Numbers
open Arche.Lessons.Next.N1Circle.Carlitz Split

theorem representatives (I : Ideal W) (h : I ≠ 0) :
    ∃ (z d : W) (J : Ideal W), z ≠ 0 ∧ d ≠ 0 ∧ span {z} * I = span {d} * J ∧
      (J = 1 ∨ J = T ∨ J = P ∨ J = Q) := by
  obtain ⟨z,M,hz,hm,hM,lb⟩ := Minimum.minimum I h
  obtain ⟨a,b,d,hd,ha,hb,hs,hdiv,e⟩ := Reduction.reduce _ M hm hM lb
  refine ⟨z,⟨d,0⟩,_,hz,fun eq => hd.ne' (congrArg Zsqrtd.re eq),e,?_⟩
  rcases Bounds.small ha hb hs hdiv with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · left
    rw [show (⟨1,0⟩ : W) = 1 by rfl,span_insert,span_singleton_one,top_sup_eq,one_eq_top]
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem domain : IsDedekindDomain W := by
  apply Bounds.dedekind
  intro I h
  obtain ⟨z,d,J,_,hd,e,c⟩ := representatives I h
  have inv : ∃ K : Ideal W, ∃ a : W, a ≠ 0 ∧ J * K = span {a} := by
    rcases c with rfl|rfl|rfl|rfl
    · exact ⟨1,1,one_ne_zero,by simp [one_eq_top]⟩
    · exact ⟨T,2,by decide,by rw [← pow_two,two]⟩
    · exact ⟨Q,3,by decide,product⟩
    · exact ⟨P,3,by decide,by rw [mul_comm,product]⟩
  obtain ⟨K,a,ha,g⟩ := inv
  refine ⟨span {z} * K,d*a,mul_ne_zero hd ha,?_⟩
  rw [← mul_assoc,mul_comm I,e,mul_assoc,g,span_singleton_mul_span_singleton]

attribute [local instance] domain


private lemma principal {I : Ideal W} (hi : I ≠ 0) {a : W} (e : I = span {a}) :
    cls I = 1 := (cls_eq_one_iff hi).mpr ⟨a,e⟩

theorem four :
    IsCyclic (Classes W) ∧ Nat.card (Classes W) = 4 ∧ cls T = cls P ^ 2 ∧
    P.IsPrime ∧ Q.IsPrime ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧
    span {(3 : W)} = P * Q ∧ cls Q = (cls P)⁻¹ ∧
    orderOf (cls P) = 4 ∧ orderOf (cls Q) = 4 ∧
    span {(5 + 2 * Zsqrtd.sqrtd : W)} = P ^ 4 := by
  have pow4 : cls P ^ 4 = 1 := by
    rw [← cls_pow P_ne]
    exact principal (pow_ne_zero _ P_ne) fourth
  have pow2 : cls P ^ 2 ≠ 1 := by
    rw [← cls_pow P_ne,Ne,cls_eq_one_iff (pow_ne_zero 2 P_ne)]
    exact square_nonprincipal
  have ord : orderOf (cls P) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) pow2 pow4
  have q : cls Q = (cls P)⁻¹ := by
    have e := principal (mul_ne_zero P_ne Q_ne) product
    rw [cls_mul P_ne Q_ne] at e
    exact eq_inv_of_mul_eq_one_right e
  have t : cls T = cls P ^ 2 := by
    have e := principal (mul_ne_zero T_ne (pow_ne_zero 2 P_ne)) link
    rw [cls_mul T_ne (pow_ne_zero 2 P_ne),cls_pow P_ne] at e
    apply mul_right_cancel (b := cls P ^ 2)
    rw [e, ← pow_add]
    exact pow4.symm
  let f : Fin 4 → Classes W := ![1,cls P,cls T,cls Q]
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨I,hI,rfl⟩ := cls_surjective x
    obtain ⟨z,d,J,hz,hd,e,c⟩ := representatives I hI
    have hn : J ≠ 0 := by rcases c with rfl|rfl|rfl|rfl <;> first | exact one_ne_zero | exact T_ne | exact P_ne | exact Q_ne
    rw [(cls_eq_iff hI hn).mpr ⟨z,d,hz,hd,e⟩]
    rcases c with rfl|rfl|rfl|rfl
    · exact ⟨0,(principal one_ne_zero (a := 1) (by simp [one_eq_top])).symm⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  have : Finite (Classes W) := Finite.of_surjective f onto
  have card : Nat.card (Classes W) = 4 := by
    apply le_antisymm
    · simpa using Nat.card_le_card_of_surjective f onto
    · exact ord ▸ orderOf_le_card (x := cls P)
  refine ⟨isCyclic_of_orderOf_eq_card (cls P) (ord.trans card.symm),card,t,P_prime,Q_prime,
    P_ne,Q_ne,distinct,product.symm,q,ord,by rw [q,orderOf_inv,ord],?_⟩
  rw [fourth,show (5 + 2 * Zsqrtd.sqrtd : W) = ⟨5,2⟩ by decide]

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Four
