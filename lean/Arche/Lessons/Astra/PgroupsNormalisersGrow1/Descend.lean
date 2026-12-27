import Arche.Lessons.Astra.PgroupsNormalisersGrow1.Shared
import Arche.Lessons.Astra.PgroupsNormalisersGrow1.Down
import Arche.Lessons.Astra.PgroupsNormalisersGrow1.Example

namespace Arche.Lessons.Astra.PgroupsNormalisersGrow1.Descend
open Shared
variable {G : Type*} [Group G] {p n : ℕ} [Fact p.Prime]

/-- Work in the interval of subgroups below M, so the shorter chain and its
new final term are all subgroups of the original ambient group. -/
theorem descend [Finite G] (n : ℕ) (M : Subgroup G) (hm : Nat.card M = p^n)
    (H : Subgroup G) (k : ℕ) (hc : Nat.card H = p^k) (le : H ≤ M) :
    Chain p k (n-k) H M := by
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases h : H = M
    · subst M
      have e := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hm.symm.trans hc)
      rw [e,Nat.sub_self]
      exact zero hc
    have lt := lt_of_le_of_ne le h
    have kn : k < n := by
      have c := Subgroup.card_lt_of_lt lt
      rw [hm,hc] at c
      exact lt_of_not_ge fun hn => c.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn)
    obtain ⟨K,hk,km,norm,card⟩ := Down.step M hm H lt
    obtain ⟨f,h0,ht,sz,steps⟩ := ih (n-1) (by omega) K card hk
    let g (i : ℕ) := if i < n-k then f i else M
    refine ⟨g,by simp [g,kn,h0],by simp [g],?_,?_⟩
    · intro i hi
      by_cases last : i = n-k
      · subst i
        simp [g,hm,Nat.add_sub_of_le kn.le]
      · rw [show g i = f i from ite_eq_left (by omega)]
        exact sz i (by omega)
    · intro i hi
      by_cases last : i+1 = n-k
      · have gi : g i = K := by
          rw [show g i = f i from ite_eq_left hi,show i = n-1-k by omega,ht]
        rw [gi,last,show g (n-k) = M from ite_eq_right (by omega)]
        exact ⟨km,norm,index km.le card (by rw [hm,show n-1+1 = n by omega])⟩
      · rw [show g i = f i from ite_eq_left hi,show g (i+1) = f (i+1) from ite_eq_left (by omega)]
        exact steps i (by omega)

theorem certificate (hG : Nat.card G = p^n) : Result p n G ∧ Example.Warning := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact ⟨conclude hG (fun H k hc _ => descend n ⊤ (Subgroup.card_top.trans hG) H k hc le_top),
    Example.example_valid⟩

end Arche.Lessons.Astra.PgroupsNormalisersGrow1.Descend
