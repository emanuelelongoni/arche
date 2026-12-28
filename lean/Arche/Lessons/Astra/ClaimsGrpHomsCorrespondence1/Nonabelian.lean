import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Nonabelian
open Equiv

def Abelian (G : Type*) [Group G] := ∀ x y : G, x*y = y*x

/-- All three steps before the attempted cancellation. In fact normality
and commutativity of the quotient suffice for them. -/
lemma cosets {H : Type*} [Group H] (K : Subgroup H) [K.Normal]
    (comm : Abelian (H ⧸ K)) (x y : H) :
    (x : H ⧸ K) * y = (y : H ⧸ K) * x ∧
    ((x*y : H) : H ⧸ K) = ((y*x : H) : H ⧸ K) ∧
    ∃ n ∈ K, x*y = y*x*n := by
  have eq : ((x*y : H) : H ⧸ K) = ((y*x : H) : H ⧸ K) := by
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,comm]
  exact ⟨comm _ _,eq,(y*x)⁻¹*(x*y),QuotientGroup.eq.mp eq.symm,
    (mul_inv_cancel_left _ _).symm⟩

abbrev S := Perm (Fin 3)
abbrev A := alternatingGroup (Fin 3)

lemma small : Abelian A ∧ Abelian (S ⧸ A) := by
  have a : Nat.card A = 3 := by rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  have s : Nat.card S = 6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; rfl
  have d := Subgroup.card_eq_card_quotient_mul_card_subgroup A
  rw [a,s] at d
  change 6 = Nat.card (S ⧸ A) * 3 at d
  have c : Nat.card (S ⧸ A) = 2 := by omega
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨(isCyclic_of_prime_card a).commGroup.mul_comm,
    (isCyclic_of_prime_card c).commGroup.mul_comm⟩

/-- Line four fails even when both groups in the hypothesis are cyclic. -/
theorem certificate :
    (∀ {G : Type*} [Group G] (N H : Subgroup G) [N.Normal], N ≤ H →
      Abelian N → Abelian (H ⧸ N.subgroupOf H) → ∀ x y : H,
      (x : H ⧸ N.subgroupOf H) * y = (y : H ⧸ N.subgroupOf H) * x ∧
      ((x*y : H) : H ⧸ N.subgroupOf H) = ((y*x : H) : H ⧸ N.subgroupOf H) ∧
      (∃ n ∈ N, (x:G)*y = (y:G)*x*n) ∧
      (∀ n ∈ N, (x:G)*y = (y:G)*x*n → n = 1 → x*y = y*x)) ∧
    A.Normal ∧ Abelian A ∧ Abelian (S ⧸ A) ∧
    ∃ x y : S, ∃ n ∈ A, x*y = y*x*n ∧ n ≠ 1 ∧ x*y ≠ y*x := by
  refine ⟨?_,inferInstance,small.1,small.2,?_⟩
  · intro G _ N H _ _ _ comm x y
    obtain ⟨h₁,h₂,n,hn,e⟩ := cosets _ comm x y
    refine ⟨h₁,h₂,⟨n.val,hn,congrArg Subtype.val e⟩,?_⟩
    rintro n _ he rfl
    rw [mul_one] at he
    exact Subtype.ext he
  let x : S := swap 0 1
  let y : S := swap 1 2
  have ne : x*y ≠ y*x := by decide
  obtain ⟨n,hn,e⟩ := (cosets A small.2 x y).2.2
  exact ⟨x,y,n,hn,e,fun h => ne (by simpa [h] using e),ne⟩

end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Nonabelian
