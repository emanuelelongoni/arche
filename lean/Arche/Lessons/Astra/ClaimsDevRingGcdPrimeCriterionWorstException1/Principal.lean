import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Order.Zorn
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Principal

variable {R : Type*} [CommRing R]

/-- If H = (α) contains M and the ideal of multipliers carrying H into M
is (j), then αj generates M. No cancellation is needed. -/
lemma multiply (M H : Ideal R) (sub : M ≤ H) (α j : R)
    (hH : H = Ideal.span {α}) (hJ : M.colon (H : Set R) = Ideal.span {j}) :
    M = Ideal.span {α*j} := by
  apply le_antisymm
  · intro m hm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hH ▸ sub hm : m ∈ Ideal.span {α})
    have hj : r ∈ M.colon (H : Set R) := by
      refine Submodule.mem_colon.mpr fun h hh => ?_
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (hH ▸ hh : h ∈ Ideal.span {α})
      change r * (α*s) ∈ M
      rw [show r * (α*s) = m*s by rw [hr]; ring]
      exact M.mul_mem_right s hm
    rw [hJ] at hj
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hj
    exact Ideal.mem_span_singleton.mpr ⟨t,by rw [hr,ht,mul_assoc]⟩
  · apply (Ideal.span_singleton_le_iff_mem M).mpr
    have jmem : j ∈ M.colon (H : Set R) := by rw [hJ]; exact Ideal.mem_span_singleton_self j
    have amem : α ∈ H := by rw [hH]; exact Ideal.mem_span_singleton_self α
    rw [mul_comm]
    exact Submodule.mem_colon.mp jmem α amem

/-- Adjoining a makes H larger. If ab belongs to M, its colon by H
contains b, so this second ideal is also larger. -/
theorem maximal_prime (M : Ideal R) (bad : ¬ M.IsPrincipal)
    (larger : ∀ H : Ideal R, M < H → H.IsPrincipal) : M.IsPrime := by
  refine ⟨fun h => bad ⟨1,by rw [h]; exact Ideal.span_singleton_one.symm⟩, ?_⟩
  intro a b hab
  by_contra! h
  let H := M ⊔ Ideal.span {a}
  let J := M.colon (H : Set R)
  have lh : M < H := Submodule.lt_sup_iff_notMem.mpr h.1
  have lj : M < J := by
    refine lt_of_le_not_ge (fun r hr => Submodule.mem_colon.mpr fun s _ => M.mul_mem_right s hr) ?_
    intro le
    apply h.2
    apply le
    refine Submodule.mem_colon.mpr fun t ht => ?_
    obtain ⟨m,hm,u,hu,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hu
    change b * (m + a*r) ∈ M
    rw [mul_add,show b * (a*r) = r*(a*b) by ring]
    exact M.add_mem (M.mul_mem_left b hm) (M.mul_mem_left r hab)
  obtain ⟨α,hα⟩ := (larger H lh).principal
  obtain ⟨j,hj⟩ := (larger J lj).principal
  exact bad ⟨α*j,multiply M H lh.le α j hα hj⟩

/-- In a nonempty chain, sSup is the actual union. A generator there
would already be in one member and make that member the whole union. -/
theorem chain_union (c : Set (Ideal R)) (ne : c.Nonempty) (chain : IsChain (· ≤ ·) c)
    (bad : ∀ I ∈ c, ¬ I.IsPrincipal) :
    (↑(sSup c) : Set R) = ⋃ I ∈ c, (I : Set R) ∧ ¬ (sSup c).IsPrincipal := by
  have mem := fun x : R => Submodule.mem_sSup_of_directed (z := x) ne chain.directedOn
  constructor
  · ext x
    simp only [SetLike.mem_coe,Set.mem_iUnion, exists_prop]
    exact mem x
  · intro hp
    obtain ⟨u,hu⟩ := hp.principal
    change sSup c = Ideal.span {u} at hu
    have mu : u ∈ sSup c := by rw [hu]; exact Ideal.mem_span_singleton_self u
    obtain ⟨I,hi,ui⟩ := (mem u).mp mu
    exact bad I hi ⟨u,le_antisymm ((le_sSup hi).trans hu.le)
      ((Ideal.span_singleton_le_iff_mem I).mpr ui)⟩

lemma enlarge (I : Ideal R) (hI : ¬ I.IsPrincipal) :
    ∃ M : Ideal R, I ≤ M ∧ ¬ M.IsPrincipal ∧ ∀ J : Ideal R, M < J → J.IsPrincipal := by
  let bad := {J : Ideal R | ¬ J.IsPrincipal}
  have bound : ∀ c ⊆ bad, IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ U ∈ bad, ∀ J ∈ c, J ≤ U := by
    intro c sub chain A ha
    exact ⟨sSup c,(chain_union c ⟨A,ha⟩ chain (fun _ hi => sub hi)).2,fun _ hj => le_sSup hj⟩
  obtain ⟨M,le,hm⟩ := zorn_le_nonempty₀ bad bound I hI
  refine ⟨M,le,hm.1,fun J hJ => ?_⟩
  by_contra hn
  exact hJ.not_ge (hm.2 hn hJ.le)

/-- m2, chain union and Zorn above each prescribed nonprincipal ideal. -/
theorem m2 (R : Type*) [CommRing R] :
    (∀ c : Set (Ideal R), c.Nonempty → IsChain (· ≤ ·) c → (∀ I ∈ c, ¬ I.IsPrincipal) →
      (↑(sSup c) : Set R) = ⋃ I ∈ c, (I : Set R) ∧ ¬ (sSup c).IsPrincipal) ∧
    ∀ I : Ideal R, ¬ I.IsPrincipal →
      ∃ M : Ideal R, I ≤ M ∧ ¬ M.IsPrincipal ∧ ∀ J : Ideal R, M < J → J.IsPrincipal :=
  ⟨chain_union,enlarge⟩

/-- m1, the prime criterion. The argument works even in the presence of zero divisors. -/
theorem m1 (R : Type*) [CommRing R] :
    (∀ M : Ideal R, ¬ M.IsPrincipal → (∀ J : Ideal R, M < J → J.IsPrincipal) → M.IsPrime) ∧
    ((∀ P : Ideal R, P.IsPrime → P.IsPrincipal) → ∀ I : Ideal R, I.IsPrincipal) := by
  refine ⟨maximal_prime,fun hp I => ?_⟩
  by_contra hI
  obtain ⟨M,_,bad,larger⟩ := enlarge I hI
  exact bad (hp M (maximal_prime M bad larger))

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Principal
