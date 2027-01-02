import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shared

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Bottom

open Arche.Lessons.Catalogue.Sylow SharedS06 OrderPQSemidirect
open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shared
open Subgroup
open scoped SemidirectProduct

variable {G : Type*} [Group G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

lemma power [Finite G] (N : Subgroup G) [N.Normal] (hi : N.index = p) :
    ∃ x : G, orderOf x = p := by
  have hp : p.Prime := Fact.out
  have ne : N ≠ ⊤ := fun h => hp.ne_one (hi.symm.trans (index_eq_one.mpr h))
  obtain ⟨g,hg⟩ := Set.exists_of_ssubset (show (N : Set G) ⊂ Set.univ from
    Set.ssubset_univ_iff.mpr (fun e => ne (SetLike.coe_injective e)))
  let f := QuotientGroup.mk' N
  have h : f g ≠ 1 := fun e => hg.2 ((QuotientGroup.eq_one_iff g).mp e)
  have d : orderOf (f g) ∣ p := hi ▸ orderOf_dvd_natCard (f g)
  have he := (Nat.dvd_prime hp).mp d |>.resolve_left (mt orderOf_eq_one_iff.mp h)
  exact ⟨_,orderOf_pow_orderOf_div (orderOf_pos g).ne' (he ▸ orderOf_map_dvd f g)⟩

lemma small [Finite G] (lt : p < q) (h : Nat.card G = p*q)
    (N : Subgroup G) [N.Normal] (hn : Nat.card N = p) (hi : N.index = q) : IsCyclic G := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : IsCyclic N := isCyclic_of_prime_card hn
  have ca : Nat.card (MulAut N) = p-1 := by rw [IsCyclic.card_mulAut,hn,Nat.totient_prime hp]
  have cp : (p*q).Coprime (p-1) := by
    have := hp.two_le
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul_left
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  let f : G →* MulAut N := MulAut.conjNormal
  have z : N ≤ center G := by
    intro x hx
    apply mem_center_iff.mpr
    intro g
    have d : orderOf (f g) ∣ p*q := h ▸ (orderOf_map_dvd f g).trans (orderOf_dvd_natCard g)
    have e : f g = 1 := orderOf_eq_one_iff.mp
      ((Nat.Coprime.of_dvd_left d cp).eq_one_of_dvd (ca ▸ orderOf_dvd_natCard (f g)))
    exact mul_inv_eq_iff_eq_mul.mp (congrArg (fun u : MulAut N => (u ⟨x,hx⟩).val) e)
  have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (p := q) hi
  have ab := (QuotientGroup.mk' N).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [QuotientGroup.ker_mk']; exact z)
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  obtain ⟨b,hb⟩ := power N hi
  exact cyclicOfCommute hp hq lt.ne h hb (a := b) (b := a.val)
    (by rw [Subgroup.orderOf_coe,ha,hn]) (ab.is_comm.comm _ _)

lemma split (lt : p < q) (h : Two G p q) :
    IsCyclic G ∨ ∃ θ : C p →* MulAut (C q), θ ≠ 1 ∧ Nonempty (G ≃* C q ⋊[θ] C p) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hg := order h
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hg]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  obtain ⟨N,n,⟨hn,hi⟩|⟨hn,hi⟩⟩ := bottom h
  · exact .inl (small lt hg N hn hi)
  obtain ⟨x,hx⟩ := power N hi
  have hc : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers,hx]
  have hcpt : IsComplement' N (zpowers x) := isComplement'_of_coprime
    (by rw [hn,hc,hg,mul_comm]) (by rw [hn,hc]; exact (Nat.coprime_primes hq hp).mpr lt.ne')
  let e := mulEquivOfPrimeCardEq hn (cardC q)
  let d := mulEquivOfPrimeCardEq hc (cardC p)
  have t : ∃ θ : C p →* MulAut (C q), Nonempty (G ≃* C q ⋊[θ] C p) :=
    ⟨_,⟨(SemidirectProduct.mulEquivSubgroup hcpt).symm.trans (SemidirectProduct.congr' e d)⟩⟩
  obtain ⟨θ,⟨u⟩⟩ := t
  by_cases hθ : θ = 1
  · subst θ
    have := trivialAction lt.ne
    exact .inl (isCyclic_of_surjective u.symm u.symm.surjective)
  exact .inr ⟨θ,hθ,⟨u⟩⟩

theorem byAction.{v} (lt : p < q) : ListPQ.{v} p q := by
  have cyc {H : Type v} [Group H] (h : Two H p q) (hc : IsCyclic H) :
      Nonempty (H ≃* C (p*q)) := ⟨mulEquivOfCyclicCardEq ((order h).trans (cardC _).symm)⟩
  refine ⟨models.1,fun hd G _ h => ?_,fun hd => ?_⟩
  · rcases split lt h with hc | ⟨θ,hθ,_⟩
    · exact cyc h hc
    have d := card_dvd_of_injective θ (OrderPQSemidirect.injective θ hθ)
    rw [cardC,autCard] at d
    exact (hd d).elim
  · obtain ⟨φ,hφ⟩ := action (p := p) (q := q) hd
    refine ⟨φ,semidirect φ hφ,models.2 φ,fun G _ h => ?_⟩
    rcases split lt h with hc | ⟨θ,hθ,⟨e⟩⟩
    · exact .inl (cyc h hc)
    exact .inr ((OrderPQSemidirect.compare θ φ hθ hφ).map e.trans)

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Bottom
