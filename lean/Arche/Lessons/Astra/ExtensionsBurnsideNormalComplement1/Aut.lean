import Mathlib

namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Aut

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

lemma index_dvd (P : Sylow p G) (hP : IsCyclic P) :
    (centralizer (P : Set G)).relIndex (normalizer P) ∣ p - 1 := by
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker,← index,← relIndex,hP.card_mulAut] at key
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  rw [hk] at key
  rcases k with _|k
  · rw [pow_zero,Nat.totient_one] at key
    exact key.trans (one_dvd _)
  rw [Nat.totient_prime_pow hp.out (Nat.succ_pos k)] at key
  have cop : Nat.Coprime ((centralizer (P : Set G)).relIndex (normalizer P)) p := by
    apply Nat.Coprime.coprime_dvd_left (relIndex_dvd_of_le_left _ P.le_centralizer)
    apply Nat.Coprime.coprime_dvd_left (relIndex_dvd_index_of_le P.le_normalizer)
    exact (hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).symm
  exact (cop.pow_right _).dvd_of_dvd_mul_left key

lemma equality (P : Sylow p G) (hP : IsCyclic P)
    (small : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) :
    normalizer P = centralizer (P : Set G) := by
  refine le_antisymm (relIndex_eq_one.mp ?_) (centralizer_le_normalizer _)
  by_contra h
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd h
  have qG := (qd.trans (relIndex_dvd_card ..)).trans (card_subgroup_dvd_card _)
  have lower := small q hq qG
  have upper := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) (qd.trans (index_dvd P hP))
  have := hp.out.two_le
  omega

theorem certificate (P : Sylow p G) (hP : IsCyclic P)
    (small : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) :
    normalizer P = centralizer (P : Set G) ∧
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' P ∧ ¬ p ∣ Nat.card K ∧ K.index = Nat.card P := by
  have eq := equality P hP small
  have h := MonoidHom.ker_transferSylow_isComplement' P eq.le
  exact ⟨eq,_,inferInstance,h,by rw [← h.index_eq_card]; exact P.not_dvd_index,h.symm.index_eq_card⟩

theorem two (P : Sylow 2 G) (hP : IsCyclic P) :
    normalizer P = centralizer (P : Set G) ∧
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' P ∧ ¬ 2 ∣ Nat.card K ∧ K.index = Nat.card P :=
  certificate P hP (fun _ h _ => h.two_le)


end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Aut
