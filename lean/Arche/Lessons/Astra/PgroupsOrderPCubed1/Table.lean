import Arche.Lessons.Astra.PgroupsOrderPCubed1.Counts
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Table
open Counts Shared PGroups Subgroup
open PGroups.HeisenbergRecognition PGroups.PSquaredByPRecognition
open PGroups.CyclicIndexModels PGroups.AbelianOrderPCubed

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

/-- Every nonabelian row has the same number of maximal subgroups, since
the derived group, Frattini subgroup and centre coincide. -/
theorem maximal (card : Nat.card G = p ^ 3) (nab : NC G) :
    Nat.card {H : Subgroup G // Nat.card H = p^2} = p+1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.out.ne_zero))
  have hi := Omega.center_index card nab
  have h := CentralQuotientPSquared.by_centralisers hi
  have he : _root_.commutator G = center G := eq_of_le_of_card_ge h.1.2
    (by rw [h.2.1.1, Omega.center_card card nab])
  have hf : frattini G = center G := by
    refine le_antisymm (FrattiniQuotient.frattini_le (p := p) _
      (CentralQuotientPSquared.pow_mem hi) h.1.2) ?_
    rw [← he]
    exact FrattiniQuotient.commutator_le_frattini (IsPGroup.of_card card)
  rw [← hf] at hi
  rw [maximalCount hp.out card hi]
  simp [Finset.sum_range_succ, add_comm]

theorem nonabelian [Finite G] {exp s t e₂ : ℕ} (card : Nat.card G = p ^ 3) (nab : NC G)
    (hexp : Monoid.exponent G = exp) (hsol : solutions p G = s)
    (hs : (p-1)*t+1 = s) (h₂ : Nat.card {x : G // orderOf x = p^2} = e₂) :
    Row G p exp p (s-1) e₂ 0 t (p+1) := by
  rw [solutions, ElementsOfOrderP.card_solutions hp.out] at hsol
  refine ⟨hexp, Omega.center_card card nab, by omega, h₂, absent ?_, ?_, maximal card nab⟩
  · have hd : Monoid.exponent G ∣ p^2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (Omega.pow_square card nab)
    exact (Nat.le_of_dvd (pow_pos hp.out.pos _) hd).trans_lt
      (Nat.pow_lt_pow_right hp.out.one_lt (by decide))
  · rw [ElementsOfOrderP.card_order_p hp.out] at hsol
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt)
      (Nat.add_right_cancel (hsol.trans hs.symm))

theorem heisenberg (odd : p ≠ 2) :
    Row (Heis p) p p p (p^3-1) 0 0 (p^2+p+1) (p+1) := by
  have card := (heis_hyp p).card
  have : Finite (Heis p) := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.out.ne_zero))
  have hs : solutions p (Heis p) = p^3 := by
    rw [solutions, Nat.card_congr (Equiv.subtypeUnivEquiv (heisPow odd)), card]
  refine nonabelian card (heisNC p) (heisExp odd) hs ?_ (absent ?_)
  · have h := hp.out.one_le
    zify [h]
    ring
  · rw [heisExp odd]
    simpa using Nat.pow_lt_pow_right hp.out.one_lt (show 1 < 2 by decide)

theorem semidirect (odd : p ≠ 2) :
    Row (PSquaredByPRecognition.Model p) p (p^2) p (p^2-1) (p^3-p^2) 0 (p+1) (p+1) := by
  have card := (model_hyp p).card
  have : Finite (PSquaredByPRecognition.Model p) :=
    Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.out.ne_zero))
  have hs : solutions p (PSquaredByPRecognition.Model p) = p^2 := by
    obtain ⟨_, hk, _, _, h⟩ := Omega.certificate odd card (modelNC p)
    rcases h with h | h
    · have eq := h.2
      rw [modelExp] at eq
      exact False.elim ((by decide : (2 : ℕ) ≠ 1)
        (Nat.pow_right_injective hp.out.two_le (eq.trans (pow_one p).symm)))
    · exact (Nat.card_congr (Equiv.subtypeEquivRight (fun x => (hk x).symm))).trans h.1
  refine nonabelian card (modelNC p) (modelExp p) hs ?_
    (mixedOrders hp.out card (modelExp p) hs)
  have h := hp.out.one_le
  zify [h]
  ring

theorem eight {k : ℕ} (card : Nat.card G = 2^3) (nab : NC G) (hexp : Monoid.exponent G = 4)
    (inv : Nat.card {x : G // orderOf x = 2} = k) :
    Row G 2 4 2 k (8-(k+1)) 0 k 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (by decide))
  have hs : solutions 2 G = k+1 := by
    rw [solutions, ElementsOfOrderP.card_solutions Nat.prime_two, inv]
  exact nonabelian card nab hexp hs (by simp) (mixedOrders Nat.prime_two card hexp hs)

theorem certificate :
    type_of% Counts.certificate ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 →
      Row (Heis p) p p p (p^3-1) 0 0 (p^2+p+1) (p+1) ∧
      Row (PSquaredByPRecognition.Model p) p (p^2) p (p^2-1) (p^3-p^2) 0 (p+1) (p+1)) ∧
    Row (DihedralGroup 4) 2 4 2 5 2 0 5 3 ∧
    Row (QuaternionGroup 2) 2 4 2 1 6 0 1 3 :=
  ⟨Counts.certificate, fun _ _ odd => ⟨heisenberg odd, semidirect odd⟩,
    eight (k := 5) (card_dihedral (n := 3) (by decide)) dNC dExp
      (involutions_dihedral (n := 3) (by decide)),
    eight (k := 1) (card_quaternion (n := 3) (by decide)) qNC qExp
      (involutions_quaternion (n := 3) (by decide))⟩

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Table
