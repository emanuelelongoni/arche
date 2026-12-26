import Mathlib
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega
import Arche.Lessons.PGroups.AbelianOrderPCubed
import Arche.Lessons.PGroups.CyclicMaximalSubgroup
import Arche.Lessons.PGroups.HeisenbergRecognition
import Arche.Lessons.PGroups.PSquaredByPRecognition

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared
open Arche.Lessons.PGroups HeisenbergRecognition PSquaredByPRecognition
open CyclicIndexNormalForm CyclicIndexModels AbelianOrderPCubed
open scoped commutatorElement

def NC (G : Type*) [Group G] := ¬ ∀ a b : G, a * b = b * a

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

theorem heisNC (p : ℕ) [Fact p.Prime] : NC (Heis p) :=
  fun h => (heis_hyp p).ne (commutatorElement_eq_one_iff_mul_comm.mpr (h _ _))

theorem modelNC (p : ℕ) [hp : Fact p.Prime] : NC (PSquaredByPRecognition.Model p) := by
  intro h
  have e := (model_hyp p).conj
  rw [h, inv_mul_cancel_left, pow_add, pow_one] at e
  have d := orderOf_dvd_of_pow_eq_one (mul_left_cancel ((mul_one _).trans e)).symm
  rw [(model_hyp p).x_order] at d
  exact Nat.not_dvd_of_pos_of_lt hp.out.pos (by nlinarith [hp.out.two_le]) d

theorem modelExp (p : ℕ) [Fact p.Prime] : Monoid.exponent (PSquaredByPRecognition.Model p) = p ^ 2 :=
  Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one
    (Omega.pow_square (model_hyp p).card (modelNC p)))
    ((model_hyp p).x_order.symm.dvd.trans (Monoid.order_dvd_exponent (PSquaredByPRecognition.pair p 1 0)))

theorem heisPow (odd : p ≠ 2) (u : Heis p) : u ^ p = 1 := by
  have formula (m : ℕ) : u ^ m =
      ⟨m*u.a,m*u.b,m*u.c + m.choose 2 * u.a * u.b⟩ := by
    induction m with
    | zero => simp [Heis.one_def]
    | succ m ih =>
      rw [pow_succ, ih, Heis.mul_def]
      simp only [Heis.mk.injEq, Nat.choose_succ_succ' m 1, Nat.choose_one_right,
        Nat.cast_add, Nat.cast_succ]
      exact ⟨by ring, by ring, by ring⟩
  have h := hp.out.dvd_choose_self (by decide : 2 ≠ 0) (by have := hp.out.two_le; omega)
  rw [formula, (ZMod.natCast_eq_zero_iff _ _).mpr h]
  simp [Heis.one_def]

theorem heisExp (odd : p ≠ 2) : Monoid.exponent (Heis p) = p := by
  have h := heis_hyp p
  have e : orderOf (Heis.X p) = p := orderOf_eq_prime h.x_pow (fun eq =>
    h.ne (by rw [eq]; simp))
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one (heisPow odd))
    (e.symm.dvd.trans (Monoid.order_dvd_exponent (Heis.X p)))

theorem four_nc {x y : G} {s : ℤ} (h : IsPair 2 3 x y (-1) s) : NC G := by
  intro hc
  have e := h.act
  rw [hc, inv_mul_cancel_left, zpow_neg_one] at e
  have d := orderOf_dvd_of_pow_eq_one (show x ^ 2 = 1 by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr e)
  rw [h.order] at d
  exact absurd d (by decide)

theorem dNC : NC (DihedralGroup 4) := four_nc (isPair_dihedral 3)
theorem qNC : NC (QuaternionGroup 2) := four_nc (isPair_quaternion (n := 3) (by decide))

theorem fourExp (card : Nat.card G = 2 ^ 3) (nab : NC G) {x : G} (h : orderOf x = 4) :
    Monoid.exponent G = 4 :=
  Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one (Omega.pow_square card nab))
    (h ▸ Monoid.order_dvd_exponent x)

theorem dExp : Monoid.exponent (DihedralGroup 4) = 4 :=
  fourExp (card_dihedral (n := 3) (by decide)) dNC (isPair_dihedral 3).order

theorem qExp : Monoid.exponent (QuaternionGroup 2) = 4 :=
  fourExp (card_quaternion (n := 3) (by decide)) qNC (isPair_quaternion (n := 3) (by decide)).order

def OddResult (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :=
  (Monoid.exponent G = p ↔ Nonempty (G ≃* Heis p)) ∧
  (Monoid.exponent G ≠ p ↔ Monoid.exponent G = p ^ 2 ∧ Nonempty (G ≃* PSquaredByPRecognition.Model p)) ∧
  ¬ Nonempty (Heis p ≃* PSquaredByPRecognition.Model p)

theorem separate (odd : p ≠ 2) (cases : Nonempty (G ≃* Heis p) ∨ Nonempty (G ≃* PSquaredByPRecognition.Model p)) :
    OddResult p G := by
  have ne : p ≠ p ^ 2 := by nlinarith [hp.out.two_le]
  have h (e : Nonempty (G ≃* Heis p)) := (Monoid.exponent_eq_of_mulEquiv e.some).trans (heisExp odd)
  have m (e : Nonempty (G ≃* PSquaredByPRecognition.Model p)) := (Monoid.exponent_eq_of_mulEquiv e.some).trans (modelExp p)
  refine ⟨⟨fun a => cases.resolve_right fun b => ne (a.symm.trans (m b)),h⟩,⟨?_,?_⟩,?_⟩
  · intro a
    have b := cases.resolve_left (a ∘ h)
    exact ⟨m b,b⟩
  · exact fun ⟨a,_⟩ b => ne (b.symm.trans a)
  · rintro ⟨e⟩
    exact ne ((heisExp odd).symm.trans ((Monoid.exponent_eq_of_mulEquiv e).trans (modelExp p)))

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared
