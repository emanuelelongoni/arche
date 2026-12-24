import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Poisson

variable {G : Type*} [AddCommGroup G] [Fintype G]

def ft (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ x, f x * conj (χ x)

lemma inversion (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, ft f χ * χ x = Fintype.card G * f x := by
  classical
  unfold ft
  simp_rw [sum_mul, mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero]
  simp [mul_ite, mul_comm]

open scoped Classical
variable (H : AddSubgroup G)

abbrev Ann := {χ : AddChar G ℂ // χ.compAddMonoidHom H.subtype = 0}

def Formula (f : G → ℂ) : Prop :=
  (∑ h : H, f h) / (Fintype.card H : ℂ) =
    (∑ χ : Ann H, ft f χ.val) / (Fintype.card G : ℂ)

/-- ana.finfourier.poisson.proof-by-inversion -/
theorem direct (f : G → ℂ) : Formula H f := by
  unfold Formula
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm, mul_sum]
  simp_rw [← inversion]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have orth (χ : AddChar G ℂ) : ∑ h : H, χ h =
      if χ.compAddMonoidHom H.subtype = 0 then (Fintype.card H : ℂ) else 0 :=
    (χ.compAddMonoidHom H.subtype).sum_eq_ite
  simp_rw [orth, mul_ite, mul_zero]
  rw [← sum_filter, sum_mul]
  exact sum_subtype _ (by simp) _

def dual : AddChar (G ⧸ H) ℂ ≃ Ann H where
  toFun χ := ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' H), by
    ext h
    change χ (QuotientAddGroup.mk h.val) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).mpr h.property, χ.map_zero_eq_one]⟩
  invFun ψ := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift H ψ.val.toAddMonoidHom
      (fun x hx => by
        change ψ.val x = 1
        exact DFunLike.congr_fun ψ.property (⟨x,hx⟩ : H)))
  left_inv χ := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | _ x => rfl
  right_inv ψ := by ext; rfl

/-- ana.finfourier.poisson.proof-on-the-quotient -/
theorem quotient (f : G → ℂ) : Formula H f := by
  let π := QuotientAddGroup.mk' H
  let F (q : G ⧸ H) := ∑ x : G, if π x = q then f x else 0
  have coeff (χ : AddChar (G ⧸ H) ℂ) : ft F χ = ft f (dual H χ).val := by
    unfold ft F
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rfl
  have atZero : F 0 = ∑ h : H, f h := by
    unfold F
    rw [← sum_filter]
    exact sum_subtype _ (fun x => by simp [π, QuotientAddGroup.eq_zero_iff]) f
  have inv := inversion F 0
  simp only [AddChar.map_zero_eq_one, mul_one, coeff, atZero] at inv
  rw [Equiv.sum_comp (dual H) (fun ψ => ft f ψ.val)] at inv
  have card : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H :=
    (Fintype.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := H))).trans
      (Fintype.card_prod ..)
  unfold Formula
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), inv, card, Nat.cast_mul]
  ring

end Arche.Lessons.FiniteFourier.Poisson
