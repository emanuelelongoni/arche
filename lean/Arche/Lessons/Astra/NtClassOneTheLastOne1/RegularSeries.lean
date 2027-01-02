import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.RegularSeries
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PowerSeries

/- Formal uniqueness at the double pole. Multiplying ℘ by z² makes its
value at zero 1. Subtraction of the two regularized equations has
indicial factor -4(n+1), never zero in characteristic zero. -/

def diff (P : ℂ⟦X⟧) := X * derivative P - 2*P

def Eqn (a b : ℂ) (P : ℂ⟦X⟧) : Prop :=
  constantCoeff P = 1 ∧ diff P ^ 2 = 4*P^3 - C a*X^4*P - C b*X^6

lemma diff_coeff (P : ℂ⟦X⟧) (n : ℕ) :
    coeff n (diff P) = (n-2 : ℂ) * coeff n P := by
  unfold diff
  cases n with
  | zero => simp [map_ofNat]
  | succ n => rw [map_sub, coeff_succ_X_mul, coeff_derivative]; simp; ring

lemma first (P Q : ℂ⟦X⟧) (n : ℕ) (h : ∀ i < n, coeff i P = 0) :
    coeff n (P * Q) = coeff n P * constantCoeff Q := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · simp
  · rintro ⟨i,j⟩ hij hne
    have hs : i+j = n := by simpa using hij
    have hi : i < n := by
      by_contra hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_left (h i hi) _
  · simp

theorem unique {a b : ℂ} {P Q : ℂ⟦X⟧} (hp : Eqn a b P) (hq : Eqn a b Q) : P = Q := by
  have eq : diff (P-Q) * (diff P + diff Q) =
      (P-Q) * (4*(P^2+P*Q+Q^2)-C a*X^4) := by
    rw [show diff (P-Q) = diff P - diff Q by unfold diff; rw [map_sub]; ring]
    linear_combination hp.2 - hq.2
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz (i : ℕ) (hi : i < n) : coeff i (P-Q) = 0 := by rw [map_sub, ih i hi, sub_self]
    have hh := congrArg (coeff n) eq
    rw [first _ _ n (fun i hi => by rw [diff_coeff, hz i hi, mul_zero]),
      first _ _ n hz, diff_coeff] at hh
    simp only [diff, map_sub, map_mul, map_add, map_ofNat, map_pow, constantCoeff_X,
      zero_mul, zero_pow (by decide : 4 ≠ 0), mul_zero, hp.1, hq.1] at hh
    have hr : ((n:ℂ)+1)*(coeff n P-coeff n Q) = 0 := by linear_combination -hh/4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (by exact_mod_cast n.succ_ne_zero))

lemma deriv_map (σ : Sym) (P : ℂ⟦X⟧) :
    derivative (PowerSeries.map σ.toRingHom P) = PowerSeries.map σ.toRingHom (derivative P) := by
  ext n
  simp [coeff_derivative, coeff_map]

theorem Eqn.transport {a b : ℂ} {P : ℂ⟦X⟧} (hp : Eqn a b P) (σ : Sym) :
    Eqn (σ a) (σ b) (PowerSeries.map σ.toRingHom P) := by
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hp.1, map_one]
  · have hh := congrArg (PowerSeries.map σ.toRingHom) hp.2
    simpa only [diff, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_C, deriv_map, RingEquiv.coe_toRingHom] using hh
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.RegularSeries

