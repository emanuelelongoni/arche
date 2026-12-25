import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RootInTheAnswer.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.rank.minors.root-in-the-answer`, the problem "Thirteen
weights".
-/

/-- Whichever weight `i` is taken away, the other twelve can be divided into two groups `S` and `T`
of six with equal sums. -/
def Balanced {G : Type*} [AddCommMonoid G] (w : Fin 13 → G) : Prop :=
  ∀ i, ∃ S T : Finset (Fin 13), Disjoint S T ∧ S ∪ T = Finset.univ.erase i ∧
    S.card = 6 ∧ T.card = 6 ∧ ∑ k ∈ S, w k = ∑ k ∈ T, w k

/-- Integer weights with the property are all even or all odd: any two differ by an even number. -/
theorem even_sub {w : Fin 13 → ℤ} (h : Balanced w) (i j : Fin 13) : (2 : ℤ) ∣ w i - w j := by
  have key : ∀ i, ∃ s : ℤ, ∑ k, w k = w i + 2 * s := by
    intro i
    obtain ⟨S, T, hd, hu, -, -, hs⟩ := h i
    refine ⟨∑ k ∈ T, w k, ?_⟩
    rw [← Finset.add_sum_erase _ w (Finset.mem_univ i), ← hu, Finset.sum_union hd, hs]
    ring
  obtain ⟨s, hs⟩ := key i
  obtain ⟨t, ht⟩ := key j
  exact ⟨t - s, by linarith⟩

/-- Subtract one weight from all, and divide by 2: the property remains. So the difference of two
integer weights is divisible by every power of 2. -/
theorem pow_dvd_sub (n : ℕ) : ∀ w : Fin 13 → ℤ, Balanced w →
    ∀ i j, (2 : ℤ) ^ n ∣ w i - w j := by
  induction n with
  | zero => intro w _ i j; simp
  | succ n ih =>
    intro w h i j
    choose u hu using fun k => even_sub h k 0
    have hb : Balanced u := by
      intro i
      obtain ⟨S, T, hd, hun, hS, hT, hs⟩ := h i
      refine ⟨S, T, hd, hun, hS, hT, ?_⟩
      have e : ∀ R : Finset (Fin 13), 2 * ∑ k ∈ R, u k = ∑ k ∈ R, w k - R.card * w 0 := by
        intro R
        rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => hu k, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
      have hS' := e S
      have hT' := e T
      rw [hS] at hS'
      rw [hT] at hT'
      linarith
    obtain ⟨c, hc⟩ := ih u hb i j
    refine ⟨c, ?_⟩
    rw [pow_succ]
    linear_combination hu i - hu j + 2 * hc

/-- (a) Integer weights with the property are equal. -/
theorem int_eq {w : Fin 13 → ℤ} (h : Balanced w) (i j : Fin 13) : w i = w j := by
  by_contra hne
  have h0 : w i - w j ≠ 0 := sub_ne_zero.2 hne
  have hle := Int.natAbs_dvd_natAbs.2 (pow_dvd_sub (w i - w j).natAbs w h i j)
  rw [Int.natAbs_pow] at hle
  have := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hle
  exact absurd this (not_le.2 (Nat.lt_pow_self (by norm_num)))

/-- (b) Rational weights with the property are equal: multiply by a common denominator. -/
theorem rat_eq {w : Fin 13 → ℚ} (h : Balanced w) (i j : Fin 13) : w i = w j := by
  let d : ℕ := ∏ k, (w k).den
  have hd : (d : ℚ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun k _ => (w k).den_nz
  have hz : ∀ k, ∃ z : ℤ, (z : ℚ) = d * w k := by
    intro k
    obtain ⟨c, hc⟩ : (w k).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    refine ⟨c * (w k).num, ?_⟩
    rw [hc]
    push_cast
    linear_combination -(c : ℚ) * Rat.den_mul_eq_num (w k)
  choose z hz using hz
  have hb : Balanced z := by
    intro i
    obtain ⟨S, T, hdis, hun, hS, hT, hs⟩ := h i
    refine ⟨S, T, hdis, hun, hS, hT, ?_⟩
    have : ((∑ k ∈ S, z k : ℤ) : ℚ) = ((∑ k ∈ T, z k : ℤ) : ℚ) := by
      push_cast
      simp only [hz]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hs]
    exact_mod_cast this
  apply mul_left_cancel₀ hd
  rw [← hz, ← hz, int_eq hb i j]

/-- The claim `m5`: real weights with the property are equal. Every map `f` from the real to the
rational numbers that is linear over the rational numbers keeps the property, so it takes the same
value at all weights. Two different real numbers are told apart by some such map. -/
theorem certificate (w : Fin 13 → ℝ)
    (h : ∀ i, ∃ S T : Finset (Fin 13), Disjoint S T ∧ S ∪ T = Finset.univ.erase i ∧
      S.card = 6 ∧ T.card = 6 ∧ ∑ k ∈ S, w k = ∑ k ∈ T, w k) :
    ∀ i j, w i = w j := by
  intro i j
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro f
  rw [map_sub, sub_eq_zero]
  refine rat_eq (w := fun k => f (w k)) (fun i => ?_) i j
  obtain ⟨S, T, hd, hu, hS, hT, hs⟩ := h i
  exact ⟨S, T, hd, hu, hS, hT, by rw [← map_sum, ← map_sum, hs]⟩

end Arche.Developments.RootInTheAnswer.Claim5
