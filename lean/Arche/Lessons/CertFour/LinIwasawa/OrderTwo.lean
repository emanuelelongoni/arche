import Mathlib

namespace Arche.Lessons.CertFour.LinIwasawa.OrderTwo

open Matrix
open scoped MatrixGroups

/-- `A² - τA + I = 0` for `A` of determinant one, `τ` the trace. -/
theorem traceIdentity {F : Type*} [Field F] (A : SL(2, F)) :
    A.1 * A.1 - A.1.trace • A.1 + 1 = 0 := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.2
  rw [Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -hd

/-- In a field with `1 ≠ -1` the only square roots of `I` in `SL₂` are `±I`. -/
theorem squareOne {F : Type*} [Field F] (h : (1 : F) ≠ -1) (A : SL(2, F)) (hA : A * A = 1) :
    A = 1 ∨ A = -1 := by
  have h2 : (2 : F) ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left (by rw [one_add_one_eq_two, e]))
  set τ := A.1.trace with hτ
  have hsq : A.1 * A.1 = 1 := congrArg Subtype.val hA
  -- `τA = 2I`
  have h1 : τ • A.1 = (2 : F) • 1 := by
    have := traceIdentity A
    rw [hsq, ← hτ] at this
    rw [two_smul]
    exact (sub_eq_zero.1 (by rw [← this]; abel)).symm
  have ht : τ ≠ 0 := by
    intro e
    rw [e, zero_smul] at h1
    have := congrFun (congrFun h1 0) 0
    simp at this
    exact h2 this.symm
  -- so `A = aI` with `a = 2/τ`
  have hs : A.1 = (2 / τ) • 1 := by
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have ha : (2 / τ) * (2 / τ) = 1 := by
    have := congrFun (congrFun hsq 0) 0
    rw [hs] at this
    simpa using this
  rcases mul_self_eq_one_iff.1 ha with e | e
  · left; ext i j; rw [hs, e, one_smul]; rfl
  · right; ext i j; rw [hs, e]; simp

/-- The cyclic group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- `h = [[0,1],[1,1]]` in `GL₂(F₃)`. -/
def h : GL (Fin 2) (ZMod 3) := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 1] (by decide)

/-- An element of `SL₂(F₃)` of order two is `-I`, and `-I` has order two. -/
theorem orderTwo (A : SL(2, ZMod 3)) : orderOf A = 2 ↔ A = -1 := by
  have hne : (-1 : SL(2, ZMod 3)) ≠ 1 := by decide
  constructor
  · intro hA
    have h1 : A * A = 1 := by
      have := pow_orderOf_eq_one A
      rwa [hA, pow_two] at this
    refine (squareOne (by decide) A h1).resolve_left fun e => ?_
    rw [e, orderOf_one] at hA
    exact absurd hA (by norm_num)
  · rintro rfl
    exact orderOf_eq_prime (by simp) hne

/-- `S₄` has nine elements of order two: six transpositions and three products of two disjoint
transpositions. -/
theorem nine : Nat.card {σ : Equiv.Perm (Fin 4) // orderOf σ = 2} = 9 := by
  have e : ∀ σ : Equiv.Perm (Fin 4), orderOf σ = 2 ↔
      σ.cycleType = {2} ∨ σ.cycleType = {2, 2} := by
    intro σ
    rw [← Equiv.Perm.lcm_cycleType]
    revert σ
    decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  decide

/-- No element of `S₄ × C₂` has order eight. -/
theorem noEight (x : Equiv.Perm (Fin 4) × C2) : orderOf x ≠ 8 := by
  have hσ : ∀ σ : Equiv.Perm (Fin 4), σ ^ 1 = 1 ∨ σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by decide
  have hc : ∀ c : C2, c ^ 2 = 1 := by decide
  intro hx
  -- the order is the least common multiple of the two orders
  have hl : (orderOf x.1).lcm (orderOf x.2) = 8 := by rw [← Prod.orderOf, hx]
  have h2 : orderOf x.2 ∣ 2 := orderOf_dvd_of_pow_eq_one (hc x.2)
  have key : ∀ k, x.1 ^ k = 1 → 8 ∣ k.lcm 2 := fun k hk =>
    hl ▸ Nat.lcm_dvd ((orderOf_dvd_of_pow_eq_one hk).trans (Nat.dvd_lcm_left _ _))
      (h2.trans (Nat.dvd_lcm_right _ _))
  rcases hσ x.1 with e | e | e | e <;> exact absurd (key _ e) (by decide)

theorem orderEight : orderOf h = 8 := by
  have h2 : h ^ 2 = GeneralLinearGroup.mkOfDetNeZero !![1, 1; 1, 2] (by decide) := by decide
  have h4 : h ^ 4 = -1 := by
    rw [show h ^ 4 = h ^ 2 * h ^ 2 from pow_add h 2 2, h2]
    decide
  have hne : ¬ h ^ 2 ^ 2 = 1 := by
    change ¬ h ^ 4 = 1
    rw [h4]
    decide
  have h8 : h ^ 2 ^ (2 + 1) = 1 := by
    change h ^ 8 = 1
    rw [show h ^ 8 = h ^ 4 * h ^ 4 from pow_add h 4 4, h4]
    simp
  exact orderOf_eq_prime_pow hne h8

/-- Source: grp.linear.sl2-f3-structure.proof-count-elements-of-order-two. -/
theorem linearOverF3 :
    ((∀ A : SL(2, ZMod 3), orderOf A = 2 ↔ A = -1) ∧
      Nat.card {σ : Equiv.Perm (Fin 4) // orderOf σ = 2} = 9 ∧
      IsEmpty (SL(2, ZMod 3) ≃* Equiv.Perm (Fin 4))) ∧
    ((h : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![0, 1; 1, 1] ∧ orderOf h = 8 ∧
      (∀ x : Equiv.Perm (Fin 4) × C2, orderOf x ≠ 8) ∧
      IsEmpty (GL (Fin 2) (ZMod 3) ≃* Equiv.Perm (Fin 4) × C2)) := by
  refine ⟨⟨orderTwo, nine, ⟨fun e => ?_⟩⟩, rfl, orderEight, noEight,
    ⟨fun e => noEight (e h) ((MulEquiv.orderOf_eq e h).trans orderEight)⟩⟩
  -- an isomorphism matches the elements of order two
  have : Nat.card {A : SL(2, ZMod 3) // orderOf A = 2} = 9 :=
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun A => by
      rw [show orderOf (e.toEquiv A) = orderOf A from MulEquiv.orderOf_eq e A])).trans nine
  rw [Nat.card_congr (Equiv.subtypeEquivRight orderTwo)] at this
  simp at this

end Arche.Lessons.CertFour.LinIwasawa.OrderTwo
