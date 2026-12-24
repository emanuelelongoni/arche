import Arche.Lessons.GeneralMatchings.Pfaffian
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Arche.Lessons.GeneralMatchings.PfaffianPairs
open Finset Equiv Equiv.Perm Pfaffian

section Order
variable {n : ℕ} {R : Type*} [CommRing R]

/-- Step 1. The order of the pairs and the order in each pair do not matter. -/
lemma term_writes {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : Alternating A)
    {π : Pairing n} {c : Word n} (hc : Writes c π) : term A c = term A (normal π) := by
  set d := normal π
  obtain ⟨τ, ε, h⟩ := rewriting hc (normal_spec π).1
  -- The exchanges in the pairs come first, then the pairs are permuted.
  have e : c = (prodCongrRight ε).trans ((prodCongrLeft fun _ => τ).trans d) := by
    ext ⟨k, r⟩ : 1
    exact h k r
  have s : sign (slot.symm.trans c) = (∏ k, sign (ε k)) * sign (slot.symm.trans d) := by
    rw [e, sign_trans_trans, sign_trans_trans, sign_prodCongrRight, sign_prodCongrLeft,
      Fin.prod_univ_two, Int.units_mul_self, one_mul]
  -- An exchange in a pair changes the sign of one factor.
  have flip (δ : Perm (Fin 2)) (l : Fin n) :
      A (d (l, δ 0)) (d (l, δ 1)) = ((sign δ : ℤ) : R) * A (d (l, 0)) (d (l, 1)) := by
    have hδ : δ = 1 ∨ δ = swap 0 1 := by revert δ; decide
    rcases hδ with rfl | rfl
    · simp
    · rw [swap_apply_left, swap_apply_right, hA.1]
      simp
  have pr : ∏ k, A (c (k, 0)) (c (k, 1)) =
      (∏ k, ((sign (ε k) : ℤ) : R)) * ∏ k, A (d (k, 0)) (d (k, 1)) := by
    rw [← Equiv.prod_comp τ fun k => A (d (k, 0)) (d (k, 1)), ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by rw [h, h, flip]
  have one : (∏ k, ((sign (ε k) : ℤ) : R)) * ∏ k, ((sign (ε k) : ℤ) : R) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun k _ => ?_
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [term, term, s, pr]
  push_cast
  linear_combination ((sign (slot.symm.trans d) : ℤ) : R) * (∏ k, A (d (k, 0)) (d (k, 1))) * one

end Order

section Cycles
variable {ι : Type*} {σ : Perm ι}

/-- What does not change under `σ` is constant on its cycles. -/
lemma along {P : ι → Prop} (h : ∀ y, P (σ y) ↔ P y) {x y : ι} (s : σ.SameCycle x y) :
    P x ↔ P y := by
  obtain ⟨k, rfl⟩ := s
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [add_comm, zpow_add, Perm.mul_apply, zpow_one, h]; exact ih
  | pred k ih =>
    rw [ih, ← h ((σ ^ (-(k : ℤ) - 1)) x), ← Perm.mul_apply, ← zpow_one_add]
    congr! 3; ring

lemma sub {τ : Perm ι} (h : ∀ y, σ.SameCycle y (τ y)) {x y : ι} (s : τ.SameCycle x y) :
    σ.SameCycle x y :=
  (along (P := σ.SameCycle x) (fun z => ⟨fun q => q.trans (h z).symm, fun q => q.trans (h z)⟩)
    s).mp (.refl _ _)

lemma back (y : ι) : σ.SameCycle y (σ⁻¹ y) := ⟨-1, by simp⟩

/-- The cycle of `x` has odd length. A fixed point is a cycle of length one. -/
def OddAt (σ : Perm ι) (x : ι) : Prop := Odd (Function.minimalPeriod σ x)

lemma oddAt_iff [Finite ι] {x : ι} : OddAt σ x ↔ ∃ k : ℕ, Odd k ∧ (σ ^ k) x = x := by
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← iterate_eq_pow]
    exact Function.iterate_minimalPeriod
  · rintro ⟨k, h, e⟩
    rw [← iterate_eq_pow] at e
    exact h.of_dvd_nat (Function.IsPeriodicPt.minimalPeriod_dvd e)

variable [Fintype ι] [LinearOrder ι]

/-- Run through the cycle of `x` in the other direction. -/
def reverse (σ : Perm ι) (x : ι) : Perm ι := σ * (cycleOf σ x)⁻¹ * (cycleOf σ x)⁻¹

lemma reverse_in {x y : ι} (h : σ.SameCycle x y) : reverse σ x y = σ⁻¹ y := by
  have h1 : σ⁻¹.SameCycle x y := sameCycle_inv.mpr h
  have h2 : σ⁻¹.SameCycle x (σ⁻¹ y) := sameCycle_apply_right.mpr h1
  rw [reverse, Perm.mul_apply, Perm.mul_apply, cycleOf_inv, h1.cycleOf_apply, h2.cycleOf_apply]
  simp

lemma reverse_out {x y : ι} (h : ¬ σ.SameCycle x y) : reverse σ x y = σ y := by
  have h1 : ¬ σ⁻¹.SameCycle x y := fun q => h (sameCycle_inv.mp q)
  rw [reverse, Perm.mul_apply, Perm.mul_apply, cycleOf_inv, cycleOf_apply_of_not_sameCycle h1,
    cycleOf_apply_of_not_sameCycle h1]

lemma reverse_cycle {x z y : ι} : (reverse σ x).SameCycle z y ↔ σ.SameCycle z y := by
  have a (u) : σ.SameCycle u (reverse σ x u) := by
    by_cases h : σ.SameCycle x u
    · rw [reverse_in h]; exact back _
    · rw [reverse_out h]; exact sameCycle_apply_right.mpr (.refl _ _)
  have b (u) : (reverse σ x).SameCycle u (σ u) := by
    by_cases h : σ.SameCycle x u
    · have : reverse σ x (σ u) = u := by
        rw [reverse_in (sameCycle_apply_right.mpr h)]; simp
      nth_rw 1 [← this]
      exact sameCycle_apply_left.mpr (.refl _ _)
    · rw [← reverse_out h]; exact sameCycle_apply_right.mpr (.refl _ _)
  exact ⟨sub a, sub b⟩

lemma reverse_reverse (x : ι) : reverse (reverse σ x) x = σ := by
  ext y
  by_cases h : σ.SameCycle x y
  · rw [reverse_in (reverse_cycle.mpr h), inv_eq_iff_eq,
      reverse_in (sameCycle_apply_right.mpr h)]
    simp
  · rw [reverse_out (mt reverse_cycle.mp h), reverse_out h]

lemma reverse_odd (x y : ι) : OddAt (reverse σ x) y ↔ OddAt σ y := by
  rw [oddAt_iff, oddAt_iff]
  refine exists_congr fun k => and_congr Iff.rfl ?_
  by_cases h : σ.SameCycle x y
  · have : (reverse σ x ^ k) y = (σ⁻¹ ^ k) y := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, reverse_in]
        exact sameCycle_inv.mp (h.inv.trans ⟨k, rfl⟩)
    rw [this, inv_pow, inv_eq_iff_eq, eq_comm]
  · have : (reverse σ x ^ k) y = (σ ^ k) y := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, reverse_out]
        exact fun q => h (q.trans (SameCycle.symm ⟨k, rfl⟩))
    rw [this]

variable {R : Type*} [CommRing R]

/-- The term of a permutation in the determinant. -/
def dterm (A : Matrix ι ι R) (σ : Perm ι) : R := ((sign σ : ℤ) : R) * ∏ i, A i (σ i)

lemma det_dterm (A : Matrix ι ι R) : A.det = ∑ σ, dterm A σ := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

/-- The length of a cycle is the number of its elements. -/
lemma card_cycle (x : ι) : #(univ.filter (σ.SameCycle x)) = Function.minimalPeriod σ x := by
  classical
  have h := MulAction.minimalPeriod_eq_card (a := σ) (b := x)
  refine Eq.trans ?_ h.symm
  rw [← Set.toFinset_card]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨_, k, rfl⟩, rfl⟩
  · rintro ⟨⟨_, k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩

/-- An odd number of factors changes the sign. -/
lemma dterm_reverse {A : Matrix ι ι R} (hA : Alternating A) {x : ι} (h : OddAt σ x) :
    dterm A (reverse σ x) = -dterm A σ := by
  have s : sign (reverse σ x) = sign σ := by
    rw [reverse, Perm.sign_mul, Perm.sign_mul, mul_assoc, Int.units_mul_self, mul_one]
  have inside : ∏ i ∈ univ.filter (σ.SameCycle x), A i (reverse σ x i) =
      -∏ i ∈ univ.filter (σ.SameCycle x), A i (σ i) := by
    calc
      _ = ∏ i ∈ univ.filter (σ.SameCycle x), A i (σ⁻¹ i) :=
        prod_congr rfl fun i hi => by rw [reverse_in (mem_filter.mp hi).2]
      _ = ∏ i ∈ univ.filter (σ.SameCycle x), A (σ i) i := by
        refine (prod_equiv σ (fun i => ?_) fun i _ => ?_).symm
        · simp [sameCycle_apply_right]
        · simp
      _ = ∏ i ∈ univ.filter (σ.SameCycle x), -A i (σ i) := prod_congr rfl fun i _ => hA.1 _ _
      _ = _ := by rw [prod_neg, card_cycle, h.neg_one_pow, neg_one_mul]
  have outside : ∏ i ∈ univ.filter (fun i => ¬ σ.SameCycle x i), A i (reverse σ x i) =
      ∏ i ∈ univ.filter (fun i => ¬ σ.SameCycle x i), A i (σ i) :=
    prod_congr rfl fun i hi => by rw [reverse_out (mem_filter.mp hi).2]
  rw [dterm, dterm, s, ← prod_filter_mul_prod_filter_not univ (σ.SameCycle x),
    ← prod_filter_mul_prod_filter_not univ (σ.SameCycle x) fun i => A i (σ i), inside, outside]
  ring

open Classical in
/-- Reverse the cycle of odd length that contains the smallest number. -/
noncomputable def turn (σ : Perm ι) : Perm ι :=
  if h : (univ.filter (OddAt σ)).Nonempty then reverse σ ((univ.filter (OddAt σ)).min' h) else σ

open Classical in
/-- Step 2. The terms of the permutations with a cycle of odd length add up to zero, and so
only the permutations with even cycles remain in the determinant. -/
theorem det_even {A : Matrix ι ι R} (hA : Alternating A) :
    A.det = ∑ σ ∈ univ.filter (fun σ : Perm ι => ∀ x, ¬ OddAt σ x), dterm A σ := by
  rw [det_dterm, ← sum_filter_add_sum_filter_not univ (fun σ : Perm ι => ∀ x, ¬ OddAt σ x)]
  refine add_eq_left.mpr ?_
  have ne {σ : Perm ι} (h : σ ∈ univ.filter fun σ : Perm ι => ¬ ∀ x, ¬ OddAt σ x) :
      (univ.filter (OddAt σ)).Nonempty := by
    obtain ⟨x, hx⟩ := Classical.not_forall_not.mp (mem_filter.mp h).2
    exact ⟨x, by simpa using hx⟩
  have same (σ : Perm ι) (x) : univ.filter (OddAt (reverse σ x)) = univ.filter (OddAt σ) := by
    ext y; simp [reverse_odd]
  have first (σ : Perm ι) (h : (univ.filter (OddAt σ)).Nonempty) :
      OddAt σ ((univ.filter (OddAt σ)).min' h) := (mem_filter.mp (min'_mem _ h)).2
  refine sum_involution (fun σ _ => turn σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [turn, dite_eq_left (ne hσ), dterm_reverse hA (first σ _), add_neg_cancel]
  · intro σ hσ nz e
    rw [turn, dite_eq_left (ne hσ)] at e
    set x := (univ.filter (OddAt σ)).min' (ne hσ)
    have hx : OddAt σ x := first σ (ne hσ)
    have e1 : σ⁻¹ x = σ x := by rw [← reverse_in (.refl σ x), e]
    have two : Function.IsPeriodicPt σ 2 x := by
      change σ (σ x) = x
      rw [← e1]; simp
    have p1 : Function.minimalPeriod σ x = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp two.minimalPeriod_dvd with q | q
      · exact q
      · rw [OddAt, q] at hx; exact absurd hx (by decide)
    have fix : σ x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.mp p1
    exact nz (by rw [dterm, prod_eq_zero (mem_univ x) (by rw [fix, hA.2]), mul_zero])
  · intro σ hσ
    rw [turn, dite_eq_left (ne hσ)]
    refine mem_filter.mpr ⟨mem_univ _, fun q => q _ ((reverse_odd _ _).mpr (first σ (ne hσ)))⟩
  · intro σ hσ
    have h' : (univ.filter (OddAt (turn σ))).Nonempty := by
      rw [turn, dite_eq_left (ne hσ), same]; exact ne hσ
    have e : (univ.filter (OddAt (turn σ))).min' h' = (univ.filter (OddAt σ)).min' (ne hσ) := by
      congr 1
      rw [turn, dite_eq_left (ne hσ), same]
    change turn (turn σ) = σ
    rw [turn, dite_eq_left h', e]
    nth_rw 1 [turn]
    rw [dite_eq_left (ne hσ), reverse_reverse]

/-! Every second element of a cycle. -/

/-- The colour changes with each step of `σ`. -/
def Flips (σ : Perm ι) (χ : ι → Prop) : Prop := ∀ x, χ (σ x) ↔ ¬ χ x

omit [Fintype ι] [LinearOrder ι] in
lemma Flips.inv {χ : ι → Prop} (h : Flips σ χ) (x : ι) : χ (σ⁻¹ x) ↔ ¬ χ x := by
  have := h (σ⁻¹ x)
  rw [show σ (σ⁻¹ x) = x by simp] at this
  tauto

omit [LinearOrder ι] in
lemma Flips.even {χ : ι → Prop} (h : Flips σ χ) (x : ι) : ¬ OddAt σ x := by
  rw [oddAt_iff]
  rintro ⟨k, odd, e⟩
  have key (k : ℕ) : χ ((σ ^ k) x) ↔ (χ x ↔ Even k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih, Nat.even_add_one]; tauto
  have := key k
  rw [e] at this
  have := Nat.not_even_iff_odd.mpr odd
  tauto

/-- The smallest number of the cycle. -/
noncomputable def least (σ : Perm ι) (x : ι) : ι :=
  (univ.filter (σ.SameCycle x)).min' ⟨x, by simp [SameCycle.refl]⟩

lemma least_mem (x : ι) : σ.SameCycle x (least σ x) :=
  (mem_filter.mp (min'_mem (univ.filter (σ.SameCycle x)) _)).2

lemma least_le {x y : ι} (h : σ.SameCycle x y) : least σ x ≤ y :=
  min'_le _ _ (by simpa using h)

lemma least_eq {x y : ι} (h : σ.SameCycle x y) : least σ x = least σ y :=
  le_antisymm (least_le (h.trans (least_mem y))) (least_le (h.symm.trans (least_mem x)))

/-- The elements `m, σ²(m), σ⁴(m), …`, with the smallest number `m` of the cycle. -/
def Start (σ : Perm ι) (x : ι) : Prop := ∃ k : ℤ, (σ ^ (2 * k)) (least σ x) = x

lemma start_flips (h : ∀ x, ¬ OddAt σ x) : Flips σ (Start σ) := by
  intro x
  have key (y) (j : ℤ) (hj : (σ ^ j) (least σ y) = y) : Start σ y ↔ Even j := by
    constructor
    · rintro ⟨k, hk⟩
      by_contra odd
      have e : (σ ^ (j - 2 * k)) (least σ y) = least σ y := by
        rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, hj, zpow_neg, inv_eq_iff_eq, hk]
      have o : Odd (j - 2 * k) := (Int.not_even_iff_odd.mp odd).sub_even (even_two_mul k)
      refine h (least σ y) (oddAt_iff.mpr ⟨(j - 2 * k).natAbs, Int.natAbs_odd.mpr o, ?_⟩)
      rcases Int.natAbs_eq (j - 2 * k) with q | q
      · rw [q, zpow_natCast] at e; exact e
      · rw [q, zpow_neg, zpow_natCast, inv_eq_iff_eq] at e; exact e.symm
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rwa [two_mul]⟩
  obtain ⟨j, hj⟩ := (least_mem (σ := σ) x).symm
  have s : least σ (σ x) = least σ x := least_eq (sameCycle_apply_left.mpr (.refl _ _))
  rw [key x j hj, key (σ x) (j + 1) (by rw [s, add_comm, zpow_add, Perm.mul_apply, hj, zpow_one]),
    Int.even_add_one]

lemma start_least (x : ι) : Start σ (least σ x) :=
  ⟨0, by simp [← least_eq (least_mem (σ := σ) x)]⟩

lemma start_unique (h : ∀ x, ¬ OddAt σ x) {χ : ι → Prop} (hχ : Flips σ χ)
    (first : ∀ x, χ (least σ x)) (x : ι) : χ x ↔ Start σ x := by
  have := along (P := fun y => χ y ↔ Start σ y)
    (fun y => by rw [hχ y, start_flips h y]; tauto) (least_mem (σ := σ) x)
  exact this.mpr (iff_of_true (first x) (start_least x))

open Classical in
/-- Pair each element with the colour `χ` with the next one. -/
noncomputable def next (σ : Perm ι) (χ : ι → Prop) (x : ι) : ι := if χ x then σ x else σ⁻¹ x

omit [Fintype ι] [LinearOrder ι] in
lemma next_spec {χ : ι → Prop} (h : Flips σ χ) (x : ι) :
    next σ χ (next σ χ x) = x ∧ next σ χ x ≠ x := by
  by_cases hx : χ x
  · have e : next σ χ x = σ x := ite_eq_left hx
    have c : ¬ χ (σ x) := by rw [h]; tauto
    rw [e]
    exact ⟨by rw [next, ite_eq_right c]; simp, fun q => c (by rwa [q])⟩
  · have e : next σ χ x = σ⁻¹ x := ite_eq_right hx
    have c : χ (σ⁻¹ x) := by rwa [h.inv]
    rw [e]
    exact ⟨by rw [next, ite_eq_left c]; simp, fun q => hx (by rwa [q] at c)⟩

end Cycles

section Main
variable {n : ℕ} {R : Type*} [CommRing R]

/-- The pairing `{m, σ m}, {σ² m, σ³ m}, …` or, with the other colour, the second one. -/
noncomputable def pairing {σ : Perm (Fin (2 * n))} {χ : Fin (2 * n) → Prop} (h : Flips σ χ) :
    Pairing n :=
  ⟨Function.Involutive.toPerm (next σ χ) fun x => (next_spec h x).1, next_spec h⟩

lemma Flips.not {σ : Perm (Fin (2 * n))} {χ : Fin (2 * n) → Prop} (h : Flips σ χ) :
    Flips σ fun x => ¬ χ x := fun x => not_congr (h x)

/-- Step 3, from the permutation to the two pairings. -/
noncomputable def split (σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}) :
    Pairing n × Pairing n :=
  (pairing (start_flips σ.2), pairing (Flips.not (start_flips σ.2)))

lemma split_fst (σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}) (x) :
    (split σ).1.1 x = next σ.1 (Start σ.1) x := rfl

lemma split_snd (σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}) (x) :
    (split σ).2.1 x = next σ.1 (fun x => ¬ Start σ.1 x) x := rfl

/-- `σ` follows the first pairing on the elements with the colour, and the second one elsewhere. -/
lemma split_apply (σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}) (x) :
    (Start σ.1 x → σ.1 x = (split σ).1.1 x ∧ σ.1⁻¹ x = (split σ).2.1 x) ∧
    (¬ Start σ.1 x → σ.1 x = (split σ).2.1 x ∧ σ.1⁻¹ x = (split σ).1.1 x) := by
  rw [split_fst, split_snd]
  constructor <;> intro h <;> simp [next, h]

lemma split_injective : Function.Injective (split (n := n)) := by
  intro σ τ e
  -- The cycles are the same, since each step of one is a step of the other or a step back.
  have step (σ τ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}) (e : split σ = split τ) (x) :
      σ.1.SameCycle x (τ.1 x) := by
    have a : σ.1.SameCycle x (σ.1 x) := sameCycle_apply_right.mpr (.refl _ _)
    have b : σ.1.SameCycle x (σ.1⁻¹ x) := back _
    have hs := split_apply σ x
    have ht := split_apply τ x
    rw [← e] at ht
    by_cases p : Start σ.1 x <;> by_cases q : Start τ.1 x
    · rwa [(ht.1 q).1, ← (hs.1 p).1]
    · rwa [(ht.2 q).1, ← (hs.1 p).2]
    · rwa [(ht.1 q).1, ← (hs.2 p).2]
    · rwa [(ht.2 q).1, ← (hs.2 p).1]
  have cyc (x y) : σ.1.SameCycle x y ↔ τ.1.SameCycle x y :=
    ⟨sub (step τ σ e.symm), sub (step σ τ e)⟩
  have lst (x) : least σ.1 x = least τ.1 x :=
    le_antisymm (least_le ((cyc _ _).mpr (least_mem x))) (least_le ((cyc _ _).mp (least_mem x)))
  -- The colours both change with each step of `σ`.
  have fl : Flips σ.1 (Start τ.1) := by
    intro x
    have f := start_flips τ.2 x
    have g := (start_flips τ.2).inv x
    have hs := split_apply σ x
    have ht := split_apply τ x
    rw [← e] at ht
    by_cases p : Start σ.1 x <;> by_cases q : Start τ.1 x
    · rwa [(hs.1 p).1, ← (ht.1 q).1]
    · rwa [(hs.1 p).1, ← (ht.2 q).2]
    · rwa [(hs.2 p).1, ← (ht.1 q).2]
    · rwa [(hs.2 p).1, ← (ht.2 q).1]
  have col (x) := start_unique σ.2 fl (fun x => by rw [lst]; exact start_least x) x
  refine Subtype.ext (Equiv.ext fun x => ?_)
  have hs := split_apply σ x
  have ht := split_apply τ x
  rw [← e, col x] at ht
  by_cases p : Start σ.1 x
  · rw [(hs.1 p).1, (ht.1 p).1]
  · rw [(hs.2 p).1, (ht.2 p).1]

section Walk
variable (π ρ : Pairing n)

/-- Two steps of the walk: first with `π`, then with `ρ`. -/
def double : Perm (Fin (2 * n)) := ρ.1 * π.1

/-- The walk comes back by a step with `ρ`: it never meets `π(x)` after an even number of steps. -/
lemma walk (k : ℕ) (x) : ((double π ρ) ^ k) x ≠ π.1 x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => exact (π.2 x).2.symm
  | one => exact (ρ.2 (π.1 x)).2
  | more k ih _ =>
    intro e
    apply ih (double π ρ x)
    rw [pow_succ', pow_succ, Perm.mul_apply, Perm.mul_apply] at e
    have := congrArg (fun y => π.1 (ρ.1 y)) e
    simpa [double, (ρ.2 _).1, (π.2 _).1] using this

lemma walk_cycle (x) : ¬ (double π ρ).SameCycle x (π.1 x) := fun h => by
  obtain ⟨k, -, e⟩ := h.exists_pow_eq'
  exact walk π ρ k x e

/-- The numbers that the walk from `x` or from `π(x)` meets. -/
def Meets (x y : Fin (2 * n)) : Prop :=
  (double π ρ).SameCycle x y ∨ (double π ρ).SameCycle (π.1 x) y

open Classical in
/-- The smallest number of the walk. -/
noncomputable def base (x : Fin (2 * n)) : Fin (2 * n) :=
  (univ.filter (Meets π ρ x)).min' ⟨x, by simp [Meets, SameCycle.refl]⟩

lemma base_mem (x) : Meets π ρ x (base π ρ x) := by
  classical
  unfold base
  exact (mem_filter.mp (min'_mem (univ.filter (Meets π ρ x)) _)).2

lemma base_le {x y} (h : Meets π ρ x y) : base π ρ x ≤ y := by
  classical
  unfold base
  exact min'_le _ _ (by simpa using h)

lemma base_congr {x z} (h : ∀ y, Meets π ρ x y ↔ Meets π ρ z y) : base π ρ x = base π ρ z :=
  le_antisymm (base_le _ _ ((h _).mpr (base_mem _ _ z))) (base_le _ _ ((h _).mp (base_mem _ _ x)))

lemma base_fst (x) : base π ρ (π.1 x) = base π ρ x :=
  base_congr _ _ fun y => by unfold Meets; rw [(π.2 x).1]; exact or_comm

lemma base_double (x) : base π ρ (double π ρ x) = base π ρ x := by
  refine base_congr _ _ fun y => or_congr sameCycle_apply_left ?_
  have : double π ρ (π.1 (double π ρ x)) = π.1 x := by
    simp [double, (ρ.2 _).1, (π.2 _).1]
  rw [← this]
  exact sameCycle_apply_left.symm

lemma snd_eq (x) : ρ.1 x = double π ρ (π.1 x) := by simp [double, (π.2 x).1]

/-- The numbers that are met after an even number of steps from the smallest one. -/
def EvenStep (x : Fin (2 * n)) : Prop := (double π ρ).SameCycle (base π ρ x) x

lemma evenStep_fst (x) : EvenStep π ρ (π.1 x) ↔ ¬ EvenStep π ρ x := by
  unfold EvenStep
  rw [base_fst]
  rcases base_mem π ρ x with h | h
  · exact iff_of_false (fun q => walk_cycle π ρ x (h.trans q)) (not_not.mpr h.symm)
  · exact iff_of_true h.symm fun q => walk_cycle π ρ x (h.trans q).symm

lemma evenStep_snd (x) : EvenStep π ρ (ρ.1 x) ↔ ¬ EvenStep π ρ x := by
  rw [← evenStep_fst, snd_eq π ρ]
  unfold EvenStep
  rw [base_double]
  exact sameCycle_apply_right

open Classical in
/-- Step 3, from the two pairings to the permutation. -/
noncomputable def glue : Perm (Fin (2 * n)) where
  toFun x := if EvenStep π ρ x then π.1 x else ρ.1 x
  invFun x := if EvenStep π ρ x then ρ.1 x else π.1 x
  left_inv x := by
    by_cases h : EvenStep π ρ x
    · simp [h, evenStep_fst, (π.2 x).1]
    · simp [h, evenStep_snd, (ρ.2 x).1]
  right_inv x := by
    by_cases h : EvenStep π ρ x
    · simp [h, evenStep_snd, (ρ.2 x).1]
    · simp [h, evenStep_fst, (π.2 x).1]

lemma glue_in {x} (h : EvenStep π ρ x) : glue π ρ x = π.1 x ∧ (glue π ρ)⁻¹ x = ρ.1 x :=
  ⟨ite_eq_left h, ite_eq_left h⟩

lemma glue_out {x} (h : ¬ EvenStep π ρ x) : glue π ρ x = ρ.1 x ∧ (glue π ρ)⁻¹ x = π.1 x :=
  ⟨ite_eq_right h, ite_eq_right h⟩

lemma glue_flips : Flips (glue π ρ) (EvenStep π ρ) := by
  intro x
  by_cases h : EvenStep π ρ x
  · rw [(glue_in π ρ h).1, evenStep_fst]
  · rw [(glue_out π ρ h).1, evenStep_snd]

/-- The smallest number of a cycle is the start of the walk. -/
lemma glue_least (x) : EvenStep π ρ (least (glue π ρ) x) := by
  have fwd (y) : (glue π ρ).SameCycle y (glue π ρ y) := sameCycle_apply_right.mpr (.refl _ _)
  have bwd (y) : (glue π ρ).SameCycle y ((glue π ρ)⁻¹ y) :=
    back _
  have s1 (y) : (glue π ρ).SameCycle y (π.1 y) := by
    by_cases h : EvenStep π ρ y
    · rw [← (glue_in π ρ h).1]; exact fwd y
    · rw [← (glue_out π ρ h).2]; exact bwd y
  have s2 (y) : (glue π ρ).SameCycle y (ρ.1 y) := by
    by_cases h : EvenStep π ρ y
    · rw [← (glue_in π ρ h).2]; exact bwd y
    · rw [← (glue_out π ρ h).1]; exact fwd y
  have s3 {y z} (h : Meets π ρ y z) : (glue π ρ).SameCycle y z :=
    have t {u v} := sub (σ := glue π ρ) (τ := double π ρ) (x := u) (y := v)
      fun u => (s1 u).trans (s2 _)
    h.elim t fun q => (s1 y).trans (t q)
  have const : base π ρ (least (glue π ρ) x) = base π ρ x := by
    have := along (σ := glue π ρ) (P := fun y => base π ρ y = base π ρ x) (fun y => by
      by_cases h : EvenStep π ρ y
      · rw [(glue_in π ρ h).1, base_fst]
      · rw [(glue_out π ρ h).1, snd_eq π ρ, base_double, base_fst]) (least_mem x)
    exact this.mp rfl
  have eq : base π ρ (least (glue π ρ) x) = least (glue π ρ) x := by
    refine le_antisymm (base_le _ _ (.inl (.refl _ _))) ?_
    rw [const]
    exact least_le (s3 (base_mem π ρ x))
  unfold EvenStep
  rw [eq]

end Walk

/-- Step 3. The pairs of pairings correspond to the permutations with even cycles. -/
theorem split_bijective : Function.Bijective (split (n := n)) := by
  refine ⟨split_injective, fun ⟨π, ρ⟩ => ?_⟩
  let σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x} := ⟨glue π ρ, (glue_flips π ρ).even⟩
  have col (x) := start_unique σ.2 (glue_flips π ρ) (glue_least π ρ) x
  refine ⟨σ, Prod.ext (Subtype.ext (Equiv.ext fun x => ?_)) (Subtype.ext (Equiv.ext fun x => ?_))⟩
  · have h := split_apply σ x
    rw [← col x] at h
    by_cases p : EvenStep π ρ x
    · rw [← (h.1 p).1]; exact (glue_in π ρ p).1
    · rw [← (h.2 p).2]; exact (glue_out π ρ p).2
  · have h := split_apply σ x
    rw [← col x] at h
    by_cases p : EvenStep π ρ x
    · rw [← (h.1 p).2]; exact (glue_in π ρ p).2
    · rw [← (h.2 p).1]; exact (glue_out π ρ p).1

/-- Step 4. The product of the two terms is the term of the permutation. -/
theorem signs {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : Alternating A)
    (σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}) :
    term A (normal (split σ).1) * term A (normal (split σ).2) = dterm A σ.1 := by
  classical
  set π := (split σ).1
  have fl := start_flips σ.2
  have hw := (normal_spec π).1
  -- Write the pairs of `π` such that each begins with an element `m, σ² m, …` of a cycle.
  let ε : Fin n → Perm (Fin 2) := fun k => if Start σ.1 (normal π (k, 0)) then 1 else swap 0 1
  let c : Word n := (prodCongrRight ε).trans (normal π)
  have c0 (k) : Start σ.1 (c (k, 0)) ∧ π.1 (c (k, 0)) = c (k, 1) := by
    by_cases h : Start σ.1 (normal π (k, 0))
    · have a (r) : c (k, r) = normal π (k, r) := by simp [c, ε, h]
      rw [a, a]; exact ⟨h, hw k⟩
    · have a : c (k, 0) = normal π (k, 1) := by simp [c, ε, h]
      have b : c (k, 1) = normal π (k, 0) := by simp [c, ε, h]
      rw [a, b, ← hw k, (π.2 _).1]
      refine ⟨?_, rfl⟩
      rw [← ((split_apply σ _).2 h).2, fl.inv]
      exact h
  have s0 (k) : σ.1 (c (k, 0)) = c (k, 1) := by
    rw [((split_apply σ _).1 (c0 k).1).1]; exact (c0 k).2
  have w1 : Writes c π := fun k => (c0 k).2
  have w2 : Writes (c.trans σ.1) (split σ).2 := by
    intro k
    change (split σ).2.1 (σ.1 (c (k, 0))) = σ.1 (c (k, 1))
    rw [s0]
    refine ((split_apply σ _).2 ?_).1.symm
    rw [← s0, fl]
    exact not_not.mpr (c0 k).1
  rw [← term_writes hA w1, ← term_writes hA w2, term, term, dterm]
  have s : sign (slot.symm.trans (c.trans σ.1)) = sign σ.1 * sign (slot.symm.trans c) := by
    rw [← Perm.sign_mul]; rfl
  have p : ∏ i, A i (σ.1 i) =
      (∏ k, A (c (k, 0)) (c (k, 1))) * ∏ k, A (σ.1 (c (k, 0))) (σ.1 (c (k, 1))) := by
    rw [← Equiv.prod_comp c, Fintype.prod_prod_type, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by rw [Fin.prod_univ_two, s0]
  have one : ((sign (slot.symm.trans c) : ℤ) : R) * ((sign (slot.symm.trans c) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [s, p]
  simp only [Equiv.trans_apply]
  push_cast
  linear_combination ((sign σ.1 : ℤ) : R) * (∏ k, A (c (k, 0)) (c (k, 1))) *
    (∏ k, A (σ.1 (c (k, 0))) (σ.1 (c (k, 1)))) * one

/-- comb.matchings.pfaffian.proof-by-pairs-of-matchings. The square of the Pfaffian of an
alternating matrix over a commutative ring is the determinant. -/
theorem pfaffian_sq {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : Alternating A) :
    Pf A ^ 2 = A.det := by
  classical
  calc
    Pf A ^ 2 = ∑ p : Pairing n × Pairing n, term A (normal p.1) * term A (normal p.2) := by
      rw [sq, Pf, sum_mul_sum, Fintype.sum_prod_type]
    _ = ∑ σ : {σ : Perm (Fin (2 * n)) // ∀ x, ¬ OddAt σ x}, dterm A σ.1 :=
      (Fintype.sum_bijective split split_bijective _ _ fun σ => (signs hA σ).symm).symm
    _ = _ := by
      rw [det_even hA]
      exact (sum_subtype _ (fun σ => by simp) _).symm

end Main
end Arche.Lessons.GeneralMatchings.PfaffianPairs
