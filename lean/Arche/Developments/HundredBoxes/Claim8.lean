import Arche.Lessons.Permutations.CycleOfAPoint

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim8

/-!
Certificate for the claim `m8` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the problem "Only the even ones".
-/

open Equiv Finset Function Arche.Lessons.Permutations

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc (s : Perm X) (x : X) : Finset X := {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles (s : Perm X) : Finset (Finset X) := univ.image (cyc s)

theorem mem_cyc (s : Perm X) (x y : X) : y ∈ cyc s x ↔ s.SameCycle x y := by simp [cyc]

theorem cyc_eq_iff (s : Perm X) (x y : X) : cyc s x = cyc s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    rw [← mem_cyc, h, mem_cyc]
  · intro h
    ext z
    rw [mem_cyc, mem_cyc]
    exact ⟨h.symm.trans, h.trans⟩

/-- The length of the cycle through `x` is the number of steps until the first return to `x`. -/
theorem card_cyc (s : Perm X) (x : X) : #(cyc s x) = minimalPeriod s x := by
  have hp : 0 < minimalPeriod s x :=
    minimalPeriod_pos_of_mem_periodicPts (s.injective.mem_periodicPts x)
  have h : cyc s x = (range (minimalPeriod s x)).image fun i => s^[i] x := by
    ext y
    simp only [mem_cyc, mem_image, mem_range]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨i % minimalPeriod s x, Nat.mod_lt _ hp, by
        rw [iterate_mod_minimalPeriod_eq, Perm.coe_pow]⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  rw [h, card_image_of_injOn, card_range]
  intro i hi j hj e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.1 hi) (mem_range.1 hj)).1 e

theorem cyc_pos (s : Perm X) (x : X) : 0 < #(cyc s x) :=
  card_pos.2 ⟨x, (mem_cyc _ _ _).2 (Perm.SameCycle.refl _ _)⟩

/-- All lengths of the cycle of one point `x` are equally frequent. -/
theorem uniform (x : X) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card X) :
    #{s : Perm X | #(cyc s x) = k} = (Fintype.card X - 1).factorial := by
  simp only [card_cyc]
  exact CycleOfAPoint.uniformLength x hk hle

/-- Each cycle of length `k` has `k` points. -/
theorem points (s : Perm X) (k : ℕ) :
    #{x | #(cyc s x) = k} = k * #{C ∈ cycles s | #C = k} := by
  rw [card_eq_sum_card_fiberwise (f := cyc s) (t := {C ∈ cycles s | #C = k}), mul_comm,
    ← smul_eq_mul, ← sum_const]
  · refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC, hk⟩ := mem_filter.1 hC
    obtain ⟨z, _, rfl⟩ := mem_image.1 hC
    rw [← hk]
    congr 1
    ext x
    rw [mem_filter, mem_filter, mem_cyc, cyc_eq_iff]
    refine ⟨fun h => h.2.symm, fun h => ⟨⟨mem_univ _, ?_⟩, h.symm⟩⟩
    rw [(cyc_eq_iff _ _ _).2 h]
  · intro x hx
    exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x), (mem_filter.1 hx).2⟩)

/-- An exchange of two points outside the cycle of `a` does not change this cycle. -/
theorem cyc_mul_swap (s : Perm X) (a u v : X) (hu : u ∉ cyc s a) (hv : v ∉ cyc s a) :
    cyc (s * swap u v) a = cyc s a := by
  have step : ∀ i : ℕ, (s * swap u v)^[i] a = s^[i] a := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have h : s^[i] a ∈ cyc s a :=
        (mem_cyc _ _ _).2 ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
      rw [iterate_succ_apply', iterate_succ_apply', ih, Perm.mul_apply,
        swap_apply_of_ne_of_ne (fun e => hu (by rw [← e]; exact h))
          (fun e => hv (by rw [← e]; exact h))]
  ext y
  rw [mem_cyc, mem_cyc]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨i, by rw [zpow_natCast, Perm.coe_pow, Perm.coe_pow, step]⟩
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨i, by rw [zpow_natCast, Perm.coe_pow, Perm.coe_pow, step]⟩

/-- If at least two points are left, one half of the permutations in which `a` lies on a cycle of
length `k` is even. -/
theorem half (a : X) (k : ℕ) (hk : 1 ≤ k) (hle : k + 2 ≤ Fintype.card X) :
    2 * #{s : Perm X | Perm.sign s = 1 ∧ #(cyc s a) = k} = (Fintype.card X - 1).factorial := by
  -- two different points outside a set with `k` points
  have pick : ∀ S : Finset X, ∃ q : X × X, #S = k → q.1 ∉ S ∧ q.2 ∉ S ∧ q.1 ≠ q.2 := by
    intro S
    by_cases h : #S = k
    · have : 1 < #Sᶜ := by rw [card_compl]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 this
      exact ⟨(u, v), fun _ => ⟨mem_compl.1 hu, mem_compl.1 hv, huv⟩⟩
    · exact ⟨(a, a), fun h' => absurd h' h⟩
  choose q hq using pick
  let f : Perm X → Perm X := fun s => s * swap (q (cyc s a)).1 (q (cyc s a)).2
  have fcyc : ∀ s, #(cyc s a) = k → cyc (f s) a = cyc s a := fun s h =>
    cyc_mul_swap s a _ _ (hq _ h).1 (hq _ h).2.1
  have ff : ∀ s, #(cyc s a) = k → f (f s) = s := fun s h => by
    change f s * swap (q (cyc (f s) a)).1 (q (cyc (f s) a)).2 = s
    rw [fcyc s h, mul_assoc, swap_mul_self, mul_one]
  have fsign : ∀ s, #(cyc s a) = k → Perm.sign (f s) = -Perm.sign s := fun s h => by
    rw [Perm.sign_mul, Perm.sign_swap (hq _ h).2.2, mul_neg_one]
  have hodd : ∀ s : Perm X, ¬ Perm.sign s = 1 ↔ Perm.sign s = -1 := fun s => by
    rcases Int.units_eq_one_or (Perm.sign s) with h | h <;> rw [h] <;> decide
  have eq : #{s : Perm X | #(cyc s a) = k ∧ Perm.sign s = 1} =
      #{s : Perm X | #(cyc s a) = k ∧ ¬ Perm.sign s = 1} := by
    refine card_nbij' f f (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · have h := (mem_filter.1 hs).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [fcyc s h.1, h.1], by
        rw [hodd, fsign s h.1, h.2]⟩)
    · have h := (mem_filter.1 hs).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [fcyc s h.1, h.1], by
        rw [fsign s h.1, (hodd s).1 h.2, neg_neg]⟩)
    · exact ff s (mem_filter.1 hs).2.1
    · exact ff s (mem_filter.1 hs).2.1
  have all := card_filter_add_card_filter_not (s := ({s : Perm X | #(cyc s a) = k} : Finset _))
    (fun s => Perm.sign s = 1)
  rw [filter_filter, filter_filter, uniform a hk (by omega), ← eq] at all
  simp only [and_comm (a := Perm.sign _ = 1)]
  omega

/-- If at most one point is left, a permutation in which `a` lies on a cycle of length `k` has no
other cycle with more than one point, and so its sign is the sign of a cycle of length `k`. -/
theorem sign_of_long (s : Perm X) (a : X) (h : Fintype.card X ≤ #(cyc s a) + 1) :
    Perm.sign s = -(-1) ^ #(cyc s a) := by
  have fixed : ∀ y, y ∉ cyc s a → s y = y := by
    intro y hy
    have h1 : s y ∉ cyc s a := by
      rw [mem_cyc, Perm.sameCycle_apply_right, ← mem_cyc]
      exact hy
    have h2 : #(cyc s a)ᶜ ≤ 1 := by rw [card_compl]; omega
    exact card_le_one.1 h2 _ (mem_compl.2 h1) _ (mem_compl.2 hy)
  by_cases ha : s a = a
  · have hs : s = 1 := by
      ext y
      by_cases hy : y ∈ cyc s a
      · have := (((mem_cyc _ _ _).1 hy).apply_eq_self_iff).1 ha
        exact this
      · exact fixed y hy
    have h1 : #(cyc s a) = 1 := by rw [card_cyc, minimalPeriod_eq_one_iff_isFixedPt]; exact ha
    rw [h1, hs, Perm.sign_one]
    decide
  · have hc : s.IsCycle := ⟨a, ha, fun y hy => by
      by_contra h
      exact hy (fixed y (mt (mem_cyc _ _ _).1 h))⟩
    have hsupp : s.supportFinset = cyc s a := by
      ext y
      rw [Perm.mem_supportFinset_iff, mem_cyc]
      exact ((Perm.isCycle_iff_sameCycle ha).1 hc).symm
    rw [hc.sign, hsupp]

/-- The number of all cycles of length `k` of all even permutations together. -/
def evenCycles (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : ℕ :=
  ∑ s : Perm X with Perm.sign s = 1, #{C ∈ cycles s | #C = k}

/-- Count the pairs of an even permutation and a point on a cycle of length `k` in two ways. -/
theorem pairs (k : ℕ) :
    k * evenCycles X k = ∑ a : X, #{s : Perm X | Perm.sign s = 1 ∧ #(cyc s a) = k} := by
  rw [evenCycles, mul_sum]
  simp only [← points]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Perm.sign s = 1 <;> simp [h]

/-- The claim `m8`. -/
theorem certificate :
    (∀ (X : Type*) [Fintype X] [DecidableEq X], 2 ≤ Fintype.card X →
      -- the number of even permutations
      (#{s : Perm X | Perm.sign s = 1} : ℚ) = (Fintype.card X).factorial / 2 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card X →
        -- at least two points are left
        (k + 2 ≤ Fintype.card X →
          (evenCycles X k : ℚ) = (Fintype.card X).factorial / 2 / k) ∧
        -- at most one point is left
        ((k + 1 = Fintype.card X ∨ k = Fintype.card X) →
          (Odd k → (evenCycles X k : ℚ) = 2 * ((Fintype.card X).factorial / 2) / k) ∧
          (Even k → evenCycles X k = 0))) ∧
    -- the even permutations of three points have 5 cycles together
    ∑ s : Perm (Fin 3) with Perm.sign s = 1, #(cycles s) = 5 := by
  refine ⟨fun X _ _ hX => ⟨?_, fun k hk hle => ?_⟩, by decide +kernel⟩
  · have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 hX
    have h := two_mul_card_alternatingGroup (α := X)
    rw [Fintype.card_perm] at h
    have e : Fintype.card (alternatingGroup X) = #{s : Perm X | Perm.sign s = 1} :=
      Fintype.card_of_subtype _ fun s => by simp [Perm.mem_alternatingGroup]
    rw [e] at h
    rw [eq_div_iff two_ne_zero, ← h]
    push_cast
    ring
  have hk0 : (k : ℚ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have hp := pairs (X := X) k
  refine ⟨fun h => ?_, fun h => ⟨fun ho => ?_, fun he => ?_⟩⟩
  · have h2 : 2 * (k * evenCycles X k) = (Fintype.card X).factorial := by
      rw [hp, mul_sum]
      simp only [half _ k hk h]
      rw [sum_const, card_univ, smul_eq_mul, Nat.mul_factorial_pred (by omega)]
    rw [← h2]
    push_cast
    field_simp
  · have h2 : k * evenCycles X k = (Fintype.card X).factorial := by
      rw [hp, ← Nat.mul_factorial_pred (show Fintype.card X ≠ 0 by omega), ← smul_eq_mul,
        ← card_univ, ← sum_const]
      refine sum_congr rfl fun a _ => ?_
      rw [card_univ, ← uniform a hk hle]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.2, fun e => ⟨?_, e⟩⟩
      rw [sign_of_long s a (by omega), e, ho.neg_one_pow, neg_neg]
    rw [← h2]
    push_cast
    field_simp
  · have h2 : k * evenCycles X k = 0 := by
      rw [hp]
      refine sum_eq_zero fun a _ => ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro s _ ⟨h1, e⟩
      rw [sign_of_long s a (by omega), e, he.neg_one_pow] at h1
      exact absurd h1 (by decide)
    exact (Nat.mul_eq_zero.1 h2).resolve_left (by omega)

end Arche.Developments.HundredBoxes.Claim8
