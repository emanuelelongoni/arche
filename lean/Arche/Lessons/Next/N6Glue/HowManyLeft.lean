import Arche.Lessons.Next.N6Glue.TwoIsFive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Setting `a` and `b` equal in the natural numbers, for `a < b`, leaves exactly `b` elements; in the
integers it leaves `b - a`. The powers of `10` modulo `m`, and the decimal expansion of `1/148`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.HowManyLeft

open TwoIsFive (Stop pair pair_iff)
open Filter Topology

/-- The smallest congruence on `(M, +)` with `a ≈ b`. -/
def glue {M : Type*} [AddMonoid M] (a b : M) : AddCon M := addConGen fun x y => x = a ∧ y = b

theorem glue_rel {M : Type*} [AddMonoid M] (a b : M) : glue a b a b :=
  AddCon.le_addConGen _ _ ⟨rfl, rfl⟩

theorem glue_le {M : Type*} [AddMonoid M] {a b : M} {c : AddCon M} (h : c a b) : glue a b ≤ c := by
  refine AddCon.addConGen_le.mpr ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact h

/-! ### Step 1: exactly `b` classes -/

section Naturals
variable {a b : ℕ}

/-- Every number is related to a number below `b`. -/
theorem below (hab : a < b) (n : ℕ) : ∃ r < b, glue a b r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < b
    · exact ⟨n, h, (glue a b).refl n⟩
    · -- `n - d ≈ n` with `d = b - a`.
      have step : glue a b (a + (n - b)) (b + (n - b)) := (glue a b).add (glue_rel a b) ((glue a b).refl _)
      rw [show a + (n - b) = n - (b - a) by omega, show b + (n - b) = n by omega] at step
      obtain ⟨r, hr, hrel⟩ := ih (n - (b - a)) (by omega)
      exact ⟨r, hr, (glue a b).trans hrel step⟩

/-- The homomorphism to the pairs has equal values at related numbers. -/
theorem same_pair (hab : a < b) {m n : ℕ} (h : glue a b m n) :
    min m a = min n a ∧ m % (b - a) = n % (b - a) := by
  have inside : glue a b ≤ AddCon.ker (pair a (b - a)) := glue_le <| (pair_iff _ _ _ _).mpr
    ⟨by omega, by rw [← Nat.add_mod_right a (b - a), show a + (b - a) = b by omega]⟩
  exact (pair_iff _ _ _ _).mp (inside h)

/-- Two numbers below `b` with the same value are equal. -/
theorem separated (hab : a < b) {n n' : ℕ} (lt : n < n') (hn' : n' < b)
    (h : min n a = min n' a ∧ n % (b - a) = n' % (b - a)) : False := by
  have divides : b - a ∣ n' - n := (Nat.modEq_iff_dvd' lt.le).mp h.2
  have far : b - a ≤ n' - n := Nat.le_of_dvd (by omega) divides
  have : n < a := by omega
  have := h.1
  omega

theorem classes (hab : a < b) : Function.Bijective fun i : Fin b => (glue a b).mk' i.val := by
  constructor
  · intro i j h
    have same := same_pair hab ((AddCon.eq _).mp h)
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact (separated hab lt j.2 same).elim
    · exact Fin.ext eq
    · exact (separated hab gt i.2 ⟨same.1.symm, same.2.symm⟩).elim
  · intro c
    obtain ⟨n, rfl⟩ := AddCon.mk'_surjective c
    obtain ⟨r, hr, h⟩ := below hab n
    exact ⟨⟨r, hr⟩, (AddCon.eq _).mpr h⟩

/-! ### Step 3: when the quotient is a group -/

/-- For `a = 0` the quotient is `ℤ/b`. -/
theorem cyclic (hb : 0 < b) : Nonempty ((glue 0 b).Quotient ≃+ ZMod b) := by
  have : NeZero b := ⟨hb.ne'⟩
  let r : ℕ →+ ZMod b := Nat.castAddMonoidHom (ZMod b)
  have inside : glue 0 b ≤ AddCon.ker r := glue_le (by
    change ((0 : ℕ) : ZMod b) = (b : ZMod b)
    rw [Nat.cast_zero, ZMod.natCast_self])
  let t : (glue 0 b).Quotient →+ ZMod b := AddCon.lift _ r inside
  refine ⟨AddEquiv.ofBijective t ⟨fun p q h => ?_, fun z => ⟨(glue 0 b).mk' z.val, ?_⟩⟩⟩
  · obtain ⟨i, rfl⟩ := (classes hb).2 p
    obtain ⟨j, rfl⟩ := (classes hb).2 q
    have : i.val % b = j.val % b := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
    exact congrArg (glue 0 b).mk' this
  · exact ZMod.natCast_zmod_val z

/-- If `a > 0`, the class of `0` is `{0}`. -/
theorem zero_alone (hab : a < b) (ha : 0 < a) {n : ℕ} (h : glue a b n 0) : n = 0 := by
  have := (same_pair hab h).1
  omega

theorem group_iff (hab : a < b) :
    (∀ p : (glue a b).Quotient, ∃ p', p + p' = 0 ∧ p' + p = 0) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨p', hp, _⟩ := h ((glue a b).mk' 1)
    obtain ⟨c, rfl⟩ := AddCon.mk'_surjective p'
    have := zero_alone hab (by omega) ((AddCon.eq _).mp hp : glue a b (1 + c) 0)
    omega
  · rintro rfl p
    obtain ⟨e⟩ := cyclic hab
    exact ⟨e.symm (-e p), e.injective (by simp), e.injective (by simp)⟩

end Naturals

/-! ### Step 2: the integers -/

/-- `a = b` is the same request as `b - a = 0`. -/
theorem glueInt_iff (a b x y : ℤ) : glue a b x y ↔ b - a ∣ y - x := by
  constructor
  · intro h
    let c : AddCon ℤ :=
      { r := fun x y => b - a ∣ y - x
        iseqv := ⟨fun x => by simp, fun {x y} h => by rw [← neg_sub y x]; exact h.neg_right,
          fun {x y z} h h' => by simpa using dvd_add h' h⟩
        add' := fun {w x y z} h h' => by
          have := dvd_add h h'
          rwa [show x - w + (z - y) = x + z - (w + y) by ring] at this }
    exact glue_le (c := c) (dvd_refl (b - a)) h
  · rintro ⟨n, hn⟩
    -- `0 ≈ b - a`, hence `0 ≈ (b - a) n`.
    have start : glue a b 0 (b - a) := by
      have := (glue a b).add (glue_rel a b) ((glue a b).refl (-a))
      rwa [add_neg_cancel, ← sub_eq_add_neg] at this
    have many := (glue a b).add ((glue a b).zsmul n start) ((glue a b).refl x)
    rwa [smul_zero, zero_add, smul_eq_mul, mul_comm, ← hn, sub_add_cancel] at many

theorem integers {a b : ℕ} (hab : a < b) :
    Nonempty ((glue (a : ℤ) b).Quotient ≃+ ZMod (b - a)) := by
  let r : ℤ →+ ZMod (b - a) := Int.castAddHom _
  have kernel (x y : ℤ) : r x = r y ↔ glue (a : ℤ) b x y := by
    rw [glueInt_iff, ← Nat.cast_sub hab.le]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub x y (b - a)
  let t : (glue (a : ℤ) b).Quotient →+ ZMod (b - a) := AddCon.lift _ r fun {x y} h => (kernel x y).mpr h
  refine ⟨AddEquiv.ofBijective t ⟨fun p q h => ?_, fun z => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := AddCon.mk'_surjective p
    obtain ⟨y, rfl⟩ := AddCon.mk'_surjective q
    exact (AddCon.eq _).mpr ((kernel x y).mp h)
  · obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(glue (a : ℤ) b).mk' x, rfl⟩

/-! ### Step 4: powers of ten -/

/-- `n ↦ 10 ^ n`, from the numbers with addition to the classes modulo `m` with multiplication. -/
def powers (m : ℕ) : ℕ →+ Additive (ZMod m) where
  toFun n := .ofMul (10 ^ n)
  map_zero' := congrArg Additive.ofMul (pow_zero 10)
  map_add' i j := congrArg Additive.ofMul (pow_add 10 i j)

theorem factors_iff (m a b : ℕ) :
    (∃ t : (glue a b).Quotient →+ Additive (ZMod m), t.comp (glue a b).mk' = powers m) ↔
      (m : ℤ) ∣ 10 ^ b - 10 ^ a := by
  have value : powers m a = powers m b ↔ (m : ℤ) ∣ 10 ^ b - 10 ^ a := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact Additive.ofMul.injective.eq_iff
  rw [← value]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    exact congrArg t ((AddCon.eq _).mpr (glue_rel a b))
  · intro h
    exact ⟨AddCon.lift _ (powers m) (glue_le h), AddCon.lift_comp_mk' _⟩

theorem remainder_circle (n : ℕ) : 10 ^ (n + 5) % 148 = 10 ^ (n + 2) % 148 := by
  rw [pow_add, pow_add _ n 2, Nat.mul_mod, Nat.mul_mod _ (10 ^ 2),
    show 10 ^ 5 % 148 = 10 ^ 2 % 148 by decide]

/-- The remainders from the second on are `100, 112, 84` in turn. -/
theorem remainder_values (k : ℕ) : 10 ^ (3 * k + 2) % 148 = 100 ∧ 10 ^ (3 * k + 3) % 148 = 112 ∧
    10 ^ (3 * k + 4) % 148 = 84 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · exact (remainder_circle (3 * k)).trans ih.1
    · exact (remainder_circle (3 * k + 1)).trans ih.2.1
    · exact (remainder_circle (3 * k + 2)).trans ih.2.2

theorem smallest (a b : ℕ) (hab : a < b) :
    (148 : ℤ) ∣ 10 ^ b - 10 ^ a → 2 ≤ a ∧ 5 ≤ b := by
  intro h
  have same : 10 ^ a % 148 = 10 ^ b % 148 := by
    refine (Nat.modEq_iff_dvd (n := 148)).mpr ?_
    push_cast
    exact h
  -- `1` and `10` do not come back, and `100, 112, 84` are different.
  have cases (n : ℕ) : n = 0 ∨ n = 1 ∨ ∃ k, n = 3 * k + 2 ∨ n = 3 * k + 3 ∨ n = 3 * k + 4 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · omega
    · exact .inr (.inr ⟨(n - 2) / 3, by omega⟩)
  have late (n : ℕ) (hn : 2 ≤ n) :
      10 ^ n % 148 = 100 ∨ 10 ^ n % 148 = 112 ∨ 10 ^ n % 148 = 84 := by
    obtain rfl | rfl | ⟨k, rfl | rfl | rfl⟩ := cases n
    · omega
    · omega
    · exact .inl (remainder_values k).1
    · exact .inr (.inl (remainder_values k).2.1)
    · exact .inr (.inr (remainder_values k).2.2)
  have ha : 2 ≤ a := by
    by_contra small
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · obtain rfl | hb : b = 1 ∨ 2 ≤ b := by omega
      · revert same; decide
      · have := late b hb
        rw [← same] at this
        revert this; decide
    · have := late b (by omega)
      rw [← same] at this
      revert this; decide
  refine ⟨ha, ?_⟩
  by_contra small
  have : (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by omega
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := this <;> revert same <;> decide

/-- The digits in the division `1 : 148`: the remainder `r` before a digit gives the digit
`10 r / 148`, and the remainders are the powers of `10`. -/
def digit (n : ℕ) : ℕ := 10 * (10 ^ n % 148) / 148

theorem division (n : ℕ) : 10 * (10 ^ n % 148) = 148 * digit n + 10 ^ (n + 1) % 148 := by
  have : 10 ^ (n + 1) % 148 = 10 * (10 ^ n % 148) % 148 := by
    rw [pow_succ, mul_comm, Nat.mul_mod_mod]
  rw [this]
  exact (Nat.div_add_mod _ 148).symm

theorem digits : digit 0 = 0 ∧ digit 1 = 0 ∧
    ∀ k, digit (3 * k + 2) = 6 ∧ digit (3 * k + 3) = 7 ∧ digit (3 * k + 4) = 5 := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  obtain ⟨h₂, h₃, h₄⟩ := remainder_values k
  simp only [digit, h₂, h₃, h₄]
  decide

/-- What is left after `n` digits. -/
theorem partial_sum (n : ℕ) : ∑ i ∈ Finset.range n, (digit i : ℝ) / 10 ^ (i + 1) =
    1 / 148 - ((10 ^ n % 148 : ℕ) : ℝ) / 148 / 10 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have step : (10 : ℝ) * ((10 ^ n % 148 : ℕ) : ℝ) =
        148 * digit n + ((10 ^ (n + 1) % 148 : ℕ) : ℝ) := by exact_mod_cast division n
    have rest : ((10 ^ (n + 1) % 148 : ℕ) : ℝ) =
        10 * ((10 ^ n % 148 : ℕ) : ℝ) - 148 * digit n := by linarith
    rw [Finset.sum_range_succ, ih, rest, pow_succ]
    field_simp
    ring

theorem expansion : HasSum (fun n => (digit n : ℝ) / 10 ^ (n + 1)) (1 / 148) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by positivity]
  simp only [partial_sum]
  have small : Tendsto (fun n : ℕ => ((10 ^ n % 148 : ℕ) : ℝ) / 148 / 10 ^ n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num))
    rw [one_div, inv_pow, ← one_div]
    have : ((10 ^ n % 148 : ℕ) : ℝ) ≤ 148 := by exact_mod_cast (Nat.mod_lt _ (by norm_num)).le
    gcongr
    exact (div_le_one (by norm_num)).mpr this
  simpa using tendsto_const_nhds.sub small

/-- Certifies `x.cat.glue.how-many-left.solution`: parts (a) to (d). -/
theorem howManyLeft {a b : ℕ} (hab : a < b) :
    -- (a) The classes of `0, …, b - 1` are all classes, and they are different.
    (Function.Bijective (fun i : Fin b => (glue a b).mk' i.val) ∧ Nat.card (glue a b).Quotient = b) ∧
    -- (b) The group.
    (Nonempty ((glue (a : ℤ) b).Quotient ≃+ ZMod (b - a)) ∧
      Nat.card (glue (a : ℤ) b).Quotient = b - a) ∧
    -- (c) The quotient in (a) is a group exactly if `a = 0`, and then it is `ℤ/b`.
    (((∀ p : (glue a b).Quotient, ∃ p', p + p' = 0 ∧ p' + p = 0) ↔ a = 0) ∧
      (a = 0 → Nonempty ((glue a b).Quotient ≃+ ZMod b))) ∧
    -- (d) The powers of `10`.
    ((∀ m : ℕ, 1 ≤ m →
        ((∃ t : (glue a b).Quotient →+ Additive (ZMod m),
            ∀ n, t ((glue a b).mk' n) = .ofMul (10 ^ n)) ↔ (m : ℤ) ∣ 10 ^ b - 10 ^ a)) ∧
      ((148 : ℤ) ∣ 10 ^ b - 10 ^ a → 2 ≤ a ∧ 5 ≤ b) ∧ (148 : ℤ) ∣ 10 ^ 5 - 10 ^ 2 ∧
      (List.range 6).map (fun n => 10 ^ n % 148) = [1, 10, 100, 112, 84, 100] ∧
      (∀ n, digit n < 10 ∧ 10 * (10 ^ n % 148) = 148 * digit n + 10 ^ (n + 1) % 148) ∧
      (digit 0 = 0 ∧ digit 1 = 0 ∧
        ∀ k, digit (3 * k + 2) = 6 ∧ digit (3 * k + 3) = 7 ∧ digit (3 * k + 4) = 5) ∧
      HasSum (fun n => (digit n : ℝ) / 10 ^ (n + 1)) (1 / 148)) := by
  refine ⟨⟨classes hab, ?_⟩, ⟨integers hab, ?_⟩, ⟨group_iff hab, ?_⟩, fun m _ => ?_, smallest a b hab,
    by norm_num, by decide, fun n => ⟨?_, division n⟩, digits, expansion⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ (classes hab)), Nat.card_eq_fintype_card, Fintype.card_fin]
  · obtain ⟨e⟩ := integers hab
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  · rintro rfl
    exact cyclic hab
  · rw [← factors_iff m a b]
    exact exists_congr fun t => ⟨fun h => AddMonoidHom.ext h, fun h => DFunLike.congr_fun h⟩
  · have := Nat.mod_lt (10 ^ n) (show 148 > 0 by norm_num)
    unfold digit
    omega

end Arche.Lessons.Next.N6Glue.HowManyLeft
