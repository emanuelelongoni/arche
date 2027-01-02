import Mathlib

/-!
# Solutions of the exercises on binary operations
-/

namespace Arche.Lessons.Sol.L1.B10

/-! ## Exercise 1 -/

/-- Atom `x.grp.foundations.binary-operations.01.solution`. -/
theorem ex01_which_rules_are_operations :
    -- (a) on ℚ: no operation is division, since 1 / 0 has no value
    (¬ ∃ f : ℚ → ℚ → ℚ, ∀ a b, f a b * b = a) ∧
    -- (b) on ℚ \ {0}: binary operation
    (∃ f : {q : ℚ // q ≠ 0} → {q : ℚ // q ≠ 0} → {q : ℚ // q ≠ 0},
      ∀ a b, (f a b).1 = a.1 / b.1) ∧
    -- (c) on ℕ: the value leaves the set
    ((1 : ℤ) - 2 = -1 ∧ ¬ ∃ f : ℕ → ℕ → ℕ, ∀ a b, (f a b : ℤ) = (a : ℤ) - (b : ℤ)) ∧
    -- (d) on the positive integers: binary operation
    (∃ f : ℕ+ → ℕ+ → ℕ+, ∀ a b, (f a b : ℕ) = (a : ℕ) ^ (b : ℕ)) ∧
    -- (e) on ℤ no, on ℚ yes
    (((0 : ℚ) + 1) / 2 = 1 / 2 ∧ (¬ ∃ z : ℤ, (z : ℚ) = ((0 : ℚ) + 1) / 2) ∧
      ¬ ∃ f : ℤ → ℤ → ℤ, ∀ a b, (f a b : ℚ) = ((a : ℚ) + b) / 2) ∧
    (∃ f : ℚ → ℚ → ℚ, ∀ a b, f a b = (a + b) / 2) ∧
    -- (f) the dot product takes values in ℝ
    ((¬ ∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ), ∀ u v,
        (Sum.inl (f u v) : (Fin 3 → ℝ) ⊕ ℝ) = Sum.inr (dotProduct u v)) ∧
      dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = (1 : ℝ)) ∧
    -- (g) union: binary operation
    (∀ X : Type*, ∃ f : Set X → Set X → Set X, ∀ A B, f A B = A ∪ B) ∧
    -- (h) on ℝ no, on ℝ \ {0} a unary operation
    (¬ ∃ f : ℝ → ℝ, ∀ a, a * f a = 1) ∧
    (∃ f : {x : ℝ // x ≠ 0} → {x : ℝ // x ≠ 0}, ∀ a, (f a).1 = 1 / a.1) ∧
    -- (i) 0 is not a positive integer
    (¬ ∃ c : ℕ+, (c : ℕ) = 0) ∧
    -- (j) gcd: binary operation
    (∃ f : ℕ+ → ℕ+ → ℕ+, ∀ a b, (f a b : ℕ) = Nat.gcd a b) := by
  refine ⟨?_, ?_, ⟨by norm_num, ?_⟩, ?_, ?_, ?_,
    ⟨fun ⟨f, hf⟩ => Sum.inl_ne_inr (hf 0 0), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have := hf 1 0
    simp at this
  · exact ⟨fun a b => ⟨a.1 / b.1, div_ne_zero a.2 b.2⟩, fun _ _ => rfl⟩
  · rintro ⟨f, hf⟩
    have h := hf 1 2
    have : (0 : ℤ) ≤ (f 1 2 : ℤ) := Int.natCast_nonneg _
    push_cast at h
  · exact ⟨fun a b => ⟨(a : ℕ) ^ (b : ℕ), pow_pos a.2 _⟩, fun _ _ => rfl⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · rintro ⟨z, hz⟩
      have h2 : ((2 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast; rw [hz]; norm_num
      have h3 : 2 * z = 1 := by exact_mod_cast h2
      omega
    rintro ⟨f, hf⟩
    have h := hf 0 1
    have h2 : ((2 * f 0 1 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast; rw [h]; norm_num
    have h3 : 2 * f 0 1 = 1 := by exact_mod_cast h2
    omega
  · exact ⟨_, fun _ _ => rfl⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · exact fun X => ⟨_, fun _ _ => rfl⟩
  · rintro ⟨f, hf⟩
    have := hf 0
    simp at this
  · exact ⟨fun a => ⟨1 / a.1, one_div_ne_zero a.2⟩, fun _ => rfl⟩
  · rintro ⟨c, hc⟩
    exact c.ne_zero hc
  · exact ⟨fun a b => ⟨Nat.gcd a b, Nat.gcd_pos_of_pos_left _ a.2⟩, fun _ _ => rfl⟩

/-! ## Exercise 2 -/

def ClosedAdd (S : Set ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S
def ClosedNeg (S : Set ℝ) : Prop := ∀ x ∈ S, -x ∈ S
def ClosedMul (S : Set ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

def SetA : Set ℝ := {x | ∃ k : ℤ, x = (2 : ℝ) ^ k}
def SetB : Set ℝ := {x | ∃ n : ℤ, x = (n : ℝ) ∧ (3 : ℤ) ∣ n - 1}
def SetC : Set ℝ := {x | Irrational x}
def SetD : Set ℝ := Set.Ioo 0 1
def SetE : Set ℝ := {-1, 0, 1}
def SetF : Set ℝ := {x | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 2}

lemma three_not_pow_two : (3 : ℝ) ∉ SetA := by
  rintro ⟨k, hk⟩
  have h1 : (2 : ℝ) ^ (1 : ℤ) < (2 : ℝ) ^ k := by rw [← hk]; norm_num
  have h2 : (2 : ℝ) ^ k < (2 : ℝ) ^ (2 : ℤ) := by rw [← hk]; norm_num
  rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at h1 h2
  omega

lemma setB_int (m : ℤ) : (m : ℝ) ∈ SetB ↔ (3 : ℤ) ∣ m - 1 := by
  constructor
  · rintro ⟨n, hn, h⟩
    have : m = n := by exact_mod_cast hn
    rw [this]; exact h
  · exact fun h => ⟨m, rfl, h⟩

/-- Atom `x.grp.foundations.binary-operations.02.solution`. -/
theorem ex02_closed_subsets_of_reals :
    -- (a)
    (¬ ClosedAdd SetA ∧ ¬ ClosedNeg SetA ∧ ClosedMul SetA ∧ (0 : ℝ) ∉ SetA ∧ (1 : ℝ) ∈ SetA) ∧
    -- (b)
    (¬ ClosedAdd SetB ∧ ¬ ClosedNeg SetB ∧ ClosedMul SetB ∧ (0 : ℝ) ∉ SetB ∧ (1 : ℝ) ∈ SetB) ∧
    -- (c)
    (¬ ClosedAdd SetC ∧ ClosedNeg SetC ∧ ¬ ClosedMul SetC ∧ (0 : ℝ) ∉ SetC ∧ (1 : ℝ) ∉ SetC) ∧
    -- (d)
    (¬ ClosedAdd SetD ∧ ¬ ClosedNeg SetD ∧ ClosedMul SetD ∧ (0 : ℝ) ∉ SetD ∧ (1 : ℝ) ∉ SetD) ∧
    -- (e)
    (¬ ClosedAdd SetE ∧ ClosedNeg SetE ∧ ClosedMul SetE ∧ (0 : ℝ) ∈ SetE ∧ (1 : ℝ) ∈ SetE) ∧
    -- (f)
    (ClosedAdd SetF ∧ ClosedNeg SetF ∧ ClosedMul SetF ∧ (0 : ℝ) ∈ SetF ∧ (1 : ℝ) ∈ SetF ∧
      ∃ R : Subring ℝ, (R : Set ℝ) = SetF) ∧
    -- the witnesses of the failures
    (((1 : ℝ) ∈ SetA ∧ (2 : ℝ) ∈ SetA ∧ (1 : ℝ) + 2 = 3 ∧ (3 : ℝ) ∉ SetA ∧
        (-1 : ℝ) ∉ SetA) ∧
      ((1 : ℝ) ∈ SetB ∧ (1 : ℝ) + 1 ∉ SetB ∧ (-1 : ℝ) ∉ SetB) ∧
      (Real.sqrt 2 ∈ SetC ∧ -Real.sqrt 2 ∈ SetC ∧ Real.sqrt 2 + -Real.sqrt 2 = 0 ∧
        (0 : ℝ) ∉ SetC ∧ Real.sqrt 2 * Real.sqrt 2 = 2 ∧ (2 : ℝ) ∉ SetC) ∧
      ((1 / 2 : ℝ) ∈ SetD ∧ (1 / 2 : ℝ) + 1 / 2 ∉ SetD ∧ -(1 / 2 : ℝ) ∉ SetD) ∧
      ((1 : ℝ) ∈ SetE ∧ (1 : ℝ) + 1 ∉ SetE)) := by
  have hA1 : (1 : ℝ) ∈ SetA := ⟨0, by simp⟩
  have hA2 : (2 : ℝ) ∈ SetA := ⟨1, by simp⟩
  have hApos : ∀ x ∈ SetA, 0 < x := by
    rintro x ⟨k, rfl⟩; positivity
  have h2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hFadd : ClosedAdd SetF := by
    rintro x ⟨a, b, rfl⟩ y ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  have hFneg : ClosedNeg SetF := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  have hFmul : ClosedMul SetF := by
    rintro x ⟨a, b, rfl⟩ y ⟨c, d, rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination ((b : ℝ) * d) * hs
  have hF0 : (0 : ℝ) ∈ SetF := ⟨0, 0, by simp⟩
  have hF1 : (1 : ℝ) ∈ SetF := ⟨1, 0, by simp⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hA1⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hFadd, hFneg, hFmul, hF0, hF1, ?_⟩, ?wit⟩
  case wit =>
    have hB1 : (1 : ℝ) ∈ SetB := by
      have e : (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      rw [e, setB_int]; norm_num
    refine ⟨⟨hA1, hA2, by norm_num, three_not_pow_two, fun h => ?_⟩, ⟨hB1, ?_, ?_⟩,
      ⟨h2, h2.neg, add_neg_cancel _, fun h => h ⟨0, by simp⟩,
        Real.mul_self_sqrt (by norm_num), fun h => h ⟨2, by simp⟩⟩,
      ⟨⟨by norm_num, by norm_num⟩, fun h => ?_, fun h => ?_⟩, ⟨by simp [SetE], fun h => ?_⟩⟩
    · have := hApos _ h
      norm_num at this
    · intro h
      have e : (1 : ℝ) + 1 = ((2 : ℤ) : ℝ) := by norm_num
      rw [e, setB_int] at h
      omega
    · intro h
      have e : (-1 : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
      rw [e, setB_int] at h
      omega
    · have := h.2
      norm_num at this
    · have := h.1
      norm_num at this
    · simp only [SetE, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h <;> norm_num at h
  · intro h
    have := h 1 hA1 2 hA2
    norm_num at this
    exact three_not_pow_two this
  · intro h
    have := hApos _ (h 1 hA1)
    linarith
  · rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩
    exact ⟨k + l, (zpow_add₀ (by norm_num) k l).symm⟩
  · intro h; exact lt_irrefl _ (hApos 0 h)
  · intro h
    have h1 : ((1 : ℤ) : ℝ) ∈ SetB := (setB_int 1).2 (by norm_num)
    have := h _ h1 _ h1
    have e : ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by norm_num
    rw [e, setB_int] at this
    omega
  · intro h
    have h1 : ((1 : ℤ) : ℝ) ∈ SetB := (setB_int 1).2 (by norm_num)
    have := h _ h1
    have e : -((1 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
    rw [e, setB_int] at this
    omega
  · rintro x ⟨n, rfl, hn⟩ y ⟨m, rfl, hm⟩
    refine ⟨n * m, by push_cast; ring, ?_⟩
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hm
    refine ⟨3 * a * b + a + b, ?_⟩
    have hn : n = 3 * a + 1 := by omega
    have hm : m = 3 * b + 1 := by omega
    rw [hn, hm]; ring
  · intro h
    have e : (0 : ℝ) = ((0 : ℤ) : ℝ) := by norm_num
    rw [e, setB_int] at h
    omega
  · have e : (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
    rw [e, setB_int]; norm_num
  · intro h
    have := h _ h2 _ (show Irrational (-Real.sqrt 2) from h2.neg)
    rw [add_neg_cancel] at this
    exact this ⟨0, by simp⟩
  · intro x hx
    exact Irrational.neg hx
  · intro h
    have := h _ h2 _ h2
    rw [Real.mul_self_sqrt (by norm_num)] at this
    exact this ⟨2, by simp⟩
  · intro h; exact h ⟨0, by simp⟩
  · intro h; exact h ⟨1, by simp⟩
  · intro h
    have hh : (1 / 2 : ℝ) ∈ SetD := ⟨by norm_num, by norm_num⟩
    have := (h _ hh _ hh).2
    norm_num at this
  · intro h
    have hh : (1 / 2 : ℝ) ∈ SetD := ⟨by norm_num, by norm_num⟩
    have := (h _ hh).1
    norm_num at this
  · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩
    exact ⟨mul_pos hx0 hy0, by nlinarith⟩
  · exact fun h => lt_irrefl _ h.1
  · exact fun h => lt_irrefl _ h.2
  · intro h
    have h1 : (1 : ℝ) ∈ SetE := by simp [SetE]
    have := h 1 h1 1 h1
    simp only [SetE, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> norm_num at h
  · intro x hx
    simp only [SetE, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro x hx y hy
    simp only [SetE, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num
  · simp [SetE]
  · simp [SetE]
  · exact ⟨{ carrier := SetF
             mul_mem' := fun ha hb => hFmul _ ha _ hb
             one_mem' := hF1
             add_mem' := fun ha hb => hFadd _ ha _ hb
             zero_mem' := hF0
             neg_mem' := fun ha => hFneg _ ha }, rfl⟩

/-! ## Exercise 3; p, q, r are 0, 1, 2 -/

def T1 : Fin 3 → Fin 3 → Fin 3 := ![![0, 0, 0], ![0, 1, 1], ![0, 1, 2]]
def T2 : Fin 3 → Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]]
def T3 : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![1, 2, 1], ![2, 2, 1]]
def T4 : Fin 3 → Fin 3 → Fin 3 := ![![0, 0, 0], ![1, 1, 1], ![2, 2, 2]]

def Assoc (T : Fin 3 → Fin 3 → Fin 3) : Prop := ∀ x y z, T (T x y) z = T x (T y z)
def Comm (T : Fin 3 → Fin 3 → Fin 3) : Prop := ∀ x y, T x y = T y x
def LeftN (T : Fin 3 → Fin 3 → Fin 3) (e : Fin 3) : Prop := ∀ x, T e x = x
def RightN (T : Fin 3 → Fin 3 → Fin 3) (e : Fin 3) : Prop := ∀ x, T x e = x

/-- Atom `x.grp.foundations.binary-operations.03.solution`. -/
theorem ex03_four_tables :
    (Assoc T1 ∧ Comm T1 ∧ (∀ e, LeftN T1 e ↔ e = 2) ∧ (∀ e, RightN T1 e ↔ e = 2) ∧
      ∀ x y, T1 x y = min x y) ∧
    (Assoc T2 ∧ Comm T2 ∧ (∀ e, LeftN T2 e ↔ e = 1) ∧ (∀ e, RightN T2 e ↔ e = 1) ∧
      ∃ f : Fin 3 ≃ ZMod 3, f 1 = 0 ∧ f 2 = 1 ∧ f 0 = 2 ∧ ∀ x y, f (T2 x y) = f x + f y) ∧
    (¬ Assoc T3 ∧ T3 (T3 1 1) 2 = 1 ∧ T3 1 (T3 1 2) = 2 ∧ ¬ Comm T3 ∧ T3 1 2 = 1 ∧ T3 2 1 = 2 ∧
      (∀ e, LeftN T3 e ↔ e = 0) ∧ (∀ e, RightN T3 e ↔ e = 0)) ∧
    (Assoc T4 ∧ ¬ Comm T4 ∧ (∀ x y, T4 x y = x) ∧ (∀ e, ¬ LeftN T4 e) ∧ ∀ e, RightN T4 e) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Assoc Comm LeftN RightN T1; decide
  · unfold Assoc T2; decide
  · unfold Comm T2; decide
  · unfold LeftN T2; decide
  · unfold RightN T2; decide
  · let f : Fin 3 ≃ ZMod 3 := Equiv.ofBijective (![2, 0, 1] : Fin 3 → ZMod 3) (by decide)
    have hf : ∀ x, f x = (![2, 0, 1] : Fin 3 → ZMod 3) x := fun _ => rfl
    refine ⟨f, rfl, rfl, rfl, fun x y => ?_⟩
    rw [hf, hf, hf]; unfold T2; revert x y; decide
  · unfold Assoc Comm LeftN RightN T3; decide
  · unfold Assoc Comm LeftN RightN T4; decide

/-! ## Exercise 4 -/

/-- Atom `x.grp.foundations.binary-operations.04.solution`. -/
theorem ex04_count_operations :
    (∀ (A : Type*) [Finite A] (n : ℕ), Nat.card A = n → 1 ≤ n →
      Nat.card (A → A → A) = n ^ (n ^ 2) ∧
      Nat.card {f : A → A → A // ∀ a b, f a b = f b a} = n ^ (n * (n + 1) / 2) ∧
      Nat.card {f : A → A → A // ∃ e, ∀ a, f e a = a ∧ f a e = a} = n * n ^ ((n - 1) ^ 2)) ∧
    (2 ^ (2 ^ 2) = 16 ∧ 2 ^ (2 * (2 + 1) / 2) = 8 ∧ 2 * 2 ^ ((2 - 1) ^ 2) = 4) ∧
    (3 ^ (3 ^ 2) = 19683 ∧ 3 ^ (3 * (3 + 1) / 2) = 729 ∧ 3 * 3 ^ ((3 - 1) ^ 2) = 243) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro A _ n hn _
  classical
  have := Fintype.ofFinite A
  have hA : Fintype.card A = n := by rw [← Nat.card_eq_fintype_card, hn]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_fun, Nat.card_fun, hn, ← pow_mul, sq]
  · have e : (Sym2 A → A) ≃ {f : A → A → A // ∀ a b, f a b = f b a} :=
      { toFun := fun g => ⟨fun a b => g s(a, b), fun a b => congrArg g Sym2.eq_swap⟩
        invFun := fun f => Sym2.lift f
        left_inv := fun g => by
          funext z
          induction z using Sym2.ind with
          | _ a b => simp
        right_inv := fun f => by
          apply Subtype.ext
          funext a b
          simp }
    rw [← Nat.card_congr e, Nat.card_fun, hn, Nat.card_eq_fintype_card, Sym2.card, hA,
      Nat.choose_two_right]
    congr 2
    rw [Nat.add_sub_cancel, mul_comm]
  · let N : A → (A → A → A) → Prop := fun e f => ∀ a, f e a = a ∧ f a e = a
    have key : ∀ e : A, Nat.card {f : A → A → A // N e f} = n ^ ((n - 1) ^ 2) := by
      intro e
      have q : {f : A → A → A // N e f} ≃ ({x : A // x ≠ e} → {x : A // x ≠ e} → A) :=
        { toFun := fun f a b => f.1 a.1 b.1
          invFun := fun g => ⟨fun a b =>
              if ha : a = e then b else if hb : b = e then a else g ⟨a, ha⟩ ⟨b, hb⟩, by
            intro a
            refine ⟨by simp, ?_⟩
            by_cases ha : a = e
            · simp [ha]
            · simp [ha]⟩
          left_inv := fun f => by
            apply Subtype.ext
            funext a b
            by_cases ha : a = e
            · subst ha; simp [(f.2 b).1]
            · by_cases hb : b = e
              · subst hb; simp [ha, (f.2 a).2]
              · simp [ha, hb]
          right_inv := fun g => by
            funext a b
            simp [a.2, b.2] }
      have hsub : Nat.card {x : A // x ≠ e} = n - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hA, Fintype.card_subtype_eq]
      rw [Nat.card_congr q, Nat.card_fun, Nat.card_fun, hn, hsub, ← pow_mul, sq]
    have s : (Σ e : A, {f : A → A → A // N e f}) ≃ {f : A → A → A // ∃ e, N e f} := by
      refine Equiv.ofBijective (fun x => ⟨x.2.1, x.1, x.2.2⟩) ⟨?_, ?_⟩
      · rintro ⟨e, f, hf⟩ ⟨e', f', hf'⟩ h
        have h' : f = f' := Subtype.ext_iff.1 h
        subst h'
        have : e = e' := ((hf' e).2).symm.trans (hf e').1
        subst this
        rfl
      · rintro ⟨f, e, he⟩
        exact ⟨⟨e, f, he⟩, rfl⟩
    change Nat.card {f : A → A → A // ∃ e, N e f} = n * n ^ ((n - 1) ^ 2)
    rw [← Nat.card_congr s, Nat.card_sigma, Finset.sum_congr rfl (fun e _ => key e),
      Finset.sum_const, Finset.card_univ, hA, smul_eq_mul]

/-! ## Exercise 5 -/

def S5 : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 1, 2], ![2, 2, 2]]

/-- Atom `x.grp.foundations.binary-operations.05.solution`. -/
theorem ex05_two_left_neutrals :
    ((∀ x y z, S5 (S5 x y) z = S5 x (S5 y z)) ∧
      (∀ l, (∀ x, S5 l x = x) ↔ l = 0 ∨ l = 1) ∧
      (¬ ∃ r, ∀ x, S5 x r = x)) ∧
    (∀ (A : Type*) (op : A → A → A) (l l' : A), l ≠ l' → (∀ x, op l x = x) → (∀ x, op l' x = x) →
      ¬ ∃ r, ∀ x, op x r = x) := by
  refine ⟨by unfold S5; decide, ?_⟩
  rintro A op l l' hne hl hl' ⟨r, hr⟩
  apply hne
  have h1 : l = r := (hr l).symm.trans (hl r)
  have h2 : l' = r := (hr l').symm.trans (hl' r)
  rw [h1, h2]

/-! ## Exercise 6 -/

lemma idem (M : Type*) [Monoid M] (u : M) (hu : u * u = u) :
    (∀ b, b * u = 1 → u = 1) ∧ (∀ c, u * c = 1 → u = 1) := by
  constructor
  · intro b hb
    calc u = 1 * u := (one_mul u).symm
      _ = (b * u) * u := by rw [hb]
      _ = b * (u * u) := mul_assoc _ _ _
      _ = 1 := by rw [hu, hb]
  · intro c hc
    calc u = u * 1 := (mul_one u).symm
      _ = u * (u * c) := by rw [hc]
      _ = (u * u) * c := (mul_assoc _ _ _).symm
      _ = 1 := by rw [hu, hc]

/-- Atom `x.grp.foundations.binary-operations.06.solution`. -/
theorem ex06_idempotents :
    (∀ (M : Type*) [Monoid M] (u : M), u * u = u →
      (∀ b, b * u = 1 → u = 1) ∧ (∀ c, u * c = 1 → u = 1)) ∧
    ((0 : ℤ) * 0 = 0 ∧ (0 : ℤ) ≠ 1 ∧ (¬ ∃ b : ℤ, b * 0 = 1) ∧ ¬ ∃ c : ℤ, 0 * c = 1) ∧
    (∀ (X : Type*) [Nontrivial X] (x : X),
      let c : Function.End X := fun _ => x
      c * c = c ∧ c ≠ 1 ∧ (¬ ∃ b : Function.End X, b * c = 1) ∧ ¬ ∃ d : Function.End X, c * d = 1) ∧
    (let m : Function.End (Fin 3) := (![0, 0, 2] : Fin 3 → Fin 3);
      m * m = m ∧ m ≠ 1 ∧ (¬ ∃ x, ∀ y : Fin 3, (![0, 0, 2] : Fin 3 → Fin 3) y = x) ∧
      (¬ ∃ b : Function.End (Fin 3), b * m = 1) ∧ ¬ ∃ d : Function.End (Fin 3), m * d = 1) := by
  refine ⟨fun M _ u hu => idem M u hu, ⟨by norm_num, by norm_num, by simp, by simp⟩, ?_, ?_⟩
  · intro X _ x c
    have hcc : c * c = c := rfl
    have hc1 : c ≠ 1 := by
      intro h
      obtain ⟨y, hy⟩ := exists_ne x
      exact hy (congrFun h y).symm
    refine ⟨hcc, hc1, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      exact hc1 ((idem _ c hcc).1 b hb)
    · rintro ⟨d, hd⟩
      exact hc1 ((idem _ c hcc).2 d hd)
  · intro m
    have hmm : m * m = m := by
      funext y
      change (![0, 0, 2] : Fin 3 → Fin 3) ((![0, 0, 2] : Fin 3 → Fin 3) y) =
        (![0, 0, 2] : Fin 3 → Fin 3) y
      revert y; decide
    have hm1 : m ≠ 1 := by
      intro h
      have : (0 : Fin 3) = 1 := congrFun h 1
      exact absurd this (by decide)
    refine ⟨hmm, hm1, by decide, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      exact hm1 ((idem _ m hmm).1 b hb)
    · rintro ⟨d, hd⟩
      exact hm1 ((idem _ m hmm).2 d hd)

/-! ## Exercise 7 -/

/-- Atom `x.grp.foundations.binary-operations.07.solution`. -/
theorem ex07_powers_of_invertible {M : Type*} [Monoid M] (a a' : M)
    (h1 : a * a' = 1) (h2 : a' * a = 1) (n : ℕ) :
    Commute a a' ∧
    a ^ n * a' ^ n = (a * a') ^ n ∧ (a * a') ^ n = (1 : M) ^ n ∧ (1 : M) ^ n = 1 ∧
    a' ^ n * a ^ n = (a' * a) ^ n ∧ (a' * a) ^ n = 1 ∧
    (∀ b : M, a ^ n * b = 1 → b * a ^ n = 1 → b = a' ^ n) := by
  have hc : Commute a a' := h1.trans h2.symm
  have e1 : a ^ n * a' ^ n = (a * a') ^ n := (hc.mul_pow n).symm
  have e2 : a' ^ n * a ^ n = (a' * a) ^ n := (hc.symm.mul_pow n).symm
  refine ⟨hc, e1, by rw [h1], one_pow n, e2, by rw [h2, one_pow], fun b _ hb => ?_⟩
  have e : a ^ n * a' ^ n = 1 := by rw [e1, h1, one_pow]
  calc b = b * (a ^ n * a' ^ n) := by rw [e, mul_one]
    _ = a' ^ n := by rw [← mul_assoc, hb, one_mul]

/-! ## Exercise 8 -/

/-- Atom `x.grp.foundations.binary-operations.08.solution`. -/
theorem ex08_order_the_lines :
    (∀ (M : Type*) [Monoid M] (a b : M), a * b = b * a →
      -- line B
      (b * a ^ 0 = b * 1 ∧ b * 1 = b ∧ b = 1 * b ∧ 1 * b = a ^ 0 * b) ∧
      -- lines A, C, D, E
      (∀ n : ℕ, b * a ^ n = a ^ n * b →
        b * a ^ (n + 1) = b * (a ^ n * a) ∧ b * (a ^ n * a) = (b * a ^ n) * a ∧
        (b * a ^ n) * a = (a ^ n * b) * a ∧ (a ^ n * b) * a = a ^ n * (b * a) ∧
        a ^ n * (b * a) = a ^ n * (a * b) ∧ a ^ n * (a * b) = (a ^ n * a) * b ∧
        (a ^ n * a) * b = a ^ (n + 1) * b) ∧
      -- line G
      (∀ n : ℕ, b * a ^ n = a ^ n * b)) ∧
    -- line F is false
    (let a : Function.End (Fin 2) := (id : Fin 2 → Fin 2);
      let s : Function.End (Fin 2) := (![1, 0] : Fin 2 → Fin 2);
      let c : Function.End (Fin 2) := (![0, 0] : Fin 2 → Fin 2);
      a * s = s * a ∧ s * c = (![1, 1] : Fin 2 → Fin 2) ∧ c * s = (![0, 0] : Fin 2 → Fin 2) ∧
        s * c ≠ c * s) ∧
    -- line H assumes something a monoid does not give
    (∃ (M : Type) (_ : Monoid M) (a b : M), a * b = b * a ∧ ∀ n : ℕ, 1 ≤ n → ¬ IsUnit (a ^ n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ a b hab
    have hstep : ∀ n : ℕ, b * a ^ n = a ^ n * b →
        b * a ^ (n + 1) = b * (a ^ n * a) ∧ b * (a ^ n * a) = (b * a ^ n) * a ∧
        (b * a ^ n) * a = (a ^ n * b) * a ∧ (a ^ n * b) * a = a ^ n * (b * a) ∧
        a ^ n * (b * a) = a ^ n * (a * b) ∧ a ^ n * (a * b) = (a ^ n * a) * b ∧
        (a ^ n * a) * b = a ^ (n + 1) * b := by
      intro n ih
      refine ⟨by rw [pow_succ], (mul_assoc _ _ _).symm, by rw [ih], mul_assoc _ _ _,
        by rw [hab], (mul_assoc _ _ _).symm, by rw [pow_succ]⟩
    refine ⟨⟨by rw [pow_zero], mul_one b, (one_mul b).symm, by rw [pow_zero]⟩, hstep, ?_⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hstep n ih
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  · intro a s c
    refine ⟨rfl, ?_, ?_, ?_⟩
    · funext x
      change (![1, 0] : Fin 2 → Fin 2) ((![0, 0] : Fin 2 → Fin 2) x) = (![1, 1] : Fin 2 → Fin 2) x
      revert x; decide
    · funext x
      change (![0, 0] : Fin 2 → Fin 2) ((![1, 0] : Fin 2 → Fin 2) x) = (![0, 0] : Fin 2 → Fin 2) x
      revert x; decide
    · intro h
      have : (1 : Fin 2) = 0 := congrFun h 0
      exact absurd this (by decide)
  · refine ⟨ℤ, inferInstance, 0, 1, by norm_num, fun n hn => ?_⟩
    rw [zero_pow (by omega)]
    exact not_isUnit_zero

/-! ## Exercise 9 -/

/-- The factors of a bracketed product, in order. -/
def leaves {α : Type*} : FreeMagma α → List α
  | .of a => [a]
  | .mul p q => leaves p ++ leaves q

/-- The value of a bracketed product. -/
def value {α : Type*} (op : α → α → α) : FreeMagma α → α
  | .of a => a
  | .mul p q => op (value op p) (value op q)

/-- The left-normed product of `a, l₀, l₁, …`. -/
def leftNormed {α : Type*} (op : α → α → α) (a : α) (l : List α) : α := l.foldl op a

lemma leaves_ne_nil {α : Type*} (p : FreeMagma α) : leaves p ≠ [] := by
  induction p with
  | ih1 a => simp [leaves]
  | ih2 p q hp hq =>
    change leaves p ++ leaves q ≠ []
    simp [hp]

lemma leaves_length_one {α : Type*} (p : FreeMagma α) (a : α) (h : leaves p = [a]) : p = .of a := by
  cases p with
  | of b => simp only [leaves, List.cons.injEq, and_true] at h; rw [h]
  | mul p q =>
    exfalso
    have h1 := List.length_pos_iff.2 (leaves_ne_nil p)
    have h2 := List.length_pos_iff.2 (leaves_ne_nil q)
    have := congrArg List.length h
    simp [leaves] at this
    omega

/-- Atom `x.grp.foundations.binary-operations.09.solution`. -/
theorem ex09_wrong_step_is_three :
    -- step (1) holds
    (∀ (α : Type*) (p q : FreeMagma α), leaves p = leaves q → (leaves p).length ≤ 2 → p = q) ∧
    -- step (5) follows from the form asserted in (3) and the hypothesis (4)
    (∀ (α : Type*) (op : α → α → α) (q : FreeMagma α) (a an : α) (l : List α),
      value op q = leftNormed op a l →
      value op (.mul q (.of an)) = leftNormed op a (l ++ [an])) ∧
    -- step (3) fails for three factors
    (∀ (α : Type*) (a₁ a₂ a₃ : α),
      let p : FreeMagma α := .mul (.of a₁) (.mul (.of a₂) (.of a₃))
      leaves p = [a₁, a₂, a₃] ∧ ¬ ∃ q : FreeMagma α, p = .mul q (.of a₃)) ∧
    -- the claim is false for subtraction of integers
    ((1 : ℤ) - (1 - 1) = 1 ∧
      value (fun x y : ℤ => x - y) (.mul (.of 1) (.mul (.of 1) (.of 1))) = 1 ∧
      leftNormed (fun x y : ℤ => x - y) 1 [1, 1] = -1 ∧
      ¬ ∀ (p : FreeMagma ℤ) (a : ℤ) (l : List ℤ), leaves p = a :: l →
        value (fun x y : ℤ => x - y) p = leftNormed (fun x y : ℤ => x - y) a l) := by
  refine ⟨?_, ?_, ?_, by norm_num, by simp [value], by simp [leftNormed], ?_⟩
  · intro α p q h hl
    cases p with
    | of a => exact (leaves_length_one q a h.symm).symm
    | mul p1 p2 =>
      have h1 := List.length_pos_iff.2 (leaves_ne_nil p1)
      have h2 := List.length_pos_iff.2 (leaves_ne_nil p2)
      change (leaves p1 ++ leaves p2).length ≤ 2 at hl
      change leaves p1 ++ leaves p2 = leaves q at h
      rw [List.length_append] at hl
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (show (leaves p1).length = 1 by omega)
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 (show (leaves p2).length = 1 by omega)
      rw [leaves_length_one p1 x hx, leaves_length_one p2 y hy]
      cases q with
      | of b =>
        have := congrArg List.length h
        simp [leaves, hx, hy] at this
      | mul q1 q2 =>
        have k1 := List.length_pos_iff.2 (leaves_ne_nil q1)
        have k2 := List.length_pos_iff.2 (leaves_ne_nil q2)
        change leaves p1 ++ leaves p2 = leaves q1 ++ leaves q2 at h
        have hlen := congrArg List.length h
        rw [hx, hy] at h hlen
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        obtain ⟨x', hx'⟩ := List.length_eq_one_iff.1 (show (leaves q1).length = 1 by omega)
        obtain ⟨y', hy'⟩ := List.length_eq_one_iff.1 (show (leaves q2).length = 1 by omega)
        rw [hx', hy'] at h
        simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
        rw [leaves_length_one q1 x' hx', leaves_length_one q2 y' hy', h.1, h.2]
  · intro α op q a an l h
    change op (value op q) an = (l ++ [an]).foldl op a
    rw [List.foldl_append, h]
    rfl
  · intro α a₁ a₂ a₃ p
    refine ⟨rfl, ?_⟩
    rintro ⟨q, hq⟩
    injection hq with _ h
    cases h
  · intro h
    have := h (.mul (.of 1) (.mul (.of 1) (.of 1))) 1 [1, 1] rfl
    simp [value, leftNormed] at this

/-! ## Exercise 10 -/

/-- Atom `x.grp.foundations.binary-operations.10.solution`. -/
theorem ex10_square_of_product_in_monoids :
    (¬ ∀ (M : Type) [Monoid M] (a b : M), (a * b) ^ 2 = a ^ 2 * b ^ 2 → a * b = b * a) ∧
    (let a : Function.End (Fin 2) := (![0, 0] : Fin 2 → Fin 2);
      let b : Function.End (Fin 2) := (![1, 0] : Fin 2 → Fin 2);
      a * b = a ∧ (a * b) ^ 2 = a ∧ a ^ 2 = a ∧ b ^ 2 = 1 ∧ a ^ 2 * b ^ 2 = a ∧
      (a * b) ^ 2 = a ^ 2 * b ^ 2 ∧ b * a = (![1, 1] : Fin 2 → Fin 2) ∧ b * a ≠ a * b ∧
      a ≠ 1 ∧ (¬ ∃ x : Function.End (Fin 2), x * a = 1) ∧
      ¬ ∃ x : Function.End (Fin 2), a * x = 1) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2 → b * a = a * b) := by
  have key : let a : Function.End (Fin 2) := (![0, 0] : Fin 2 → Fin 2)
      let b : Function.End (Fin 2) := (![1, 0] : Fin 2 → Fin 2);
      a * b = a ∧ (a * b) ^ 2 = a ∧ a ^ 2 = a ∧ b ^ 2 = 1 ∧ a ^ 2 * b ^ 2 = a ∧
      (a * b) ^ 2 = a ^ 2 * b ^ 2 ∧ b * a = (![1, 1] : Fin 2 → Fin 2) ∧ b * a ≠ a * b ∧
      a ≠ 1 ∧ (¬ ∃ x : Function.End (Fin 2), x * a = 1) ∧
      ¬ ∃ x : Function.End (Fin 2), a * x = 1 := by
    intro a b
    have hab : a * b = a := by
      funext x
      change (![0, 0] : Fin 2 → Fin 2) ((![1, 0] : Fin 2 → Fin 2) x) = (![0, 0] : Fin 2 → Fin 2) x
      revert x; decide
    have haa : a * a = a := by
      funext x
      change (![0, 0] : Fin 2 → Fin 2) ((![0, 0] : Fin 2 → Fin 2) x) = (![0, 0] : Fin 2 → Fin 2) x
      revert x; decide
    have ha2 : a ^ 2 = a := by rw [sq, haa]
    have hb2 : b ^ 2 = 1 := by
      rw [sq]; funext x
      change (![1, 0] : Fin 2 → Fin 2) ((![1, 0] : Fin 2 → Fin 2) x) = x
      revert x; decide
    have hba : b * a = (![1, 1] : Fin 2 → Fin 2) := by
      funext x
      change (![1, 0] : Fin 2 → Fin 2) ((![0, 0] : Fin 2 → Fin 2) x) = (![1, 1] : Fin 2 → Fin 2) x
      revert x; decide
    have ha1 : a ≠ 1 := by
      intro h
      have : (0 : Fin 2) = 1 := congrFun h 1
      exact absurd this (by decide)
    refine ⟨hab, by rw [hab, ha2], ha2, hb2, by rw [ha2, hb2, mul_one],
      by rw [hab, ha2, hb2, mul_one], hba, ?_, ha1, ?_, ?_⟩
    · rw [hab, hba]
      intro h
      have : (1 : Fin 2) = 0 := congrFun h 0
      exact absurd this (by decide)
    · rintro ⟨x, hx⟩
      apply ha1
      calc a = (x * a) * a := by rw [hx, one_mul]
        _ = 1 := by rw [mul_assoc, haa, hx]
    · rintro ⟨x, hx⟩
      apply ha1
      calc a = a * (a * x) := by rw [hx, mul_one]
        _ = 1 := by rw [← mul_assoc, haa, hx]
  refine ⟨?_, key, ?_⟩
  · intro h
    obtain ⟨_, _, _, _, _, hsq, _, hne, _⟩ := key
    exact hne (h _ _ _ hsq).symm
  · intro G _ a b h
    rw [sq, sq, sq] at h
    have h' : a * (b * a) * b = a * (a * b) * b := by
      simpa only [mul_assoc] using h
    exact mul_left_cancel (mul_right_cancel h')

end Arche.Lessons.Sol.L1.B10
