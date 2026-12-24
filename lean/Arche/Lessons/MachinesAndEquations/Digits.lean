import Arche.Lessons.MachinesAndEquations.Pell
import Mathlib.Data.Nat.Choose.Lucas

/-! Comparing the binary digits of two numbers, and digits in base `Q`. -/
namespace Arche.Lessons.MachinesAndEquations.Digits

/-! ### Step 1: comparing digits -/

/-- `a ⪯ b`: each binary digit of `a` is at most the corresponding digit of `b`. -/
def Pre (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true
scoped infix:50 " ⪯ " => Pre

lemma pre_le {a b : ℕ} (h : a ⪯ b) : a ≤ b := by
  have : a &&& b = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases e : a.testBit i
    · rfl
    · simp [h i e]
  rw [← this]; exact Nat.and_le_right

lemma pre_zero {a : ℕ} : a ⪯ 0 ↔ a = 0 :=
  ⟨fun h => Nat.le_zero.mp (pre_le h), by rintro rfl i h; exact h⟩

lemma pre_half (a b : ℕ) : a ⪯ b ↔ a % 2 ≤ b % 2 ∧ a / 2 ⪯ b / 2 := by
  constructor
  · intro h
    refine ⟨?_, fun i => by simpa [Nat.testBit_succ] using h (i + 1)⟩
    have := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at this
    omega
  · rintro ⟨h, k⟩ i
    cases i with
    | zero => simp only [Nat.testBit_zero, decide_eq_true_eq]; omega
    | succ i => simpa [Nat.testBit_succ] using k i

/-- By Lucas' theorem for the prime 2, the binomial coefficient is odd exactly if `a ⪯ b`. -/
lemma odd_choose (b : ℕ) : ∀ a, b.choose a % 2 = 1 ↔ a ⪯ b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    have := Fact.mk Nat.prime_two
    have h : b.choose a % 2 = _ := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [pre_zero]
      cases a <;> simp
    · rw [pre_half, h, Nat.mul_mod]
      rw [← ih (b / 2) (by omega) (a / 2)]
      have ha := Nat.mod_two_eq_zero_or_one a
      have hb := Nat.mod_two_eq_zero_or_one b
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- `∑_{t<m} d t * Q^t`. -/
def num (Q : ℕ) (d : ℕ → ℕ) (m : ℕ) : ℕ := ∑ t ∈ Finset.range m, d t * Q ^ t

lemma num_succ (Q : ℕ) (d : ℕ → ℕ) (m : ℕ) :
    num Q d (m + 1) = d 0 + Q * num Q (fun t => d (t + 1)) m := by
  rw [num, Finset.sum_range_succ', num, Finset.mul_sum, add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun t _ => by ring

lemma num_lt {Q : ℕ} (d : ℕ → ℕ) (m : ℕ) (h : ∀ t < m, d t < Q) : num Q d m < Q ^ m := by
  induction m generalizing d with
  | zero => simp [num]
  | succ m ih =>
    rw [num_succ, pow_succ']
    have := ih _ fun t ht => h (t + 1) (by omega)
    have := h 0 (by omega)
    calc _ < Q + Q * num Q (fun t => d (t + 1)) m := by omega
      _ = Q * (num Q (fun t => d (t + 1)) m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The binomial coefficient is a digit of `(1 + u)^b` in base `u = 2^b + 1`. -/
lemma choose_iff (a b c : ℕ) : c = b.choose a ↔ ∃ w : Fin 2 → ℕ,
    (1 + (2 ^ b + 1)) ^ b = w 0 * (2 ^ b + 1) ^ (a + 1) + c * (2 ^ b + 1) ^ a + w 1 ∧
      c < 2 ^ b + 1 ∧ w 1 < (2 ^ b + 1) ^ a := by
  set u := 2 ^ b + 1 with hu
  have small : ∀ k, b.choose k < u := fun k => Nat.lt_succ_of_le (Nat.choose_le_two_pow b k)
  have expand : (1 + u) ^ b = num u b.choose (a + 1 + b) := by
    rw [add_comm 1 u, add_pow, num]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk => ?_)
      fun k _ => by simp [mul_comm]
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have cut : ∃ v, (1 + u) ^ b = v * u ^ (a + 1) + b.choose a * u ^ a + num u b.choose a := by
    refine ⟨num u (fun k => b.choose (a + 1 + k)) b, ?_⟩
    rw [expand, num, Finset.sum_range_add, Finset.sum_range_succ, num, num, Finset.sum_mul]
    have : ∀ k, b.choose (a + 1 + k) * u ^ (a + 1 + k) =
        b.choose (a + 1 + k) * u ^ k * u ^ (a + 1) := fun k => by rw [pow_add]; ring
    simp only [this]; ring
  constructor
  · rintro rfl
    obtain ⟨v, hv⟩ := cut
    exact ⟨![v, num u b.choose a], hv, small a, num_lt _ _ fun k _ => small k⟩
  · rintro ⟨w, h, hc, hw⟩
    obtain ⟨v, hv⟩ := cut
    have digit : ∀ v c w : ℕ, c < u → w < u ^ a →
        (v * u ^ (a + 1) + c * u ^ a + w) / u ^ a % u = c := by
      intro v c w hc hw
      have : v * u ^ (a + 1) + c * u ^ a + w = w + u ^ a * (c + u * v) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    rw [← digit _ c _ hc hw, ← h, hv, digit _ _ _ (small a) (num_lt _ _ fun k _ => small k)]

open Dioph Sum
open scoped Dioph

/-- `c = binom(b, a)` is a Diophantine relation. -/
lemma choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have F := reindex_diophFn (β := Option α ⊕ Fin 2) (inl ∘ some) hf
  have G := reindex_diophFn (β := Option α ⊕ Fin 2) (inl ∘ some) hg
  have Z : DiophFn fun v : Option α ⊕ Fin 2 → ℕ => v (inl none) := proj_dioph _
  have w (i : Fin 2) : DiophFn fun v : Option α ⊕ Fin 2 → ℕ => v (inr i) := proj_dioph _
  have U := (Pell.pow_dioph (D.2) F) D+ D.1
  have P := Pell.pow_dioph U G
  refine Dioph.ext (ex_dioph ((Pell.pow_dioph (D.1 D+ U) F D=
    ((w 0 D* Pell.pow_dioph U (G D+ D.1)) D+ (Z D* P)) D+ w 1) D∧ (Z D< U) D∧ (w 1 D< P)))
    fun v => ?_
  exact (choose_iff (g (v ∘ some)) (f (v ∘ some)) (v none)).symm.trans eq_comm

/-- The relation `⪯` is Diophantine. -/
theorem pre_dioph {α : Type} {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    Dioph {v | f v ⪯ g v} :=
  Dioph.ext ((mod_dioph (choose_dioph hg hf) (D.2)) D= D.1) fun _ => odd_choose _ _

/-! ### Digits in base `Q` -/

/-- The digit of `N` at the place `t` in base `Q`. -/
def dig (Q N t : ℕ) : ℕ := N / Q ^ t % Q

section
variable {Q : ℕ}

lemma dig_zero (N : ℕ) : dig Q N 0 = N % Q := by simp [dig]
lemma dig_succ (N t : ℕ) : dig Q N (t + 1) = dig Q (N / Q) t := by
  rw [dig, dig, Nat.div_div_eq_div_mul, pow_succ']
lemma dig_of_zero (t : ℕ) : dig Q 0 t = 0 := by simp [dig]

lemma dig_cons {x : ℕ} (hx : x < Q) (N : ℕ) :
    dig Q (x + Q * N) 0 = x ∧ ∀ t, dig Q (x + Q * N) (t + 1) = dig Q N t := by
  have hQ : 0 < Q := by omega
  refine ⟨by rw [dig_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx], fun t => ?_⟩
  rw [dig_succ, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hx, zero_add]

lemma dig_shift (hQ : 0 < Q) (N : ℕ) :
    dig Q (Q * N) 0 = 0 ∧ ∀ t, dig Q (Q * N) (t + 1) = dig Q N t := by
  simpa using dig_cons hQ N

lemma dig_add (N M : ℕ) (h : ∀ t, dig Q N t + dig Q M t < Q) (t : ℕ) :
    dig Q (N + M) t = dig Q N t + dig Q M t := by
  have hQ : 0 < Q := by have := h 0; omega
  induction t generalizing N M with
  | zero =>
    have := h 0
    simp only [dig_zero] at this ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt this]
  | succ t ih =>
    have h0 := h 0
    simp only [dig_zero] at h0
    have : (N + M) / Q = N / Q + M / Q := by
      rw [Nat.add_div hQ, ite_eq_right (by omega), add_zero]
    rw [dig_succ, dig_succ, dig_succ, this]
    exact ih _ _ fun t => by simpa only [dig_succ] using h (t + 1)

lemma dig_mul (B N : ℕ) (hQ : 0 < Q) (h : ∀ t, B * dig Q N t < Q) (t : ℕ) :
    dig Q (B * N) t = B * dig Q N t := by
  induction t generalizing N with
  | zero =>
    have := h 0
    simp only [dig_zero] at this ⊢
    rw [← Nat.mod_eq_of_lt this, Nat.mul_mod, Nat.mul_mod B (N % Q), Nat.mod_mod]
  | succ t ih =>
    have h0 := h 0
    simp only [dig_zero] at h0
    have : B * N / Q = B * (N / Q) := by
      conv_lhs => rw [← Nat.mod_add_div N Q]
      rw [show B * (N % Q + Q * (N / Q)) = B * (N % Q) + Q * (B * (N / Q)) by ring,
        Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt h0, zero_add]
    rw [dig_succ, dig_succ, this]
    exact ih _ fun t => by simpa only [dig_succ] using h (t + 1)

lemma dig_sum {ι : Type*} (S : Finset ι) (N : ι → ℕ)
    (h : ∀ t, ∑ i ∈ S, dig Q (N i) t < Q) (t : ℕ) :
    dig Q (∑ i ∈ S, N i) t = ∑ i ∈ S, dig Q (N i) t := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simp [dig_of_zero]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha] at h ⊢
    have ih' := ih fun t => lt_of_le_of_lt (Nat.le_add_left _ _) (h t)
    rw [dig_add _ _ (fun t => by rw [ih']; exact h t), ih']

lemma dig_num (d : ℕ → ℕ) (m : ℕ) (h : ∀ t < m, d t < Q) (t : ℕ) :
    dig Q (num Q d m) t = if t < m then d t else 0 := by
  induction m generalizing d t with
  | zero => simp [num, dig_of_zero]
  | succ m ih =>
    rw [num_succ]
    have := dig_cons (h 0 (by omega)) (num Q (fun t => d (t + 1)) m)
    cases t with
    | zero => rw [this.1, ite_eq_left (by omega)]
    | succ t =>
      rw [this.2, ih _ (fun t ht => h (t + 1) (by omega))]
      by_cases ht : t < m
      · rw [ite_eq_left ht, ite_eq_left (by omega)]
      · rw [ite_eq_right ht, ite_eq_right (by omega)]

lemma dig_pow (e m : ℕ) (he : e < Q) (t : ℕ) :
    dig Q (e * Q ^ m) t = if t = m then e else 0 := by
  have hQ : 0 < Q := by omega
  have : e * Q ^ m = num Q (fun t => if t = m then e else 0) (m + 1) := by
    simp [num]
  rw [this, dig_num _ _ (fun t _ => by split <;> omega)]
  split_ifs <;> first | rfl | omega

/-- A number is determined by its digits. -/
lemma dig_ext (hQ : 1 < Q) {N M : ℕ} (h : ∀ t, dig Q N t = dig Q M t) : N = M := by
  have key : ∀ m N M, N < Q ^ m → M < Q ^ m → (∀ t, dig Q N t = dig Q M t) → N = M := by
    intro m
    induction m with
    | zero => intro N M hN hM _; simp at hN hM; omega
    | succ m ih =>
      intro N M hN hM h
      rw [pow_succ'] at hN hM
      have h1 := ih (N / Q) (M / Q) (Nat.div_lt_of_lt_mul hN) (Nat.div_lt_of_lt_mul hM)
        fun t => by simpa only [dig_succ] using h (t + 1)
      have h0 := h 0
      simp only [dig_zero] at h0
      rw [← Nat.mod_add_div N Q, ← Nat.mod_add_div M Q, h0, h1]
  refine key (N + M) N M ?_ ?_ h
  · exact lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_pow_self hQ)
  · exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self hQ)

lemma dig_sub (hQ : 1 < Q) (N M : ℕ) (h : ∀ t, dig Q M t ≤ dig Q N t) (t : ℕ) :
    dig Q (N - M) t = dig Q N t - dig Q M t := by
  let K := num Q (fun t => dig Q N t - dig Q M t) N
  have lt : ∀ N t, dig Q N t < Q := fun N t => Nat.mod_lt _ (by omega)
  have hK : ∀ t, dig Q K t = dig Q N t - dig Q M t := by
    intro t
    rw [dig_num _ _ fun t _ => (Nat.sub_le _ _).trans_lt (lt N t)]
    split
    · rfl
    · have : dig Q N t = 0 := by
        rw [dig, Nat.div_eq_of_lt, Nat.zero_mod]
        exact lt_of_lt_of_le (Nat.lt_pow_self hQ) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
  have : N = K + M := by
    apply dig_ext hQ
    intro t
    rw [dig_add _ _ fun t => by rw [hK]; have := h t; have := lt N t; omega]
    have := h t
    rw [hK]; omega
  rw [← hK, this, Nat.add_sub_cancel]

/-- As `Q` is a power of 2, the relation `⪯` can be checked for each digit in base `Q`. -/
lemma pre_dig (q : ℕ) (hq : 0 < q) (N M : ℕ) :
    N ⪯ M ↔ ∀ t, dig (2 ^ q) N t ⪯ dig (2 ^ q) M t := by
  have bit : ∀ N t i, (dig (2 ^ q) N t).testBit i = (decide (i < q) && N.testBit (q * t + i)) := by
    intro N t i
    rw [dig, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, add_comm]
  constructor
  · intro h t i
    rw [bit, bit]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, h _ b⟩
  · intro h i hi
    have := h (i / q) (i % q)
    rw [bit, bit, Nat.div_add_mod] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact (this ⟨Nat.mod_lt _ hq, hi⟩).2
end

lemma zero_pre (b : ℕ) : 0 ⪯ b := fun i h => by simp at h

/-- For the digits 0 and 1 the relation is `≤`. -/
lemma pre_bit {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ⪯ b ↔ a ≤ b := by
  refine ⟨pre_le, fun h => ?_⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact zero_pre b
  · obtain rfl : b = 1 := by omega
    exact fun _ h => h

/-- `a ⪯ B - 1` says `a < B`, for a power `B` of 2. -/
lemma pre_max {a c : ℕ} : a ⪯ 2 ^ c - 1 ↔ a < 2 ^ c := by
  have := Nat.two_pow_pos c
  refine ⟨fun h => by have := pre_le h; omega, fun h i hi => ?_⟩
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  by_contra hc
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
  exact absurd hi (by simp)

end Arche.Lessons.MachinesAndEquations.Digits
