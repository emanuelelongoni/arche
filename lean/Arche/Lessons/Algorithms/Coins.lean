import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace Arche.Lessons.Algorithms.Coins

open Finset

/-- The coins of the system `C` that may be taken when `A` remains to be paid. -/
def usable (C : Finset ℕ) (A : ℕ) : Finset ℕ := C.filter fun c => 0 < c ∧ c ≤ A

/-- The greedy rule: as long as some coin is not larger than the rest, take the largest
such coin and go on with what remains. The result is the multiset of the coins taken. -/
def greedy (C : Finset ℕ) (A : ℕ) : Multiset ℕ :=
  if h : (usable C A).Nonempty then
    (usable C A).max' h ::ₘ greedy C (A - (usable C A).max' h)
  else 0
termination_by A
decreasing_by
  have := (mem_filter.1 ((usable C A).max'_mem h)).2
  omega

/-- `m` is a way to pay exactly `A` with coins whose values are in `C`. -/
def Pays (C : Finset ℕ) (A : ℕ) (m : Multiset ℕ) : Prop := (∀ x ∈ m, x ∈ C) ∧ m.sum = A

/-- `m` pays `A` with the smallest possible number of coins. -/
def Best (C : Finset ℕ) (A : ℕ) (m : Multiset ℕ) : Prop :=
  Pays C A m ∧ ∀ m', Pays C A m' → m.card ≤ m'.card

/-- The greedy rule takes `c` if `c` is the largest coin not larger than the rest. -/
lemma greedy_take {C : Finset ℕ} {A c : ℕ} (hc : c ∈ C) (h0 : 0 < c) (hA : c ≤ A)
    (hmax : ∀ x ∈ C, x ≤ A → x ≤ c) : greedy C A = c ::ₘ greedy C (A - c) := by
  have hm : c ∈ usable C A := mem_filter.2 ⟨hc, h0, hA⟩
  have he : (usable C A).max' ⟨c, hm⟩ = c := by
    refine le_antisymm (max'_le _ _ _ fun x hx => ?_) (le_max' _ _ hm)
    exact hmax x (mem_filter.1 hx).1 (mem_filter.1 hx).2.2
  rw [greedy, dite_eq_left ⟨c, hm⟩, he]

lemma greedy_zero (C : Finset ℕ) : greedy C 0 = 0 := by
  rw [greedy, dite_eq_right]
  rintro ⟨x, hx⟩
  have := (mem_filter.1 hx).2
  omega

/-- With a coin of value `1` the greedy rule pays exactly `A`. -/
lemma greedy_pays {C : Finset ℕ} (h1 : 1 ∈ C) (A : ℕ) : Pays C A (greedy C A) := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · rw [greedy_zero]; exact ⟨by simp, by simp⟩
    · have hne : (usable C A).Nonempty := ⟨1, mem_filter.2 ⟨h1, one_pos, hA⟩⟩
      obtain ⟨hC, h0, hle⟩ := mem_filter.1 ((usable C A).max'_mem hne)
      rw [greedy, dite_eq_left hne]
      obtain ⟨p, q⟩ := ih (A - (usable C A).max' hne) (by omega)
      refine ⟨fun x hx => ?_, by rw [Multiset.sum_cons, q]; omega⟩
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hC
      · exact p x hx

/-- A smallest number of coins exists, because `A` coins of value `1` pay `A`. -/
lemma exists_best {C : Finset ℕ} (h1 : 1 ∈ C) (A : ℕ) : ∃ m, Best C A m := by
  classical
  have ex : ∃ k, ∃ m, Pays C A m ∧ m.card = k :=
    ⟨A, Multiset.replicate A 1, ⟨fun x hx => by rwa [Multiset.eq_of_mem_replicate hx],
      by simp⟩, by simp⟩
  obtain ⟨m, hm, hk⟩ := Nat.find_spec ex
  exact ⟨m, hm, fun m' h' => hk ▸ Nat.find_min' ex ⟨m', h', rfl⟩⟩

/-- An exchange: coins `s` contained in a best payment cannot be replaced by fewer coins
`t` of the same total value. -/
lemma exchange {C : Finset ℕ} {A : ℕ} {m s t : Multiset ℕ} (hm : Best C A m) (hs : s ≤ m)
    (ht : ∀ x ∈ t, x ∈ C) (hsum : t.sum = s.sum) : s.card ≤ t.card := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 hs
  have hp : Pays C A (t + u) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hx with h | h
      · exact ht x h
      · exact hm.1.1 x (Multiset.mem_add.2 (Or.inr h))
    · rw [← hm.1.2, Multiset.sum_add, Multiset.sum_add, hsum]
  have := hm.2 _ hp
  rw [Multiset.card_add, Multiset.card_add] at this
  omega

/-- When a coin is taken from a best payment, the others pay the rest in a best way. -/
lemma best_erase {C : Finset ℕ} {A c : ℕ} {m : Multiset ℕ} (hm : Best C A (c ::ₘ m)) :
    Best C (A - c) m := by
  have hs := hm.1.2
  rw [Multiset.sum_cons] at hs
  refine ⟨⟨fun x hx => hm.1.1 x (Multiset.mem_cons_of_mem hx), by omega⟩, fun m' h' => ?_⟩
  have := hm.2 (c ::ₘ m') ⟨fun x hx => ?_, by rw [Multiset.sum_cons, h'.2]; omega⟩
  · simpa using this
  · rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hm.1.1 _ (Multiset.mem_cons_self _ _)
    · exact h'.1 x hx

/-- If every best payment is the greedy one, the greedy one is best and all others need
more coins. -/
lemma unique_best {C : Finset ℕ} (h1 : 1 ∈ C) {A : ℕ}
    (h : ∀ m, Best C A m → m = greedy C A) :
    Best C A (greedy C A) ∧
      ∀ m, Pays C A m → m ≠ greedy C A → (greedy C A).card < m.card := by
  obtain ⟨b, hb⟩ := exists_best h1 A
  have hg := h b hb
  subst hg
  refine ⟨hb, fun m hm hne => lt_of_le_of_ne (hb.2 m hm) fun he => hne (h m ⟨hm, ?_⟩)⟩
  exact fun m' h' => he ▸ hb.2 m' h'

section Divisible

variable {r : ℕ} {c : ℕ → ℕ} {A : ℕ} {m : Multiset ℕ}

/-- The system of the coins `c 0 < c 1 < ⋯ < c r`. -/
def system (c : ℕ → ℕ) (r : ℕ) : Finset ℕ := (range (r + 1)).image c

lemma mem_system {i : ℕ} (hi : i ≤ r) : c i ∈ system c r :=
  mem_image_of_mem _ (mem_range.2 (by omega))

lemma coin_lt (hlt : ∀ i < r, c i < c (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ r) :
    c i < c j := by
  induction j, hij using Nat.le_induction with
  | base => exact hlt i (by omega)
  | succ j h ih => exact (ih (by omega)).trans (hlt j (by omega))

lemma coin_pos (h0 : c 0 = 1) (hlt : ∀ i < r, c i < c (i + 1)) {i : ℕ} (hi : i ≤ r) :
    0 < c i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · omega
  · have := coin_lt hlt h hi; omega

/-- Step 1: a best payment has at most `c (i+1) / c i - 1` coins of value `c i`. -/
lemma few_coins (h0 : c 0 = 1) (hlt : ∀ i < r, c i < c (i + 1))
    (hdvd : ∀ i < r, c i ∣ c (i + 1)) (hm : Best (system c r) A m) {i : ℕ} (hi : i < r) :
    m.count (c i) ≤ c (i + 1) / c i - 1 := by
  have hp := coin_pos h0 hlt hi.le
  obtain ⟨q, hq⟩ := hdvd i hi
  have hq2 : 2 ≤ q := by
    by_contra hlt2
    have hl := hlt i hi
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> simp at hq <;> omega
  rw [hq, Nat.mul_div_cancel_left _ hp]
  by_contra hc
  -- `q` coins of value `c i` are replaced by one coin of value `c (i+1)`
  have := exchange hm (s := Multiset.replicate q (c i)) (t := {c (i + 1)})
    (Multiset.le_count_iff_replicate_le.1 (by omega))
    (by simpa using mem_system (c := c) (Nat.succ_le_of_lt hi))
    (by simp [hq, mul_comm])
  simp at this
  omega

/-- The coins with values among `c 0, …, c (j-1)` are together worth `∑ mᵢ cᵢ`. -/
lemma sum_small (hlt : ∀ i < r, c i < c (i + 1)) (s : Multiset ℕ) (j : ℕ) (hj : j ≤ r + 1)
    (hs : ∀ x ∈ s, ∃ i < j, x = c i) : s.sum = ∑ i ∈ range j, s.count (c i) * c i := by
  have hinj : Set.InjOn c (range j : Finset ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · have := coin_lt hlt h (by omega); omega
    · exact h
    · have := coin_lt hlt h (by omega); omega
  rw [← sum_image (s := range j) (g := c) (f := fun x => s.count x * x) hinj]
  rw [Finset.sum_multiset_count]
  simp only [smul_eq_mul]
  refine sum_subset (fun x hx => ?_) fun x _ hx => ?_
  · obtain ⟨i, hi, rfl⟩ := hs x (Multiset.mem_toFinset.1 hx)
    exact mem_image_of_mem _ (mem_range.2 hi)
  · rw [Multiset.count_eq_zero_of_notMem fun h => hx (Multiset.mem_toFinset.2 h), zero_mul]

/-- Step 2: in a best payment the coins smaller than `c j` are together worth less than
`c j`. Stated for any part `s` of the payment that has only such coins. -/
lemma small_lt (h0 : c 0 = 1) (hlt : ∀ i < r, c i < c (i + 1))
    (hdvd : ∀ i < r, c i ∣ c (i + 1)) (hm : Best (system c r) A m) {j : ℕ} (hj : j ≤ r)
    {s : Multiset ℕ} (hsm : s ≤ m) (hs : ∀ x ∈ s, ∃ i < j, x = c i) : s.sum < c j := by
  have tele : ∀ j ≤ r, ∑ i ∈ range j, (c (i + 1) / c i - 1) * c i + 1 = c j := by
    intro j hj
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [sum_range_succ, Nat.sub_mul, Nat.div_mul_cancel (hdvd j (by omega)), one_mul]
      have := ih (by omega)
      have := hlt j (by omega)
      omega
  have hle : s.sum ≤ ∑ i ∈ range j, (c (i + 1) / c i - 1) * c i := by
    rw [sum_small hlt s j (by omega) hs]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    exact (Multiset.count_le_of_le _ hsm).trans
      (few_coins h0 hlt hdvd hm (by have := mem_range.1 hi; omega))
  have := tele j hj
  omega

/-- Step 3: every best payment is the greedy one. Its coins are listed from the largest
to the smallest, and the greedy rule takes the same coin each time. -/
lemma best_eq_greedy (h0 : c 0 = 1) (hlt : ∀ i < r, c i < c (i + 1))
    (hdvd : ∀ i < r, c i ∣ c (i + 1)) (n : ℕ) :
    ∀ (A : ℕ) (m : Multiset ℕ), m.card = n → Best (system c r) A m →
      m = greedy (system c r) A := by
  classical
  induction n with
  | zero =>
    intro A m hn hm
    obtain rfl := Multiset.card_eq_zero.1 hn
    have : A = 0 := by simpa using hm.1.2.symm
    rw [this, greedy_zero]
  | succ n ih =>
    intro A m hn hm
    have hne : m.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]; rintro rfl; simp at hn
    -- the next coin in the list is the largest one that is left
    obtain ⟨x, hxm, hxmax⟩ : ∃ x ∈ m, ∀ y ∈ m, y ≤ x :=
      ⟨_, Multiset.mem_toFinset.1 (m.toFinset.max'_mem hne),
        fun y hy => m.toFinset.le_max' y (Multiset.mem_toFinset.2 hy)⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (hm.1.1 x hxm)
    have hjr : j ≤ r := by have := mem_range.1 hj; omega
    have hle : c j ≤ A := hm.1.2 ▸ Multiset.le_sum_of_mem hxm
    have hmax : ∀ y ∈ system c r, y ≤ A → y ≤ c j := by
      intro y hy hyA
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      have hkr : k ≤ r := by have := mem_range.1 hk; omega
      by_contra hlt'
      have hjk : j < k := by
        by_contra h
        rcases (not_lt.1 h).eq_or_lt with rfl | h
        · omega
        · have := coin_lt hlt h hjr; omega
      -- all coins have values among `c 0, …, c j`, so `A < c (j+1)`
      have hA : m.sum < c (j + 1) := by
        refine small_lt h0 hlt hdvd hm (by omega) le_rfl fun z hz => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (hm.1.1 z hz)
        refine ⟨i, ?_, rfl⟩
        by_contra h
        have := coin_lt hlt (show j < i by omega) (by have := mem_range.1 hi; omega)
        have := hxmax _ hz
        omega
      have : c (j + 1) ≤ c k := by
        rcases (show j + 1 ≤ k from hjk).eq_or_lt with h | h
        · rw [h]
        · exact (coin_lt hlt h hkr).le
      have := hm.1.2
      omega
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hxm
    rw [greedy_take (mem_system hjr) (coin_pos h0 hlt hjr) hle hmax]
    rw [← ih (A - c j) m' (by simpa using hn) (best_erase hm)]

end Divisible

/-- comb.algorithms.coins.proof. For coins `1 = c 0 < c 1 < ⋯ < c r` with `c i ∣ c (i+1)`
the greedy rule pays every amount `A` exactly and with the smallest possible number of
coins, and every other payment (as a multiset of coins) needs more coins. -/
theorem greedy_best (r : ℕ) (c : ℕ → ℕ) (h0 : c 0 = 1) (hlt : ∀ i < r, c i < c (i + 1))
    (hdvd : ∀ i < r, c i ∣ c (i + 1)) (A : ℕ) :
    Pays (system c r) A (greedy (system c r) A) ∧
    (∀ m, Pays (system c r) A m → (greedy (system c r) A).card ≤ m.card) ∧
    (∀ m, Pays (system c r) A m → m ≠ greedy (system c r) A →
      (greedy (system c r) A).card < m.card) := by
  have h1 : 1 ∈ system c r := h0 ▸ mem_system (Nat.zero_le r)
  obtain ⟨hb, hu⟩ := unique_best h1 fun m hm => best_eq_greedy h0 hlt hdvd _ A m rfl hm
  exact ⟨hb.1, hb.2, hu⟩

end Arche.Lessons.Algorithms.Coins
