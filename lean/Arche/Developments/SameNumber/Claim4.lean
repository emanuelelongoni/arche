import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SameNumber.Claim4

/-!
Certificate for the claim `m4` of `dev.comb.tally.rules.same-number`, stated in the problem "Ten
stones". The heaps that are present are a multiset of whole numbers, the numbers of stones in them.
The proof counts pairs of stones, as the reading does: a heap of `h` stones holds `h.choose 2` pairs
that lie together, and a division into `a` and `b` stones separates `a * b` of them.
-/

/-- `Divided n s v`: beginning with one heap of `n` stones and dividing one heap after another into
two non-empty heaps, one can arrive at the heaps `s`, and the products written down add up to `v`. -/
inductive Divided (n : ℕ) : Multiset ℕ → ℕ → Prop
  /-- at the beginning there is one heap, and nothing is written down -/
  | start : Divided n {n} 0
  /-- a heap of `a + b` stones is divided into heaps of `a` and `b` stones -/
  | divide {s : Multiset ℕ} {v a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Divided n ((a + b) ::ₘ s) v) :
      Divided n (a ::ₘ b ::ₘ s) (v + a * b)

/-- Of the pairs in a heap of `a + b` stones, `a * b` are separated when it is divided. -/
theorem choose_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (a + b) 1, Nat.choose_succ_succ' b 1, ih,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- At every moment the sum so far is the number of pairs that lie apart: together with the pairs that
still lie in one heap it gives all pairs. -/
theorem Divided.pairs {n v : ℕ} {s : Multiset ℕ} (h : Divided n s v) :
    v + (s.map fun k => k.choose 2).sum = n.choose 2 := by
  induction h with
  | start => simp
  | divide _ _ _ ih =>
    rw [← ih]
    simp only [Multiset.map_cons, Multiset.sum_cons, choose_add]
    ring

/-- One can take away one stone after another: `k` stones alone, and a heap of `m + 1`. -/
theorem exists_divided (k m : ℕ) :
    ∃ v, Divided (m + 1 + k) ((m + 1) ::ₘ Multiset.replicate k 1) v := by
  induction k generalizing m with
  | zero => exact ⟨0, Divided.start⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (m + 1)
    refine ⟨v + (m + 1) * 1, ?_⟩
    rw [Multiset.replicate_succ, show m + 1 + (k + 1) = m + 1 + 1 + k by ring]
    exact Divided.divide (by omega) le_rfl hv

/-- The claim `m4`. -/
theorem certificate :
    -- if at the end every heap has one stone, the sum is `n (n - 1) / 2`, however one divides
    (∀ (n : ℕ) (s : Multiset ℕ) (v : ℕ), 1 ≤ n → Divided n s v → (∀ k ∈ s, k = 1) →
      v = n * (n - 1) / 2) ∧
    -- for ten stones it is 45
    (∀ (s : Multiset ℕ) (v : ℕ), Divided 10 s v → (∀ k ∈ s, k = 1) → v = 45) ∧
    -- for every `n ≥ 1` one can divide until all stones lie alone
    (∀ n : ℕ, 1 ≤ n → ∃ s v, Divided n s v ∧ ∀ k ∈ s, k = 1) ∧
    -- the number of all pairs of ten stones, counted by the larger number of the pair
    ((∀ k ∈ Finset.Icc 1 10, {i ∈ Finset.Icc 1 10 | i < k}.card = k - 1) ∧
      ∑ k ∈ Finset.Icc 1 10, (k - 1) = 45) := by
  have main : ∀ (n : ℕ) (s : Multiset ℕ) (v : ℕ), Divided n s v → (∀ k ∈ s, k = 1) →
      v = n * (n - 1) / 2 := by
    intro n s v h hs
    have h0 : (s.map fun k => k.choose 2).sum = 0 := by
      rw [Multiset.sum_eq_zero_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
      rw [hs k hk]; rfl
    have := h.pairs
    rw [h0, add_zero] at this
    rw [this, Nat.choose_two_right]
  refine ⟨fun n s v _ => main n s v, fun s v h hs => main 10 s v h hs, fun n hn => ?_,
    by decide, by decide⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v, hv⟩ := exists_divided k 0
  refine ⟨_, v, by simpa using hv, fun j hj => ?_⟩
  rcases Multiset.mem_cons.1 hj with h | h
  · exact h
  · exact Multiset.eq_of_mem_replicate h

end Arche.Developments.SameNumber.Claim4
