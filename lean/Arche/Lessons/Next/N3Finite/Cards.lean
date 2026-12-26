import Arche.Lessons.Next.N3Finite.SharedE

/-! Five colours tell five cards: the ring of 31 cards with the rule `u (k+5) = u (k+2) + u k`. -/

namespace Arche.Lessons.Next.N3Finite.Cards

open Polynomial LongestSequence SharedE

/-- The colours of the pack from the top: `1` is red and `0` is black. -/
def digits : List (ZMod 2) :=
  [0,0,0,0,1,0,0,1,0,1,1,0,0,1,1,1,1,1,0,0,0,1,1,0,1,1,1,0,1,0,1]

/-- The colours around the ring: after the last card one goes on with the first. -/
def ring (k : ℕ) : ZMod 2 := digits.getD (k % 31) 0

/-- The rule `u (k+5) = u (k+2) + u k`. -/
def rule : Fin 5 → ZMod 2 := ![1, 0, 1, 0, 0]

/-- The pack after some cuts; the cards are named by their first places `0, …, 30`. A cut at `s`
puts the `s` upper cards under the others. -/
def pack (cuts : List ℕ) : List (Fin 31) := cuts.foldl List.rotate (List.finRange 31)

/-- The colour of a card. -/
def colour (x : Fin 31) : ZMod 2 := ring x

theorem ring_add (k : ℕ) : ring (k + 31) = ring k := by simp [ring]

theorem ring_rule (k : ℕ) : ring (k + 5) = ring (k + 2) + ring k := by
  have h : ∀ m < 31, ring (m + 5) = ring (m + 2) + ring m := by decide
  have e := h (k % 31) (Nat.mod_lt _ (by norm_num))
  simpa [ring, Nat.add_mod] using e

theorem follows : Follows rule ring := by
  intro k
  rw [ring_rule]
  simp [rule, Fin.sum_univ_succ, add_comm]

theorem poly : rulePoly rule = X ^ 5 + X ^ 2 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  simp [rulePoly, rule, Fin.sum_univ_succ]
  linear_combination (-X ^ 2 - 1) * h2

/-- No root, and `X ^ 5 + X ^ 2 + 1` becomes `1` modulo `X ^ 2 + X + 1`. -/
theorem irreducible : Irreducible (rulePoly rule) := by
  refine irreducible_of (rulePoly_monic _) (Or.inr (rulePoly_natDegree _)) ?_ ?_ ?_
  · rw [poly]; simp
  · rw [poly]; simp; decide
  · rw [poly]
    intro h
    refine not_dvd one_ne_zero (by simp) ?_
    have h2 : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
    have e : (1 : (ZMod 2)[X]) =
        (X ^ 5 + X ^ 2 + 1) - (X ^ 2 + X + 1) * (X ^ 2 * (X - 1)) := by
      linear_combination (-X ^ 2) * h2
    have := dvd_sub h (dvd_mul_right (X ^ 2 + X + 1 : (ZMod 2)[X]) (X ^ 2 * (X - 1)))
    rwa [← e] at this

instance : Fact (Irreducible (rulePoly rule)) := ⟨irreducible⟩

theorem rule_zero : rule 0 ≠ 0 := by decide

theorem card_field : Nat.card (AdjoinRoot (rulePoly rule)) = 32 := by
  rw [card_adjoin]; simp

/-- The order divides the prime `31` and is not `1`. -/
theorem order : orderOf (AdjoinRoot.root (rulePoly rule)) = 31 := by
  have h := order_dvd (c := rule) rule_zero
  rw [show Nat.card (ZMod 2) ^ 5 - 1 = 31 by simp] at h
  rcases (Nat.dvd_prime (by norm_num)).1 h with h | h
  · rw [orderOf_eq_one_iff] at h
    exact (root_pow_ne_one (c := rule) (m := 1) le_rfl (by norm_num) (by rw [h, one_pow])).elim
  · exact h

theorem generates : Generates (AdjoinRoot.root (rulePoly rule)) := by
  have : Finite (AdjoinRoot (rulePoly rule)) :=
    Nat.finite_of_card_ne_zero (by rw [card_field]; norm_num)
  exact generates_of_orderOf (root_ne_zero rule_zero) (by rw [order, card_field])

/-- By the theorem on the longest sequence, each pattern except `00000` occurs exactly once. -/
theorem patterns : (∀ k, window 5 ring k ≠ 0) ∧
    ∀ v : Fin 5 → ZMod 2, v ≠ 0 → ∃! k, k < 31 ∧ window 5 ring k = v := by
  have h := (((longest_sequence.{0, 0} (ZMod 2) 2 (by simp) 5).1 rule rule_zero).2
    ⟨irreducible⟩).2.2.2 generates ring follows ⟨4, by decide⟩
  simpa using h

/-- `16` of the `31` patterns begin with red. -/
theorem sixteen : ((Finset.range 31).filter fun k => ring k = 1).card = 16 := by
  have h : (Finset.univ.filter fun v : Fin 5 → ZMod 2 => v ≠ 0 ∧ v 0 = 1).card = 16 := by decide
  rw [← h]
  refine Finset.card_bij (fun k _ => window 5 ring k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨patterns.1 k, by simpa [window] using (Finset.mem_filter.1 hk).2⟩
  · intro k hk l hl e
    simp only [Finset.mem_filter, Finset.mem_range] at hk hl
    exact (patterns.2 _ (patterns.1 l)).unique ⟨hk.1, e⟩ ⟨hl.1, rfl⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨k, ⟨hk, e⟩, -⟩ := patterns.2 v hv.1
    refine ⟨k, ?_, e⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hk, ?_⟩
    rw [← hv.2, ← e]
    simp [window]

/-- Cuts only change where one begins on the ring. -/
theorem pack_eq (cuts : List ℕ) : ∃ s < 31, pack cuts = (List.finRange 31).rotate s := by
  have h : ∀ (cuts : List ℕ) (l : List (Fin 31)), cuts.foldl List.rotate l = l.rotate cuts.sum := by
    intro cuts
    induction cuts with
    | nil => simp
    | cons a t ih => intro l; rw [List.foldl_cons, ih, List.rotate_rotate, List.sum_cons]
  refine ⟨cuts.sum % 31, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [pack, h, ← List.rotate_mod, List.length_finRange]

theorem top_five : ∀ s < 31, (((List.finRange 31).rotate s).take 5).map colour =
    List.ofFn (window 5 ring s) := by decide

/-- The colours of the five upper cards name them, and at least one is red. -/
theorem trick (cuts cuts' : List ℕ)
    (h : ((pack cuts).take 5).map colour = ((pack cuts').take 5).map colour) :
    (pack cuts).take 5 = (pack cuts').take 5 := by
  obtain ⟨s, hs, e⟩ := pack_eq cuts
  obtain ⟨t, ht, e'⟩ := pack_eq cuts'
  rw [e, e', top_five s hs, top_five t ht] at h
  have := (patterns.2 _ (patterns.1 t)).unique ⟨hs, List.ofFn_injective h⟩ ⟨ht, rfl⟩
  rw [e, e', this]

theorem one_stands (cuts : List ℕ) : ∃ x ∈ (pack cuts).take 5, colour x = 1 := by
  obtain ⟨s, hs, e⟩ := pack_eq cuts
  by_contra! hne
  have two : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  apply patterns.1 s
  funext i
  have mem : window 5 ring s i ∈ List.ofFn (window 5 ring s) := List.mem_ofFn.2 ⟨i, rfl⟩
  rw [← top_five s hs, List.mem_map] at mem
  obtain ⟨x, hx, hx'⟩ := mem
  rw [← hx']
  exact two _ (hne x (by rwa [e]))

/-- `fld.power.eg-cards`. -/
theorem cards :
    -- the rule around the ring
    digits.length = 31 ∧ (∀ k, ring (k + 31) = ring k) ∧
    (∀ k, ring (k + 5) = ring (k + 2) + ring k) ∧
    (∀ k, ring (k + 5) = 1 ↔ (ring (k + 2) = 1 ∧ ring k ≠ 1) ∨ (ring k = 1 ∧ ring (k + 2) ≠ 1)) ∧
    -- the field and the order
    rulePoly rule = X ^ 5 + X ^ 2 + 1 ∧ Irreducible (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
    Nat.card (AdjoinRoot (rulePoly rule)) = 32 ∧
    orderOf (AdjoinRoot.root (rulePoly rule)) = 31 ∧
    -- the patterns
    (∀ k, window 5 ring k ≠ 0) ∧
    (∀ v : Fin 5 → ZMod 2, v ≠ 0 → ∃! k, k < 31 ∧ window 5 ring k = v) ∧
    ((Finset.range 31).filter fun k => ring k = 1).card = 16 ∧
    -- the trick, after any cuts
    (∀ cuts cuts' : List ℕ, ((pack cuts).take 5).map colour = ((pack cuts').take 5).map colour →
      (pack cuts).take 5 = (pack cuts').take 5) ∧
    ∀ cuts : List ℕ, ∃ x ∈ (pack cuts).take 5, colour x = 1 := by
  refine ⟨rfl, ring_add, ring_rule, fun k => ?_, poly, poly ▸ irreducible, card_field, order,
    patterns.1, patterns.2, sixteen, trick, one_stands⟩
  rw [ring_rule]
  generalize ring (k + 2) = x
  generalize ring k = y
  revert x y
  decide

end Arche.Lessons.Next.N3Finite.Cards
