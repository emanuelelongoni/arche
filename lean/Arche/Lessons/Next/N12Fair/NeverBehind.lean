import Arche.Lessons.Next.N12Fair.Ballot
import Arche.Lessons.Next.N12Fair.Shared

/-!
# Never behind

An order of the `a + b` votes is given by the places of the votes for B, a set of `b` numbers below
`a + b`. The orders of the ballot theorem are those of `Counting/Ballot.lean`, given by the places of
the votes for A.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.NeverBehind
open Finset Arche.Lessons.FiniteChance
open Counting.Ballot (Orders vote total)
open scoped Classical

/-- The orders of `a` votes for A and `b` votes for B: the places of the votes for B. -/
abbrev Order (a b : ℕ) := {S : Finset ℕ // S ∈ powersetCard b (range (a + b))}

variable {a b : ℕ}

/-- The vote number `i`, counted from `0`: `1` for A and `-1` for B. -/
def ballot (S : Finset ℕ) (i : ℕ) : ℤ := if i ∈ S then -1 else 1

/-- The lead of A after `k` votes. -/
def lead (S : Finset ℕ) (k : ℕ) : ℤ := ∑ i ∈ range k, ballot S i

lemma order_card (a b : ℕ) : Fintype.card (Order a b) = (a + b).choose b := by
  rw [Fintype.card_coe, card_powersetCard, card_range]

lemma lead_all (n : ℕ) {S : Finset ℕ} (h : S ⊆ range n) : lead S n = n - 2 * S.card := by
  have e (i : ℕ) : ballot S i = 1 - 2 * (if i ∈ S then 1 else 0) := by
    unfold ballot; split <;> norm_num
  simp only [lead, e, sum_sub_distrib, ← mul_sum, sum_boole]
  rw [filter_mem_eq_inter, inter_eq_right.2 h]
  simp

/-! ## Step 1: one more vote -/

section
variable [NeZero (a + 1 + b)]

/-- Put one vote for A before the first vote: the places of the votes for A among `a + 1 + b`. -/
def more (a b : ℕ) (S : Finset ℕ) [NeZero (a + 1 + b)] : Finset (ZMod (a + 1 + b)) :=
  univ.filter fun z => z.val = 0 ∨ z.val - 1 ∉ S

lemma mem_more (S : Finset ℕ) {i : ℕ} (hi : i < a + 1 + b) :
    ((i : ℕ) : ZMod (a + 1 + b)) ∈ more a b S ↔ i = 0 ∨ i - 1 ∉ S := by
  rw [more, mem_filter, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  simp

/-- With one more vote the lead is larger by one at each moment. -/
lemma larger {c : ℕ} (S : Finset ℕ) (T : Orders (a + 1 + b) c) (hT : T.val = more a b S) {k : ℕ}
    (hk : k ≤ a + b) : Ballot.lead T (k + 1) = lead S k + 1 := by
  rw [Ballot.lead, sum_range_succ', lead]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    simp only [vote, hT, Int.cast_natCast, mem_more S (show i + 1 < a + 1 + b by omega)]
    by_cases h : i ∈ S <;> simp [ballot, h]
  · simp only [vote, hT, Int.cast_natCast, mem_more S (show 0 < a + 1 + b by omega)]
    simp

lemma more_card (S : Order a b) : (more a b S.val).card = a + 1 := by
  obtain ⟨sub, card⟩ := mem_powersetCard.1 S.2
  have t := Ballot.lead_all (⟨more a b S.val, rfl⟩ : Orders (a + 1 + b) (more a b S.val).card)
  have l := larger S.val (⟨more a b S.val, rfl⟩ : Orders (a + 1 + b) _) rfl (le_refl (a + b))
  rw [lead_all _ sub, card, show a + b + 1 = a + 1 + b by omega] at l
  omega

/-- The order with one more vote for A at the beginning. -/
def first (S : Order a b) : Orders (a + 1 + b) (a + 1) := ⟨more a b S.val, more_card S⟩

/-- A is never behind exactly if, with one more vote at the beginning, A is always ahead. -/
lemma ahead_iff (S : Order a b) : (∀ k ≤ a + b, 0 ≤ lead S.val k) ↔
    ∀ k, 0 < k → k ≤ a + 1 + b → 0 < Ballot.lead (first S) k := by
  constructor
  · intro h k k0 hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [larger S.val (first S) rfl (by omega)]
    have := h j (by omega); omega
  · intro h k hk
    have := h (k + 1) (by omega) (by omega)
    rw [larger S.val (first S) rfl hk] at this
    omega

lemma first_injective : Function.Injective (first (a := a) (b := b)) := by
  intro S T e
  have e' : more a b S.val = more a b T.val := congrArg Subtype.val e
  apply Subtype.ext
  ext i
  by_cases hi : i < a + b
  · have s := mem_more (a := a) (b := b) S.val (i := i + 1) (by omega)
    have t := mem_more (a := a) (b := b) T.val (i := i + 1) (by omega)
    rw [e', t] at s
    simpa [not_iff_not] using s.symm
  · have out (U : Order a b) : i ∉ U.val := fun h =>
      hi (mem_range.1 ((mem_powersetCard.1 U.2).1 h))
    exact iff_of_false (out S) (out T)

/-- An order in which A is always ahead begins with a vote for A. Leave it out. -/
lemma leave_out (T : Orders (a + 1 + b) (a + 1))
    (h : ∀ k, 0 < k → k ≤ a + 1 + b → 0 < Ballot.lead T k) : ∃ S : Order a b, first S = T := by
  have begins : ((0 : ℕ) : ZMod (a + 1 + b)) ∈ T.val := by
    have := h 1 one_pos (by omega)
    rw [Ballot.lead, sum_range_one, vote, Int.cast_natCast] at this
    by_contra no
    rw [ite_eq_right no] at this
    omega
  let S : Finset ℕ := (range (a + b)).filter fun i => ((i + 1 : ℕ) : ZMod (a + 1 + b)) ∉ T.val
  have back : more a b S = T.val := by
    ext z
    obtain ⟨i, hi, rfl⟩ : ∃ i < a + 1 + b, ((i : ℕ) : ZMod (a + 1 + b)) = z :=
      ⟨z.val, z.val_lt, ZMod.natCast_zmod_val z⟩
    rw [mem_more S hi]
    rcases i with _ | i
    · exact iff_of_true (Or.inl rfl) begins
    · have : i < a + b := by omega
      simp only [S, mem_filter, mem_range, this, true_and, Nat.add_sub_cancel, not_not,
        Nat.succ_ne_zero, false_or]
  have sub : S ⊆ range (a + b) := filter_subset _ _
  have card : S.card = b := by
    have t := Ballot.lead_all T
    have l := larger S T back.symm (le_refl (a + b))
    rw [lead_all _ sub, show a + b + 1 = a + 1 + b by omega] at l
    omega
  exact ⟨⟨S, mem_powersetCard.2 ⟨sub, card⟩⟩, Subtype.ext back⟩

/-- Step 1. The orders of both kinds correspond to each other. -/
lemma correspond : #{S : Order a b | ∀ k ≤ a + b, 0 ≤ lead S.val k} =
    #{T : Orders (a + 1 + b) (a + 1) | ∀ k, 0 < k → k ≤ a + 1 + b → 0 < Ballot.lead T k} := by
  refine card_bij (fun S _ => first S) (fun S hS => ?_) (fun S _ T _ e => first_injective e)
    fun T hT => ?_
  · exact mem_filter.2 ⟨mem_univ _, (ahead_iff S).1 (mem_filter.1 hS).2⟩
  · have hT := (mem_filter.1 hT).2
    obtain ⟨S, rfl⟩ := leave_out T hT
    exact ⟨S, mem_filter.2 ⟨mem_univ _, (ahead_iff S).2 hT⟩, rfl⟩

end

/-! ## Step 2: count -/

/-- `x.prob.martingales.never-behind.solution`. A gets `a` votes and B gets `b ≤ a`. If all orders are
equally likely, A is never behind with the chance `(a + 1 - b) / (a + 1)`; the number of these orders
is this share of the number `(a + b).choose b` of all orders. -/
theorem never_behind (a b : ℕ) (h : b ≤ a) :
    (∀ _ : Nonempty (Order a b), Space.P (Space.uniform (Order a b))
      (fun S => ∀ k ≤ a + b, 0 ≤ lead S.val k) = ((a : ℝ) + 1 - b) / (a + 1)) ∧
    Nonempty (Order a b) ∧
    Fintype.card (Order a b) = (a + b).choose b ∧
    (#{S : Order a b | ∀ k ≤ a + b, 0 ≤ lead S.val k} : ℝ) =
      ((a : ℝ) + 1 - b) / (a + 1) * (a + b).choose b := by
  let _ : NeZero (a + 1 + b) := ⟨by omega⟩
  have a1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have ab : (a : ℝ) + 1 + b ≠ 0 := by positivity
  -- the ballot theorem for `a + 1` votes against `b`
  have ahead := (Ballot.ballot (a + 1) b (by omega)).2.2
  -- `(a + b + 1).choose b = (a + b + 1) / (a + 1) * (a + b).choose b`
  have binom : ((a + 1 + b).choose (a + 1) : ℝ) =
      ((a : ℝ) + 1 + b) / (a + 1) * (a + b).choose b := by
    have k : (a + b + 1) * (a + b).choose a = (a + b + 1).choose (a + 1) * (a + 1) :=
      Nat.add_one_mul_choose_eq (a + b) a
    rw [Nat.choose_symm_add] at k
    have k' := congrArg (Nat.cast (R := ℝ)) k
    push_cast at k'
    rw [show a + 1 + b = a + b + 1 by omega, div_mul_eq_mul_div, eq_div_iff a1]
    linarith
  have number : (#{S : Order a b | ∀ k ≤ a + b, 0 ≤ lead S.val k} : ℝ) =
      ((a : ℝ) + 1 - b) / (a + 1) * (a + b).choose b := by
    rw [correspond]
    refine ahead.trans ?_
    rw [binom]
    push_cast
    field_simp
  have pos : 0 < (a + b).choose b := Nat.choose_pos (by omega)
  refine ⟨fun hne => ?_, Fintype.card_pos_iff.1 (by rwa [order_card]), order_card a b, number⟩
  rw [Shared.share, number, order_card,
    mul_div_cancel_right₀ _ (by exact_mod_cast pos.ne')]

end Arche.Lessons.Next.N12Fair.NeverBehind
