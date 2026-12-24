import Arche.Lessons.Approximate.SetCover
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Two rows beaten by columns, and covering as much as possible with few sets. The greedy rule is
that of `SetCover.lean`.
-/

namespace Arche.Lessons.Approximate.FewSets
open Finset SetCover

section Few
variable {U ι : Type*} [DecidableEq U]

/-- Choices of the rule without the condition for stopping: each step takes a set with the most
elements not yet covered. If nothing new can be covered, every set is such a set. -/
inductive Choices (S : ι → Finset U) : List ι → Prop
  | nil : Choices S []
  | cons {l : List ι} {i : ι} : Choices S l → Best S (covered S l) i → Choices S (i :: l)

variable {S : ι → Finset U}

/-- Step 1. `T` consists of `k` sets that cover `N` elements, `C` is what is covered so far, and
`i` is the choice of the rule. -/
lemma step1 {k N : ℕ} (hk : 1 ≤ k) {T : Finset ι} (hT : #T = k) (hN : #(T.biUnion S) = N)
    {C : Finset U} {i : ι} (h : Best S C i) :
    (N : ℝ) - #(S i ∪ C) ≤ (1 - 1 / k) * (N - #C) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have missing : (N : ℝ) - #C ≤ #(T.biUnion S \ C) := by
    have := le_card_sdiff C (T.biUnion S)
    have : N ≤ #(T.biUnion S \ C) + #C := by omega
    have : (N : ℝ) ≤ #(T.biUnion S \ C) + #C := by exact_mod_cast this
    linarith
  -- one of the `k` sets contains the share `1/k` of what is missing
  obtain ⟨j, hj, share⟩ : ∃ j ∈ T, ((N : ℝ) - #C) / k ≤ #(S j \ C) := by
    by_contra small
    push Not at small
    have ne : T.Nonempty := card_pos.mp (by omega)
    have a : (#(T.biUnion S \ C) : ℝ) ≤ ∑ j ∈ T, (#(S j \ C) : ℝ) := by
      have e : T.biUnion S \ C = T.biUnion fun j => S j \ C := by
        ext u; simp only [mem_sdiff, mem_biUnion]; tauto
      rw [e]; exact_mod_cast card_biUnion_le
    have b := sum_lt_sum_of_nonempty ne small
    rw [sum_const, hT, nsmul_eq_mul, mul_div_cancel₀ _ k0.ne'] at b
    linarith
  have best : (#(S j \ C) : ℝ) ≤ #(S i \ C) := by exact_mod_cast h j
  have count : (#(S i ∪ C) : ℝ) = #(S i \ C) + #C := by
    rw [← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]; push_cast; rfl
  have : (1 - 1 / (k : ℝ)) * (N - #C) = N - #C - (N - #C) / k := by ring
  rw [this, count]; linarith

/-- `(1 - 1/k)^k < 1/e`. -/
lemma power {k : ℕ} (hk : 1 ≤ k) : (1 - 1 / (k : ℝ)) ^ k < 1 / Real.exp 1 := by
  rcases hk.eq_or_lt with rfl | h2
  · simpa using Real.exp_pos 1
  have k1 : (1 : ℝ) < k := by exact_mod_cast h2
  have p : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; exact k1
  have lg : Real.log (1 - 1 / (k : ℝ)) < -(1 / k) := by
    have := Real.log_lt_sub_one_of_pos p (by
      have : 0 < 1 / (k : ℝ) := by positivity
      linarith)
    linarith
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow,
    one_div (Real.exp 1), Real.log_inv, Real.log_exp]
  calc (k : ℝ) * Real.log (1 - 1 / k) < k * (-(1 / k)) := by gcongr
    _ = -1 := by field_simp

/-- x.comb.approx.few-sets.solution. `N` is the largest number of elements in the union of `k` of
the sets, and `l` consists of any `k` choices of the greedy rule. -/
theorem few [Fintype ι] (S : ι → Finset U) (some : ∃ i, (S i).Nonempty) {k N : ℕ} (hk : 1 ≤ k)
    (hN : IsGreatest {c | ∃ T : Finset ι, #T = k ∧ #(T.biUnion S) = c} N)
    {l : List ι} (hl : Choices S l) (len : l.length = k) :
    (1 - 1 / Real.exp 1) * N < #(covered S l) := by
  obtain ⟨T, hT, eT⟩ := hN.1
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have q : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact k1
  -- some set is not empty, so `N > 0`
  have N0 : 0 < N := by
    obtain ⟨i, u, hu⟩ := some
    have kι : k ≤ Fintype.card ι := hT ▸ card_le_univ T
    obtain ⟨T', h1, h2⟩ := exists_superset_card_eq (s := {i}) (by simpa using hk) kι
    exact (card_pos.mpr ⟨u, mem_biUnion.mpr ⟨i, h1 (mem_singleton_self i), hu⟩⟩).trans_le
      (hN.2 ⟨T', h2, rfl⟩)
  -- Step 1, applied once for each choice
  have all : ∀ {l : List ι}, Choices S l →
      (N : ℝ) - #(covered S l) ≤ (1 - 1 / k) ^ l.length * N := by
    intro l hl
    induction hl with
    | nil => simp [covered]
    | @cons l i _ hb ih =>
      calc (N : ℝ) - #(covered S (i :: l)) ≤ (1 - 1 / k) * (N - #(covered S l)) :=
            step1 hk hT eT hb
        _ ≤ (1 - 1 / k) * ((1 - 1 / k) ^ l.length * N) := by gcongr
        _ = _ := by rw [List.length_cons]; ring
  have a := all hl
  rw [len] at a
  have b := mul_lt_mul_of_pos_right (power hk) (show (0 : ℝ) < N by exact_mod_cast N0)
  linarith

end Few

section Rows

/-- The places of the table: a row and a column; block `i` has `2^i` columns, `i = 0, …, q-1`. -/
abbrev Place (q : ℕ) := Bool × Σ i : Fin q, Fin (2 ^ (i : ℕ))

/-- The given sets: the two rows and the `q` blocks. -/
def sets (q : ℕ) : Bool ⊕ Fin q → Finset (Place q)
  | .inl b => {p | p.1 = b}
  | .inr i => {p | p.2.1 = i}

variable {q : ℕ}

lemma card_columns (m : ℕ) (hm : m ≤ q) :
    #{c : Σ i : Fin q, Fin (2 ^ (i : ℕ)) | (c.1 : ℕ) < m} = 2 ^ m - 1 := by
  have e : ({c : Σ i : Fin q, Fin (2 ^ (i : ℕ)) | (c.1 : ℕ) < m} : Finset _) =
      ({i : Fin q | (i : ℕ) < m} : Finset (Fin q)).sigma fun _ => univ := by ext; simp
  rw [e, card_sigma]
  simp only [card_univ, Fintype.card_fin]
  have g : ∑ k ∈ range m, 2 ^ k = 2 ^ m - 1 := by simpa using Nat.geomSum_eq (le_refl 2) m
  rw [← g]
  refine sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact Fin.ext h
  · intro j hj; exact ⟨⟨j, by simp at hj; omega⟩, by simpa using hj, rfl⟩
  · intro i _; rfl

/-- There are `2^(q+1) - 2` places. -/
lemma card_place (q : ℕ) : Fintype.card (Place q) = 2 ^ (q + 1) - 2 := by
  have h := card_columns (q := q) q le_rfl
  rw [filter_true_of_mem (fun c _ => c.1.2), card_univ] at h
  rw [Fintype.card_prod, h, Fintype.card_bool, pow_succ]; omega

/-- What is covered when exactly the blocks with numbers `≥ m` have been taken. -/
def from' (m : ℕ) : Finset (Place q) := {p | m ≤ (p.2.1 : ℕ)}

/-- Then a row has `2^m - 1` places that are not covered. -/
lemma row_rest {m : ℕ} (hm : m ≤ q) (b : Bool) :
    #(sets q (.inl b) \ from' m) = 2 ^ m - 1 := by
  have e : sets q (.inl b) \ from' m =
      ({b} : Finset Bool) ×ˢ
        ({c : Σ i : Fin q, Fin (2 ^ (i : ℕ)) | (c.1 : ℕ) < m} : Finset _) := by
    ext p
    simp only [sets, from', mem_sdiff, mem_filter_univ, mem_product, mem_singleton, not_le]
  rw [e, card_product, card_columns m hm]; simp

/-- A block has `2^(i+1)` places. -/
lemma card_block (i : Fin q) : #(sets q (.inr i)) = 2 ^ ((i : ℕ) + 1) := by
  have e : sets q (.inr i) = (univ : Finset Bool) ×ˢ
      (({i} : Finset (Fin q)).sigma fun _ => univ) := by
    ext p; simp [sets]
  rw [e, card_product, card_sigma]; simp [pow_succ, mul_comm]

lemma block_rest {m : ℕ} (i : Fin q) :
    #(sets q (.inr i) \ from' m) = if (i : ℕ) < m then 2 ^ ((i : ℕ) + 1) else 0 := by
  split_ifs with h
  · rw [← card_block i]; congr 1
    ext p; simp only [sets, from', mem_sdiff, mem_filter_univ]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, by omega⟩
  · rw [card_eq_zero]
    ext p; simp only [sets, from', mem_sdiff, mem_filter_univ, notMem_empty, iff_false]
    rintro ⟨rfl, h'⟩; exact h' (by omega)

/-- With exactly the blocks `≥ m + 1` taken, the rule has to take the block `m`. -/
lemma forced {m : ℕ} (hm : m < q) {x : Bool ⊕ Fin q} (h : Best (sets q) (from' (m + 1)) x) :
    x = .inr ⟨m, hm⟩ := by
  have b := h (.inr ⟨m, hm⟩)
  rw [block_rest, ite_eq_left (by simp)] at b
  have p : 0 < 2 ^ (m + 1) := by positivity
  rcases x with r | i
  · rw [row_rest (by omega)] at b; simp only at b; omega
  · rw [block_rest] at b
    split_ifs at b with hi
    · have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp b
      congr 1; ext; simp only at this ⊢; omega
    · simp only at b; omega

/-- Every run takes the blocks from the largest one downwards. -/
lemma run_blocks {l : List (Bool ⊕ Fin q)} (h : Run (sets q) l) :
    ∃ m ≤ q, l = ((List.finRange q).drop m).map .inr ∧ covered (sets q) l = from' m := by
  induction h with
  | nil =>
    refine ⟨q, le_rfl, by simp, ?_⟩
    ext p; simp [covered, from']
  | @cons l x _ hC hb ih =>
    obtain ⟨m, hm, rfl, e⟩ := ih
    rw [e] at hC hb
    rcases m with _ | m
    · exact absurd (by ext p; simp [from']) hC
    obtain rfl := forced (by omega) hb
    refine ⟨m, by omega, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons (i := m) (by simp; omega)]; simp
    · rw [covered, e]
      ext p; simp only [sets, from', mem_union, mem_filter_univ, Fin.ext_iff]; omega

/-- The rule takes all `q` blocks. -/
lemma run_all (hq : 1 ≤ q) {l : List (Bool ⊕ Fin q)} (h : Finished (sets q) l) :
    l = (List.finRange q).map .inr := by
  obtain ⟨m, hm, e, c⟩ := run_blocks h.1
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · simpa using e
  have : ((true, ⟨⟨0, hq⟩, ⟨0, by simp⟩⟩) : Place q) ∈ from' m := by
    rw [← c, h.2]; exact mem_univ _
  simp [from'] at this; omega

/-- The two rows cover everything, and one of the sets is not enough. -/
lemma best_two (hq : 2 ≤ q) :
    IsLeast {n | ∃ T : Finset (Bool ⊕ Fin q), #T = n ∧ ∀ u, ∃ i ∈ T, u ∈ sets q i} 2 := by
  let z (b : Bool) : Place q := (b, ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩)
  let o (b : Bool) : Place q := (b, ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩)
  constructor
  · refine ⟨{.inl true, .inl false}, card_pair (by simp), fun u => ?_⟩
    rcases hu : u.1
    · exact ⟨.inl false, by simp, by simpa [sets] using hu⟩
    · exact ⟨.inl true, by simp, by simpa [sets] using hu⟩
  · rintro n ⟨T, rfl, cov⟩
    by_contra small
    have c1 : #T ≤ 1 := by omega
    obtain ⟨i, hi, h1⟩ := cov (z true)
    obtain ⟨j, hj, h2⟩ := cov (z false)
    obtain ⟨k, hk, h3⟩ := cov (o true)
    obtain rfl := card_le_one.mp c1 i hi j hj
    obtain rfl := card_le_one.mp c1 i hi k hk
    rcases i with b | i
    · simp [sets, z] at h1 h2; simp [h1] at h2
    · simp only [sets, z, o, mem_filter_univ] at h1 h3
      rw [← h3] at h1; simp at h1

/-- comb.approx.eg-two-rows. First part: the number of places, the best number `2`, the largest set
has `2^q` places, and every finished run takes exactly the `q` blocks, the largest first (the
list has the latest first), so `log₂(n+2) - 1` sets. Second part: `q = 4`. Third part: if the
greedy rule always takes at most `f(|U|)·k` sets, then `f` does not grow more slowly than the
logarithm. -/
theorem twoRows :
    (∀ q, 2 ≤ q → Fintype.card (Place q) = 2 ^ (q + 1) - 2 ∧
      (∀ b, #(sets q (.inl b)) = 2 ^ q - 1) ∧ (∀ i, #(sets q (.inr i)) = 2 ^ ((i : ℕ) + 1)) ∧
      IsLeast {n | ∃ T : Finset (Bool ⊕ Fin q), #T = n ∧ ∀ u, ∃ i ∈ T, u ∈ sets q i} 2 ∧
      (∃ l, Finished (sets q) l) ∧
      ∀ l, Finished (sets q) l → l = (List.finRange q).map .inr ∧ l.length = q ∧
        (l.length : ℝ) = Real.logb 2 (Fintype.card (Place q) + 2) - 1) ∧
    (Fintype.card (Place 4) = 30 ∧ ∀ l, Finished (sets 4) l →
      l.reverse.map (fun i => #(sets 4 i)) = [16, 8, 4, 2]) ∧
    ∀ f : ℕ → ℝ, (∀ (U ι : Type) [Fintype U] [DecidableEq U] [Fintype ι] (S : ι → Finset U)
        (k : ℕ) (l : List ι),
        IsLeast {n | ∃ T : Finset ι, #T = n ∧ ∀ u, ∃ i ∈ T, u ∈ S i} k → Finished S l →
        (l.length : ℝ) ≤ f (Fintype.card U) * k) →
      ¬ f =o[Filter.atTop] fun n : ℕ => Real.log n := by
  have cov (q : ℕ) (u : Place q) : ∃ i, u ∈ sets q i := ⟨.inl u.1, by simp [sets]⟩
  have two (q : ℕ) : 2 ≤ 2 ^ (q + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := q); omega
  refine ⟨fun q hq => ⟨card_place q, fun b => ?_, card_block, best_two hq,
    exists_finished (cov q), fun l h => ?_⟩, ⟨by rw [card_place]; norm_num, fun l h => ?_⟩, ?_⟩
  · have := row_rest (q := q) le_rfl b
    rwa [show sets q (.inl b) \ from' q = sets q (.inl b) by
      rw [_root_.sdiff_eq_self_iff_disjoint, disjoint_left]
      intro p hp _
      have := p.2.1.2
      simp [from'] at hp; omega] at this
  · have e := run_all (by omega) h
    have len : l.length = q := by rw [e]; simp
    refine ⟨e, len, ?_⟩
    rw [len, card_place, Nat.cast_sub (two q)]
    push_cast
    rw [sub_add_cancel, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [run_all (by norm_num) h, ← List.map_reverse, List.map_map]
    simp only [Function.comp_def, card_block]
    decide
  · intro f hf small
    have tend : Filter.Tendsto (fun q => Fintype.card (Place q)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun q => ?_) Filter.tendsto_id
      rw [card_place, pow_succ]
      have := q.lt_two_pow_self
      simp only [id]; omega
    have ev := tend.eventually (small.bound (show (0 : ℝ) < 1 / 4 by norm_num))
    obtain ⟨q, h1, hq⟩ := (ev.and (Filter.eventually_ge_atTop 2)).exists
    obtain ⟨l, hl⟩ := exists_finished (cov q)
    have b := hf _ _ (sets q) 2 l (best_two hq) hl
    rw [show l.length = q by rw [run_all (by omega) hl]; simp] at b
    have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have n1 : (1 : ℝ) ≤ Fintype.card (Place q) := by
      have : 1 ≤ Fintype.card (Place q) := by
        rw [card_place, pow_succ]
        have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast this
    have lg : Real.log (Fintype.card (Place q)) ≤ (q + 1) * 1 := by
      calc Real.log (Fintype.card (Place q)) ≤ Real.log ((2 : ℝ) ^ (q + 1)) := by
            refine Real.log_le_log (by linarith) ?_
            rw [card_place]; exact_mod_cast Nat.sub_le _ _
        _ = (q + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ _ := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            gcongr; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg n1)] at h1
    have := le_abs_self (f (Fintype.card (Place q)))
    push_cast at b
    linarith

end Rows
end Arche.Lessons.Approximate.FewSets
