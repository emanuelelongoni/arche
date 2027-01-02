import Arche.Lessons.Complexity.SubsetSumTable
import Arche.Lessons.Next.N13NearlyBest.HalfBag
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor

/-!
# The table for the rounded values

Part (b) of `comb.approx.knapsack`: the procedure with a count of its operations, the recursion for
the least weights, the way back through the table, and the four inequalities.
-/

namespace Arche.Lessons.Next.N13NearlyBest.KnapsackTable

open Function Finset
open Complexity.SubsetSumTable (Count plus le result_pure cost_pure result_bind cost_bind result_plus
  cost_plus result_le cost_le)

/-! ### Procedures

`Count`, `plus` and `le` count additions and comparisons. -/

/-- One addition of a negative number. -/
def minus (a b : ℕ) : Count ℕ := (a - b, 1)
/-- One rounding: the integral part of a quotient. -/
def quot (a b : ℚ) : Count ℕ := (⌊a / b⌋₊, 1)

@[simp] lemma result_minus (a b : ℕ) : (minus a b).result = a - b := rfl
@[simp] lemma cost_minus (a b : ℕ) : (minus a b).cost = 1 := rfl
@[simp] lemma result_quot (a b : ℚ) : (quot a b).result = ⌊a / b⌋₊ := rfl
@[simp] lemma cost_quot (a b : ℚ) : (quot a b).cost = 1 := rfl

section
variable {ι : Type} [DecidableEq ι]

/-- The largest of the numbers `v i`. -/
def largest (v : ι → ℕ) : List ι → Count ℕ
  | [] => pure 0
  | i :: L => do
    let a ← largest v L
    if ← le a (v i) then pure (v i) else pure a

omit [DecidableEq ι] in
lemma largest_result (v : ι → ℕ) (L : List ι) :
    (∀ i ∈ L, v i ≤ (largest v L).result) ∧
      (L ≠ [] → ∃ i ∈ L, (largest v L).result = v i) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases h : (largest v L).result ≤ v i
    · have e : (largest v (i :: L)).result = v i := by simp [largest, h]
      rw [e]
      refine ⟨fun j hj => ?_, fun _ => ⟨i, by simp, rfl⟩⟩
      rcases List.mem_cons.mp hj with rfl | hj
      exacts [le_rfl, (ih.1 j hj).trans h]
    · have e : (largest v (i :: L)).result = (largest v L).result := by simp [largest, h]
      rw [e]
      refine ⟨fun j hj => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        exacts [(not_le.mp h).le, ih.1 j hj]
      · have ne : L ≠ [] := by
          rintro rfl
          exact h (Nat.zero_le _)
        obtain ⟨j, hj, e⟩ := ih.2 ne
        exact ⟨j, List.mem_cons_of_mem _ hj, e⟩

omit [DecidableEq ι] in
lemma largest_cost (v : ι → ℕ) (L : List ι) : (largest v L).cost = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases h : (largest v L).result ≤ v i <;> simp [largest, h, ih]

/-- The rounded values `⌊v i / K⌋`. -/
def roundAll (v : ι → ℕ) (K : ℚ) : List ι → Count (ι → ℕ)
  | [] => pure fun _ => 0
  | i :: L => do
    let f ← roundAll v K L
    let a ← quot (v i) K
    pure (update f i a)

lemma roundAll_result (v : ι → ℕ) (K : ℚ) (L : List ι) :
    ∀ i ∈ L, (roundAll v K L).result i = ⌊(v i : ℚ) / K⌋₊ := by
  induction L with
  | nil => simp
  | cons j L ih =>
    intro i hi
    by_cases h : i = j
    · subst h; simp [roundAll]
    · simpa [roundAll, h] using ih i ((List.mem_cons.mp hi).resolve_left h)

lemma roundAll_cost (v : ι → ℕ) (K : ℚ) (L : List ι) : (roundAll v K L).cost = L.length := by
  induction L with
  | nil => rfl
  | cons j L ih => simp [roundAll, ih]

/-- `n · k` by repeated addition. -/
def times (k : ℕ) : ℕ → Count ℕ
  | 0 => pure 0
  | n + 1 => do
    let a ← times k n
    plus a k

lemma times_spec (k n : ℕ) : (times k n).result = n * k ∧ (times k n).cost = n := by
  induction n with
  | zero => exact ⟨by simp [times], rfl⟩
  | succ n ih => constructor <;> simp [times, ih.1, ih.2]; ring

/-! ### One entry and one row -/

/-- A row of the table: for each `s` the least weight, or `none` for `∞`. -/
abbrev Row := ℕ → Option ℕ

/-- The smaller one of the old entry and `a + w`. -/
def smaller (o : Option ℕ) (b : ℕ) : Count (Option ℕ) :=
  match o with
  | none => pure (some b)
  | some c => do if ← le c b then pure (some c) else pure (some b)

/-- The second number, if there is one. -/
def withThing (w : ℕ) (o : Option ℕ) (t : Option ℕ) : Count (Option ℕ) :=
  match t with
  | none => pure o
  | some a => do
    let b ← plus a w
    smaller o b

/-- `T(j, s)` from the row `T(j-1, ·)`. -/
def entry (w v : ℕ) (T : Row) (s : ℕ) : Count (Option ℕ) := do
  if ← le v s then
    let t ← minus s v
    withThing w (T s) (T t)
  else pure (T s)

lemma smaller_cost (o : Option ℕ) (b : ℕ) : (smaller o b).cost ≤ 1 := by
  cases o with
  | none => simp [smaller]
  | some c => by_cases h : c ≤ b <;> simp [smaller, h]

lemma smaller_result (o : Option ℕ) (b : ℕ) :
    ((smaller o b).result = o ∧ ∃ c, o = some c ∧ c ≤ b) ∨
    ((smaller o b).result = some b ∧ ∀ c, o = some c → b < c) := by
  cases o with
  | none => exact .inr (by simp [smaller])
  | some c =>
    by_cases h : c ≤ b
    · exact .inl (by simp [smaller, h])
    · exact .inr (by simp [smaller, h]; omega)

lemma entry_cost (w v : ℕ) (T : Row) (s : ℕ) : (entry w v T s).cost ≤ 4 := by
  by_cases h : v ≤ s
  · have e : (entry w v T s).cost = 1 + (1 + (withThing w (T s) (T (s - v))).cost) := by
      simp [entry, h]
    rw [e]
    cases T (s - v) with
    | none => simp [withThing]
    | some a => have := smaller_cost (T s) (a + w); simp [withThing]; omega
  · simp [entry, h]

/-- What an entry can be: the old one, if it is not larger than the second number, or the second
number. -/
lemma entry_result (w v : ℕ) (T : Row) (s : ℕ) :
    ((entry w v T s).result = T s ∧ (v ≤ s → ∀ a, T (s - v) = some a → ∃ c, T s = some c ∧
        c ≤ a + w)) ∨
    (v ≤ s ∧ ∃ a, T (s - v) = some a ∧ (entry w v T s).result = some (a + w) ∧
      ∀ c, T s = some c → a + w < c) := by
  by_cases h : v ≤ s
  · have e : (entry w v T s).result = (withThing w (T s) (T (s - v))).result := by simp [entry, h]
    rw [e]
    cases ht : T (s - v) with
    | none => exact .inl ⟨by simp [withThing], by simp⟩
    | some a =>
      have e' : (withThing w (T s) (some a)).result = (smaller (T s) (a + w)).result := by
        simp [withThing]
      rw [e']
      rcases smaller_result (T s) (a + w) with ⟨r, c, hc⟩ | ⟨r, hc⟩
      · refine .inl ⟨r, fun _ a' ha' => ?_⟩
        obtain rfl : a = a' := by simpa using ha'
        exact ⟨c, hc⟩
      · exact .inr ⟨h, a, rfl, r, hc⟩
  · exact .inl ⟨by simp [entry, h], fun h' => absurd h' h⟩

/-- The loop for a row: the entries for `s < n`, with the test and the step of the counter. -/
def fillRow (w v : ℕ) (T : Row) : ℕ → Count Row
  | 0 => pure fun _ => none
  | n + 1 => do
    let new ← fillRow w v T n
    let _ ← le n n
    let e ← entry w v T n
    let _ ← plus n 1
    pure (update new n e)

lemma fillRow_result (w v : ℕ) (T : Row) (n : ℕ) :
    (fillRow w v T n).result = fun s => if s < n then (entry w v T s).result else none := by
  induction n with
  | zero => funext s; simp [fillRow]
  | succ n ih =>
    funext s
    have e : (fillRow w v T (n + 1)).result =
      update (fillRow w v T n).result n (entry w v T n).result := rfl
    rw [e, ih]
    by_cases h : s = n
    · subst h; simp
    · have : s < n + 1 ↔ s < n := by omega
      simp [h, this]

lemma fillRow_cost (w v : ℕ) (T : Row) (n : ℕ) : (fillRow w v T n).cost ≤ 6 * n := by
  induction n with
  | zero => simp [fillRow]
  | succ n ih =>
    have := entry_cost w v T n
    simp [fillRow]; omega

/-! ### The whole table -/

variable (w v : ι → ℕ) (S : ℕ)

/-- `T(0, 0) = 0` and `T(0, s) = ∞` for `s > 0`. -/
def zeroRow : Row := fun s => if s = 0 then some 0 else none

/-- The table for the things of a list; the thing at the head is the last one. Its rows are for
`s ≤ S`. -/
def row : List ι → Row
  | [] => zeroRow
  | i :: L => fun s => if s < S + 1 then (entry (w i) (v i) (row L) s).result else none

/-- The procedure that fills all rows, one after the other. All rows are kept. -/
def rows : List ι → Count (Row × List Row)
  | [] => pure (zeroRow, [])
  | i :: L => do
    let T ← rows L
    let new ← fillRow (w i) (v i) T.1 (S + 1)
    pure (new, T.1 :: T.2)

/-- The rows for the shorter lists. -/
def older : List ι → List Row
  | [] => []
  | _ :: L => row w v S L :: older L

omit [DecidableEq ι] in
lemma rows_result (L : List ι) : (rows w v S L).result = (row w v S L, older w v S L) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [rows, ih, fillRow_result, row, older]

omit [DecidableEq ι] in
lemma rows_cost (L : List ι) : (rows w v S L).cost ≤ L.length * (6 * (S + 1)) := by
  induction L with
  | nil => simp [rows]
  | cons i L ih =>
    have := fillRow_cost (w i) (v i) (rows w v S L).result.1 (S + 1)
    simp [rows]
    simp only [mul_add, add_mul] at *; omega

variable {w v S}

/-- `T(j, s)` is the least weight of a set of the first `j` things with the rounded value `s`. -/
theorem row_least {L : List ι} (hL : L.Nodup) {s : ℕ} (hs : s ≤ S) :
    (∀ a, row w v S L s = some a → ∃ I ⊆ L.toFinset, ∑ i ∈ I, v i = s ∧ ∑ i ∈ I, w i = a) ∧
    ∀ I ⊆ L.toFinset, ∑ i ∈ I, v i = s → ∃ a, row w v S L s = some a ∧ a ≤ ∑ i ∈ I, w i := by
  induction L generalizing s with
  | nil =>
    constructor
    · intro a h
      by_cases h0 : s = 0
      · refine ⟨∅, by simp, by simp [h0], ?_⟩
        simpa [row, zeroRow, h0] using h
      · simp [row, zeroRow, h0] at h
    · intro I hI h
      obtain rfl : I = ∅ := by simpa using hI
      have : s = 0 := by simpa using h.symm
      exact ⟨0, by simp [row, zeroRow, this], by simp⟩
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp hL
    have hj' : j ∉ L.toFinset := by simpa using hj
    have e : row w v S (j :: L) s = (entry (w j) (v j) (row w v S L) s).result := by
      simp [row, Nat.lt_succ_of_le hs]
    rw [e]
    have old := ih hL hs
    rcases entry_result (w j) (v j) (row w v S L) s with ⟨r, le⟩ | ⟨hv, a, ha, r, lt⟩
    · rw [r]
      constructor
      · intro a h
        obtain ⟨I, hI, h⟩ := old.1 a h
        exact ⟨I, hI.trans (by simp), h⟩
      · intro I hI h
        by_cases hjI : j ∈ I
        · -- the set without `j`
          have s1 := add_sum_erase I v hjI
          have s2 := add_sum_erase I w hjI
          have sub : I.erase j ⊆ L.toFinset := by
            intro i hi
            have := hI (mem_of_mem_erase hi)
            simp only [List.toFinset_cons, mem_insert] at this
            exact this.resolve_left (ne_of_mem_erase hi)
          obtain ⟨a, ha, hle⟩ := (ih hL (s := s - v j) (by omega)).2 (I.erase j) sub (by omega)
          obtain ⟨c, hc, hc'⟩ := le (by omega) a ha
          exact ⟨c, hc, by omega⟩
        · refine old.2 I (fun i hi => ?_) h
          have := hI hi
          simp only [List.toFinset_cons, mem_insert] at this
          exact this.resolve_left fun e => hjI (e ▸ hi)
    · rw [r]
      constructor
      · rintro _ ⟨⟩
        obtain ⟨I, hI, h1, h2⟩ := (ih hL (s := s - v j) (by omega)).1 a ha
        have ne : j ∉ I := fun h => hj' (hI h)
        exact ⟨insert j I, by simpa using insert_subset_insert j hI,
          by rw [sum_insert ne]; omega, by rw [sum_insert ne]; omega⟩
      · intro I hI h
        refine ⟨_, rfl, ?_⟩
        by_cases hjI : j ∈ I
        · have s1 := add_sum_erase I v hjI
          have s2 := add_sum_erase I w hjI
          have sub : I.erase j ⊆ L.toFinset := by
            intro i hi
            have := hI (mem_of_mem_erase hi)
            simp only [List.toFinset_cons, mem_insert] at this
            exact this.resolve_left (ne_of_mem_erase hi)
          obtain ⟨b, hb, hle⟩ := (ih hL (s := s - v j) (by omega)).2 (I.erase j) sub (by omega)
          obtain rfl : a = b := by simpa [ha] using hb
          omega
        · obtain ⟨c, hc, hle⟩ := old.2 I (fun i hi => by
            have := hI hi
            simp only [List.toFinset_cons, mem_insert] at this
            exact this.resolve_left fun e => hjI (e ▸ hi)) h
          have := lt c hc
          omega

/-! ### The best value and the way back -/

/-- The largest `s < n` with an entry of at most `W`. -/
def search (W : ℕ) (T : Row) : ℕ → Count ℕ
  | 0 => pure 0
  | n + 1 => match T n with
    | none => search W T n
    | some a => do if ← le a W then pure n else search W T n

lemma search_result (W : ℕ) (T : Row) (n : ℕ) (h : ∃ s < n, ∃ a, T s = some a ∧ a ≤ W) :
    (∃ a, T (search W T n).result = some a ∧ a ≤ W) ∧ (search W T n).result < n ∧
      ∀ s < n, ∀ a, T s = some a → a ≤ W → s ≤ (search W T n).result := by
  induction n with
  | zero => obtain ⟨s, h, -⟩ := h; omega
  | succ n ih =>
    by_cases hn : ∃ a, T n = some a ∧ a ≤ W
    · obtain ⟨a, ha, hW⟩ := hn
      have e : (search W T (n + 1)).result = n := by simp [search, ha, hW]
      rw [e]
      exact ⟨⟨a, ha, hW⟩, by omega, fun s hs _ _ _ => by omega⟩
    · have e : (search W T (n + 1)).result = (search W T n).result := by
        cases ha : T n with
        | none => simp [search, ha]
        | some a =>
          have : ¬ a ≤ W := fun h => hn ⟨a, ha, h⟩
          simp [search, ha, this]
      have low : ∀ s < n + 1, ∀ a, T s = some a → a ≤ W → s < n := fun s hs a ha hW => by
        have : s ≠ n := by rintro rfl; exact hn ⟨a, ha, hW⟩
        omega
      obtain ⟨s, hs, a, ha, hW⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih ⟨s, low s hs a ha hW, a, ha, hW⟩
      rw [e]
      exact ⟨h1, by omega, fun s hs a ha hW => h3 s (low s hs a ha hW) a ha hW⟩

lemma search_cost (W : ℕ) (T : Row) (n : ℕ) : (search W T n).cost ≤ n := by
  induction n with
  | zero => simp [search]
  | succ n ih =>
    cases ha : T n with
    | none => simp [search, ha]; omega
    | some a => by_cases h : a ≤ W <;> simp [search, ha, h]; omega

/-- One comparison of two entries. -/
def same (a b : Option ℕ) : Count Bool := (decide (a = b), 1)

@[simp] lemma result_same (a b : Option ℕ) : (same a b).result = decide (a = b) := rfl
@[simp] lemma cost_same (a b : Option ℕ) : (same a b).cost = 1 := rfl

/-- Back through the table: if the entry is the one of the row before, the thing is left out,
otherwise it is taken. -/
def back (v : ι → ℕ) : List ι → Row → List Row → ℕ → Count (List ι)
  | i :: L, T, T' :: Ts, s => do
    if ← same (T s) (T' s) then back v L T' Ts s
    else
      let t ← minus s (v i)
      let J ← back v L T' Ts t
      pure (i :: J)
  | _, _, _, _ => pure []

omit [DecidableEq ι] in
lemma back_result (L : List ι) : ∀ {s a : ℕ}, s ≤ S → row w v S L s = some a →
    let J := (back v L (row w v S L) (older w v S L) s).result
    J.Sublist L ∧ (J.map v).sum = s ∧ (J.map w).sum = a := by
  induction L with
  | nil =>
    intro s a _ h
    by_cases h0 : s = 0
    · subst h0
      have : a = 0 := by simpa [row, zeroRow] using h.symm
      simp [back, this]
    · simp [row, zeroRow, h0] at h
  | cons i L ih =>
    intro s a hs h
    have e : row w v S (i :: L) s = (entry (w i) (v i) (row w v S L) s).result := by
      simp [row, Nat.lt_succ_of_le hs]
    by_cases q : row w v S (i :: L) s = row w v S L s
    · have r : (back v (i :: L) (row w v S (i :: L)) (older w v S (i :: L)) s).result =
          (back v L (row w v S L) (older w v S L) s).result := by simp [back, older, q]
      dsimp only
      rw [r]
      obtain ⟨h1, h2⟩ := ih hs (q ▸ h)
      exact ⟨h1.cons i, h2⟩
    · have r : (back v (i :: L) (row w v S (i :: L)) (older w v S (i :: L)) s).result =
          i :: (back v L (row w v S L) (older w v S L) (s - v i)).result := by
        simp [back, older, q]
      dsimp only
      rw [r]
      rcases entry_result (w i) (v i) (row w v S L) s with ⟨r, -⟩ | ⟨hv, b, hb, r, -⟩
      · exact absurd (e.trans r) q
      · obtain ⟨h1, h2, h3⟩ := ih (s := s - v i) (by omega) hb
        have : a = b + w i := by simpa [h] using e.trans r
        refine ⟨h1.cons_cons i, ?_, ?_⟩
        · rw [List.map_cons, List.sum_cons, h2]; omega
        · rw [List.map_cons, List.sum_cons, h3]; omega

omit [DecidableEq ι] in
lemma back_cost (v : ι → ℕ) (L : List ι) : ∀ (T : Row) (Ts : List Row) (s : ℕ),
    (back v L T Ts s).cost ≤ 2 * L.length := by
  induction L with
  | nil => intro T Ts s; simp [back]
  | cons i L ih =>
    intro T Ts s
    cases Ts with
    | nil => simp [back]
    | cons T' Ts =>
      by_cases h : T s = T' s
      · have := ih T' Ts s
        simp [back, h]; omega
      · have := ih T' Ts (s - v i)
        simp [back, h]; omega
end

/-! ### The method -/

variable {n : ℕ}

/-- The method: the largest value `V`, the rounded values for `K = εV/n`, the bound
`S = n⌊n/ε⌋`, the table, the best rounded value, and the way back. -/
def method (w v : Fin n → ℕ) (W : ℕ) (ε : ℚ) : Count (List (Fin n)) := do
  let V ← largest v (List.finRange n).reverse
  let v' ← roundAll v (ε * V / n) (List.finRange n).reverse
  let k ← quot n ε
  let S ← times k n
  let T ← rows w v' S (List.finRange n).reverse
  let s ← search W T.1 (S + 1)
  back v' (List.finRange n).reverse T.1 T.2 s

/-- comb.approx.knapsack, part (b). -/
theorem part_b (n : ℕ) (hn : 1 ≤ n) (w v : Fin n → ℕ) (W opt : ℕ) (hv : ∀ i, 0 < v i)
    (hW : ∀ i, w i ≤ W) (hopt : HalfBag.IsOpt w v W opt) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1) :
    let L := (method w v W ε).result
    L.Nodup ∧ ∑ i ∈ L.toFinset, w i ≤ W ∧ (1 - ε) * opt ≤ ∑ i ∈ L.toFinset, (v i : ℚ) ∧
      ((method w v W ε).cost : ℚ) ≤ 22 * (n ^ 3 / ε) := by
  set A := (List.finRange n).reverse with hA
  have Anodup : A.Nodup := List.nodup_reverse.mpr (List.nodup_finRange n)
  have Amem : ∀ i, i ∈ A := by simp [A]
  have Alen : A.length = n := by simp [A]
  have Aset : A.toFinset = univ := by ext i; simp [Amem]
  have n0 : (0 : ℚ) < n := by exact_mod_cast hn
  set V := (largest v A).result with hV
  set K : ℚ := ε * V / n with hK
  set v' := (roundAll v K A).result with hv'
  set S := n * ⌊(n : ℚ) / ε⌋₊ with hS
  obtain ⟨Vmax, Vmem⟩ := largest_result v A
  obtain ⟨m, -, hm⟩ := Vmem (List.ne_nil_of_mem (Amem ⟨0, hn⟩))
  have V0 : (0 : ℚ) < V := by rw [hV, hm]; exact_mod_cast hv m
  have K0 : 0 < K := by positivity
  -- Step 2
  have r (i : Fin n) : v' i = ⌊(v i : ℚ) / K⌋₊ := roundAll_result v K A i (Amem i)
  have low (i : Fin n) : K * v' i ≤ v i := by
    have := Nat.floor_le (a := (v i : ℚ) / K) (by positivity)
    rw [← r, le_div_iff₀ K0] at this; linarith
  have high (i : Fin n) : (v i : ℚ) < K * (v' i + 1) := by
    have := Nat.lt_floor_add_one ((v i : ℚ) / K)
    rw [← r, div_lt_iff₀ K0] at this; linarith
  have small (i : Fin n) : v' i ≤ ⌊(n : ℚ) / ε⌋₊ := by
    rw [r]
    refine Nat.floor_le_floor ?_
    have : (v i : ℚ) ≤ V := by exact_mod_cast Vmax i (Amem i)
    rw [hK, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) h0]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg n0.le h0.le)]
  -- Step 3
  have bound (I : Finset (Fin n)) : ∑ i ∈ I, v' i ≤ S := by
    calc ∑ i ∈ I, v' i ≤ ∑ i, v' i := sum_le_sum_of_subset (subset_univ I)
      _ ≤ ∑ _i : Fin n, ⌊(n : ℚ) / ε⌋₊ := sum_le_sum fun i _ => small i
      _ = S := by simp [hS]
  set T := row w v' S A with hT
  set s := (search W T (S + 1)).result with hs
  have eres : (method w v W ε).result = (back v' A T (older w v' S A) s).result := by
    simp only [method, result_bind, result_quot, (times_spec _ _).1, rows_result]
    rfl
  obtain ⟨⟨a, ha, haW⟩, sS, smax⟩ := search_result W T (S + 1) ⟨0, by omega, by
    obtain ⟨a, h, h'⟩ := (row_least (w := w) (v := v') (S := S) Anodup (Nat.zero_le S)).2 ∅
      (by simp) (by simp)
    exact ⟨a, h, h'.trans (by simp)⟩⟩
  obtain ⟨b1, b2, b3⟩ := back_result (w := w) (v := v') (S := S) A (by omega : s ≤ S) ha
  dsimp only
  rw [eres]
  set J := (back v' A T (older w v' S A) s).result with hJ
  have Jnodup : J.Nodup := Anodup.sublist b1
  have sumJ (f : Fin n → ℕ) : ∑ i ∈ J.toFinset, f i = (J.map f).sum := List.sum_toFinset f Jnodup
  -- `J` has the largest rounded value
  have best (O : Finset (Fin n)) (hO : ∑ i ∈ O, w i ≤ W) :
      ∑ i ∈ O, v' i ≤ ∑ i ∈ J.toFinset, v' i := by
    rw [sumJ, b2]
    obtain ⟨c, hc, hle⟩ := (row_least (w := w) (v := v') (S := S) Anodup (bound O)).2 O
      (by simp [Aset]) rfl
    exact smax _ (Nat.lt_succ_of_le (bound O)) c hc (hle.trans hO)
  refine ⟨Jnodup, by rw [sumJ, b3]; exact haW, ?_, ?_⟩
  · -- Step 4
    obtain ⟨O, hO, eO⟩ := hopt.1
    have c1 : K * ∑ i ∈ J.toFinset, (v' i : ℚ) ≤ ∑ i ∈ J.toFinset, (v i : ℚ) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => low i
    have c2 : K * ∑ i ∈ O, (v' i : ℚ) ≤ K * ∑ i ∈ J.toFinset, (v' i : ℚ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast best O hO) K0.le
    have c3 : (opt : ℚ) - n * K ≤ K * ∑ i ∈ O, (v' i : ℚ) := by
      have : ∑ i ∈ O, (v i : ℚ) ≤ ∑ i ∈ O, K * ((v' i : ℚ) + 1) :=
        sum_le_sum fun i _ => (high i).le
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_one, mul_add] at this
      have e : (opt : ℚ) = ∑ i ∈ O, (v i : ℚ) := by exact_mod_cast eO.symm
      have card : (#O : ℚ) ≤ n := by
        have := card_le_univ O
        rw [Fintype.card_fin] at this; exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_left card K0.le]
    have c4 : n * K = ε * V := by rw [hK]; field_simp
    -- the most valuable thing fits alone
    have c5 : (V : ℚ) ≤ opt := by
      have := hopt.2 ⟨{m}, by simpa using hW m, rfl⟩
      rw [sum_singleton, ← hm] at this
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left c5 h0.le]
  · -- the number of the operations
    have ecost : (method w v W ε).cost ≤
        n + (n + (1 + (n + (n * (6 * (S + 1)) + ((S + 1) + 2 * n))))) := by
      have r1 := rows_cost w v' S A
      have r2 := search_cost W T (S + 1)
      have r3 := back_cost v' A T (older w v' S A) s
      rw [Alen] at r1 r3
      have : (method w v W ε).cost = n + (n + (1 + (n + ((rows w v' S A).cost +
          ((search W T (S + 1)).cost + (back v' A T (older w v' S A) s).cost))))) := by
        simp only [method, cost_bind, result_quot, cost_quot, (times_spec _ _).1,
          (times_spec _ _).2, rows_result, largest_cost, roundAll_cost]
        rw [← hA, Alen]
      rw [this]; omega
    have S1 : (S : ℚ) ≤ n ^ 2 / ε := by
      have := Nat.floor_le (a := (n : ℚ) / ε) (by positivity)
      rw [hS]; push_cast
      calc (n : ℚ) * ⌊(n : ℚ) / ε⌋₊ ≤ n * (n / ε) := by gcongr
        _ = _ := by ring
    have n1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    set Q : ℚ := n ^ 3 / ε with hQ
    have q2 : (n : ℚ) * (n ^ 2 / ε) = Q := by rw [hQ]; ring
    have q3 : (n : ℚ) ≤ Q := by
      rw [hQ, le_div_iff₀ h0]
      nlinarith [mul_nonneg n0.le (sub_nonneg.mpr h1.le), mul_le_mul n1 n1 zero_le_one n0.le,
        pow_le_pow_left₀ zero_le_one n1 2]
    have q1 : (n : ℚ) ^ 2 / ε ≤ Q := by
      rw [← q2]; exact le_mul_of_one_le_left (by positivity) n1
    have q4 : (n : ℚ) * S ≤ Q := by rw [← q2]; gcongr
    have : ((method w v W ε).cost : ℚ) ≤
        n + (n + (1 + (n + (n * (6 * (S + 1)) + ((S + 1) + 2 * n))))) := by exact_mod_cast ecost
    refine this.trans ?_
    linarith

end Arche.Lessons.Next.N13NearlyBest.KnapsackTable
