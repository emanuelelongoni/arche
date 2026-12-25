import Arche.Lessons.Counting.Fibonacci
import Arche.Lessons.First.W9Series.Operations

/-! Coins of 1 and 2 cents, in a heap and in a row. -/

namespace Arche.Lessons.First.W9Series.Change

open Finset PowerSeries
open Arche.Lessons.First.W9Series.Operations
open Arche.Lessons.Counting.Fibonacci (tilings belongs count)

/-- A heap: the number of coins of 1 cent and the number of coins of 2 cents. -/
def heapSize (p : ℕ × ℕ) : ℕ := p.1 + 2 * p.2

/-- The coins: the numbers 1 and 2. -/
abbrev Coin := {x : ℕ // x = 1 ∨ x = 2}

/-- A row of coins is a list; its size is the sum. -/
def rowSize (l : List Coin) : ℕ := seqSize Subtype.val l

/-- Step 1. The number `j` of coins of 2 cents is one of `0, …, ⌊n/2⌋` and determines the rest. -/
def heaps (n : ℕ) : {p // heapSize p = n} ≃ Fin (n / 2 + 1) where
  toFun p := ⟨p.1.2, by have := p.2; simp only [heapSize] at this; omega⟩
  invFun j := ⟨(n - 2 * j, j), by have := j.2; simp only [heapSize]; omega⟩
  left_inv p := by
    obtain ⟨⟨x, y⟩, h⟩ := p
    simp only [heapSize] at h
    apply Subtype.ext
    apply Prod.ext
    · change n - 2 * y = x
      omega
    · rfl
  right_inv _ := rfl

/-- The class of a single object of size `k` has the series `X^k`. -/
lemma single (k : ℕ) : IsClass (fun _ : Unit => k) ∧ gf (fun _ : Unit => k) = X ^ k := by
  refine ⟨fun n => inferInstance, ?_⟩
  ext n
  simp only [gf, coeff_mk, number, coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · have : IsEmpty {a : Unit // k = n} := ⟨fun l => h l.2.symm⟩
    simp

/-- A number of equal coins is a sequence of one object. -/
def unary : ℕ ≃ List Unit where
  toFun j := List.replicate j ()
  invFun l := l.length
  left_inv j := by simp
  right_inv l := (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm

/-- Step 1. Payments with coins of `k` cents alone are the sequences of one object of size `k`;
they have the series `1/(1 - X^k)`. -/
lemma alone (k : ℕ) (hk : k ≠ 0) :
    IsClass (fun j : ℕ => k * j) ∧ (1 - X ^ k) * gf (fun j : ℕ => k * j) = 1 := by
  obtain ⟨c, g⟩ := single k
  obtain ⟨c', -, g'⟩ := sequences c (fun _ => hk)
  obtain ⟨c'', e⟩ := transport (s := fun j : ℕ => k * j) unary
    (fun j => by simp [unary, seqSize, mul_comm]) c'
  exact ⟨c'', by rw [e, ← g, g']⟩

/-- Step 1. A heap is a pair of both. -/
lemma heap_series : IsClass heapSize ∧ ((1 - X) * (1 - X ^ 2)) * gf heapSize = 1 := by
  obtain ⟨c1, g1⟩ := alone 1 one_ne_zero
  obtain ⟨c2, g2⟩ := alone 2 two_ne_zero
  obtain ⟨c, g⟩ := pairs c1 c2
  have e : heapSize = fun p : ℕ × ℕ => 1 * p.1 + 2 * p.2 := by
    funext p; simp [heapSize]
  rw [e]
  refine ⟨c, ?_⟩
  rw [g]
  rw [pow_one] at g1
  linear_combination ((1 - X ^ 2) * gf fun j : ℕ => 2 * j) * g1 + g2

/-- Step 2. The class of the two coins has the series `X + X²`. -/
lemma coin_series : IsClass (Subtype.val : Coin → ℕ) ∧
    gf (Subtype.val : Coin → ℕ) = X + X ^ 2 := by
  have one (n : ℕ) (h : n = 1 ∨ n = 2) : Nat.card {c : Coin // c.1 = n} = 1 := by
    have : Unique {c : Coin // c.1 = n} :=
      ⟨⟨⟨⟨n, h⟩, rfl⟩⟩, fun c => Subtype.ext (Subtype.ext c.2)⟩
    exact Nat.card_unique
  have none (n : ℕ) (h : ¬(n = 1 ∨ n = 2)) : IsEmpty {c : Coin // c.1 = n} :=
    ⟨fun c => h (c.2 ▸ c.1.2)⟩
  refine ⟨fun n => ?_, ?_⟩
  · have : Subsingleton {c : Coin // c.1 = n} :=
      ⟨fun a b => Subtype.ext (Subtype.ext (a.2.trans b.2.symm))⟩
    infer_instance
  · ext n
    rw [gf, coeff_mk, number, map_add, coeff_X, coeff_X_pow]
    by_cases h : n = 1 ∨ n = 2
    · rw [one n h]
      rcases h with rfl | rfl <;> simp
    · have := none n h
      rw [not_or] at h
      simp [h.1, h.2]

/-- Step 2. The operation on sequences gives `1/(1 - X - X²)`. -/
lemma row_series : IsClass rowSize ∧ (1 - X - X ^ 2) * gf rowSize = 1 := by
  obtain ⟨c, g⟩ := coin_series
  obtain ⟨c', -, g'⟩ := sequences c (fun x => by have := x.2; omega)
  refine ⟨c', ?_⟩
  rw [g] at g'
  rw [sub_sub]
  exact g'

/-- Step 2. The row as a tiling of a strip, laid from the right end: the first coin covers the last
cells. A tiling is recorded by the first cells of its tiles of length 2. -/
def strip : List Coin → Finset ℕ
  | [] => ∅
  | c :: l => if c.1 = 2 then insert (rowSize l) (strip l) else strip l

lemma size_cons (c : Coin) (l : List Coin) : rowSize (c :: l) = c.1 + rowSize l := by
  simp [rowSize, seqSize]

lemma strip_mem (l : List Coin) : strip l ∈ tilings (rowSize l) := by
  induction l with
  | nil => simp [strip, belongs]
  | cons c l ih =>
    obtain ⟨b, h⟩ := (belongs _ _).mp ih
    rw [belongs, size_cons]
    obtain ⟨c, rfl | rfl⟩ := c
    · simp only [strip, OfNat.one_ne_ofNat, ite_false]
      exact ⟨fun i hi => by have := b i hi; omega, h⟩
    · simp only [strip, ite_true, mem_insert]
      constructor
      · rintro i (rfl | hi)
        · omega
        · have := b i hi; omega
      · rintro i (rfl | hi) (e | he)
        · omega
        · have := b _ he; omega
        · have := b _ hi; omega
        · exact h i hi he

/-- Step 2. Different rows of the same total give different tilings. -/
lemma strip_injective (l m : List Coin) (hs : rowSize l = rowSize m) (h : strip l = strip m) :
    l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons c m =>
      have := c.2
      rw [size_cons] at hs
      simp [rowSize, seqSize] at hs
      omega
  | cons c l ih =>
    cases m with
    | nil =>
      have := c.2
      rw [size_cons] at hs
      simp [rowSize, seqSize] at hs
      omega
    | cons d m =>
      rw [size_cons, size_cons] at hs
      have bl := ((belongs _ _).mp (strip_mem l)).1
      have bm := ((belongs _ _).mp (strip_mem m)).1
      obtain ⟨c, rfl | rfl⟩ := c <;> obtain ⟨d, rfl | rfl⟩ := d
      · rw [ih m (by simpa using hs) (by simpa [strip] using h)]
      · simp only at hs
        have : rowSize m ∈ strip l := by
          have e : strip l = insert (rowSize m) (strip m) := by simpa [strip] using h
          rw [e]; exact mem_insert_self _ _
        have := bl _ this
        omega
      · simp only at hs
        have : rowSize l ∈ strip m := by
          have e : insert (rowSize l) (strip l) = strip m := by simpa [strip] using h
          rw [← e]; exact mem_insert_self _ _
        have := bm _ this
        omega
      · have e : rowSize l = rowSize m := by simpa using hs
        have nl : rowSize m ∉ strip l := fun hh => by have := bl _ hh; omega
        have nm : rowSize m ∉ strip m := fun hh => by have := bm _ hh; omega
        have h' : insert (rowSize m) (strip l) = insert (rowSize m) (strip m) := by
          simpa [strip, e] using h
        have h'' := congrArg (fun s => s.erase (rowSize m)) h'
        simp only [erase_insert nl, erase_insert nm] at h''
        rw [ih m e h'']

/-- Step 2. Every tiling comes from a row. -/
lemma strip_surjective (n : ℕ) (s : Finset ℕ) (hs : s ∈ tilings n) :
    ∃ l, rowSize l = n ∧ strip l = s := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨b, h⟩ := (belongs _ _).mp hs
    match n with
    | 0 =>
      refine ⟨[], rfl, ?_⟩
      symm
      exact eq_empty_of_forall_notMem fun i hi => by have := b i hi; omega
    | n + 1 =>
      by_cases hn : ∃ i ∈ s, i + 1 = n
      · obtain ⟨m, hm, rfl⟩ := hn
        obtain ⟨l, e, t⟩ := ih m (by omega) (s.erase m) ((belongs _ _).mpr ⟨fun i hi => by
            obtain ⟨ne, hi⟩ := mem_erase.mp hi
            have := b i hi
            have : i + 1 ≠ m := fun e => h i hi (e ▸ hm)
            omega,
          fun i hi he => h i (mem_of_mem_erase hi) (mem_of_mem_erase he)⟩)
        refine ⟨⟨2, Or.inr rfl⟩ :: l, by simp only [size_cons, e]; omega, ?_⟩
        simp only [strip, ite_true, e, t, insert_erase hm]
      · obtain ⟨l, e, t⟩ := ih n (by omega) s ((belongs _ _).mpr ⟨fun i hi => by
            have := b i hi
            have : i + 1 ≠ n := fun e => hn ⟨i, hi, e⟩
            omega, h⟩)
        exact ⟨⟨1, Or.inl rfl⟩ :: l, by simp only [size_cons, e]; omega, by simp [strip, t]⟩

/-- Step 2. There are as many rows as tilings, that is `F_{n+1}`. -/
lemma row_count (n : ℕ) : number rowSize n = Nat.fib (n + 1) := by
  let f : {l // rowSize l = n} → tilings n := fun l => ⟨strip l.1, by
    have := strip_mem l.1
    rwa [l.2] at this⟩
  have bij : Function.Bijective f := by
    refine ⟨fun l m h => Subtype.ext ?_, fun s => ?_⟩
    · exact strip_injective l.1 m.1 (l.2.trans m.2.symm) (congrArg Subtype.val h)
    · obtain ⟨l, e, t⟩ := strip_surjective n s.1 s.2
      exact ⟨⟨l, e⟩, Subtype.ext t⟩
  rw [← count n, number, Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- x.comb.genfun.change.solution. For every `n` the heaps and the rows of coins with the total
`n`, their numbers, and their series; for `n = 4` the numbers are 3 and 5. -/
theorem change :
    (∀ n, Finite {p : ℕ × ℕ // p.1 + 2 * p.2 = n} ∧
      Nat.card {p : ℕ × ℕ // p.1 + 2 * p.2 = n} = n / 2 + 1) ∧
    ((1 - X) * (1 - X ^ 2) : ℤ⟦X⟧) * mk (fun n => ((n / 2 + 1 : ℕ) : ℤ)) = 1 ∧
    (∀ n, Finite {l : List Coin // (l.map Subtype.val).sum = n} ∧
      Nat.card {l : List Coin // (l.map Subtype.val).sum = n} = Nat.fib (n + 1)) ∧
    (1 - X - X ^ 2 : ℤ⟦X⟧) * mk (fun n => (Nat.fib (n + 1) : ℤ)) = 1 ∧
    (4 / 2 + 1 = 3 ∧ Nat.fib (4 + 1) = 5) := by
  have h (n : ℕ) : number heapSize n = n / 2 + 1 := by
    rw [number, Nat.card_congr (heaps n), Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨fun n => ⟨heap_series.1 n, h n⟩, ?_, fun n => ⟨row_series.1 n, row_count n⟩, ?_, by decide⟩
  · have := heap_series.2
    simpa only [gf, h] using this
  · have := row_series.2
    simpa only [gf, row_count] using this

end Arche.Lessons.First.W9Series.Change
