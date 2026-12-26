import Arche.Lessons.Counting.Fibonacci
import Arche.Lessons.Counting.Zeckendorf

namespace Arche.Lessons.Next.N7Moves.Zeckendorf
open Finset Nat Arche.Lessons.Counting
open Arche.Lessons.Counting.Zeckendorf (valid value)

/-- The subsets of `{2, …, n + 1}` that do not contain two consecutive numbers. -/
def T (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 2 (n + 1)).powerset.filter fun K => ∀ i ∈ K, i + 1 ∉ K

/-- The sum of the `F_k` with `k ∈ K`. -/
def σ (K : Finset ℕ) : ℕ := ∑ k ∈ K, fib k

lemma mem_T {n : ℕ} {K : Finset ℕ} :
    K ∈ T n ↔ (∀ k ∈ K, 2 ≤ k ∧ k ≤ n + 1) ∧ ∀ i ∈ K, i + 1 ∉ K := by
  simp [T, subset_iff]

lemma T_succ {n : ℕ} {K : Finset ℕ} (h : K ∈ T (n + 1)) (hn : n + 2 ∉ K) : K ∈ T n := by
  rw [mem_T] at *
  refine ⟨fun k hk => ?_, h.2⟩
  have := h.1 k hk
  have : k ≠ n + 2 := fun e => hn (e ▸ hk)
  omega

lemma T_erase {n : ℕ} {K : Finset ℕ} (h : K ∈ T (n + 2)) (hn : n + 3 ∈ K) :
    K.erase (n + 3) ∈ T n := by
  rw [mem_T] at *
  refine ⟨fun k hk => ?_, fun i hi j => h.2 i (mem_of_mem_erase hi) (mem_of_mem_erase j)⟩
  obtain ⟨ne, hk⟩ := mem_erase.mp hk
  have := h.1 k hk
  have : k ≠ n + 2 := fun e => h.2 k hk (by rw [e]; exact hn)
  omega

lemma T_zero {K : Finset ℕ} : K ∈ T 0 ↔ K = ∅ := by
  rw [mem_T]
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun k hk => ?_
    have := h.1 k hk
    omega
  · rintro rfl; simp

/-- Step 1. The sums are less than `F_{n+2}`. -/
lemma step1 (n : ℕ) : ∀ K ∈ T n, σ K < fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => intro K hK; rw [T_zero.mp hK]; decide
  | one =>
    intro K hK
    have : K ⊆ {2} := fun k hk => by
      have := (mem_T.mp hK).1 k hk
      exact mem_singleton.mpr (by omega)
    exact (sum_le_sum_of_subset this).trans_lt (by decide)
  | more n a b =>
    intro K hK
    by_cases h : n + 3 ∈ K
    · have e := a _ (T_erase hK h)
      have s : σ K = fib (n + 3) + σ (K.erase (n + 3)) := (add_sum_erase _ _ h).symm
      have f := fib_add_two (n := n + 2)
      rw [show n + 2 + 1 = n + 3 from rfl] at f
      omega
    · exact (b K (T_succ hK h)).trans_le (fib_mono (by omega))

/-- Step 2. Every number below `F_{n+2}` is a sum. -/
lemma step2 (n : ℕ) : ∀ N < fib (n + 2), ∃ K ∈ T n, σ K = N := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro N hN
    have : N < 1 := hN
    exact ⟨∅, T_zero.mpr rfl, by rw [Nat.lt_one_iff.mp this]; rfl⟩
  | one =>
    intro N hN
    have : N < 2 := hN
    interval_cases N
    · exact ⟨∅, by decide, rfl⟩
    · exact ⟨{2}, by decide, rfl⟩
  | more n a b =>
    intro N hN
    by_cases h : N < fib (n + 3)
    · obtain ⟨K, hK, e⟩ := b N h
      refine ⟨K, ?_, e⟩
      rw [mem_T] at *
      exact ⟨fun k hk => by have := hK.1 k hk; omega, hK.2⟩
    · have f := fib_add_two (n := n + 2)
      rw [show n + 2 + 2 = n + 4 from rfl] at f hN
      rw [show n + 2 + 1 = n + 3 from rfl] at f
      obtain ⟨K, hK, e⟩ := a (N - fib (n + 3)) (by omega)
      rw [mem_T] at hK
      have hn : n + 3 ∉ K := fun k => by have := hK.1 _ k; omega
      refine ⟨insert (n + 3) K, mem_T.mpr ⟨fun k hk => ?_, fun i hi j => ?_⟩, ?_⟩
      · rcases mem_insert.mp hk with rfl | hk
        · omega
        · have := hK.1 k hk; omega
      · rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp j with j | j
        · omega
        · have := hK.1 _ j; omega
        · have := hK.1 i hi; omega
        · exact hK.2 i hi j
      · rw [σ, sum_insert hn]
        change fib (n + 3) + σ K = N
        omega

/-- The cited count of the subsets without neighbours, moved up by two places. -/
lemma card_T (n : ℕ) : #(T n) = fib (n + 2) := by
  rw [← (Fibonacci.subsets n).1]
  symm
  let up : ℕ ↪ ℕ := addRightEmbedding 2
  refine card_bij (fun s _ => s.map up) ?_ (fun _ _ _ _ e => map_injective up e) ?_
  · intro s hs
    rw [mem_filter, mem_powerset] at hs
    rw [mem_T]
    constructor
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hk
      have := mem_range.mp (hs.1 hi)
      simp only [up, addRightEmbedding_apply]; omega
    · intro k hk hk'
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hk
      obtain ⟨j, hj, e⟩ := mem_map.mp hk'
      simp only [up, addRightEmbedding_apply] at e
      exact hs.2 i hi ((show j = i + 1 by omega) ▸ hj)
  · intro K hK
    rw [mem_T] at hK
    refine ⟨K.image (· - 2), ?_, ?_⟩
    · rw [mem_filter, mem_powerset]
      constructor
      · intro i hi
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        have := hK.1 k hk
        exact mem_range.mpr (by omega)
      · intro i hi hj
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        obtain ⟨l, hl, e⟩ := mem_image.mp hj
        have := hK.1 k hk
        have := hK.1 l hl
        exact hK.2 k hk ((show l = k + 1 by omega) ▸ hl)
    · ext k
      simp only [mem_map, mem_image, up, addRightEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        rwa [Nat.sub_add_cancel (hK.1 l hl).1]
      · exact fun hk => ⟨_, ⟨k, hk, rfl⟩, Nat.sub_add_cancel (hK.1 k hk).1⟩

/-- Step 3, for sets of indices. `σ` maps `T n` onto a set with as many elements, so it is
injective. -/
lemma injective (n : ℕ) : Set.InjOn σ (T n : Set (Finset ℕ)) := by
  have im : (T n).image σ = range (fib (n + 2)) := by
    ext N
    rw [mem_image, mem_range]
    exact ⟨fun ⟨K, hK, e⟩ => e ▸ step1 n K hK, step2 n N⟩
  exact card_image_iff.mp (by rw [im, card_range, card_T])

/-- The representations in the claim, as descending lists, are the elements of the sets `T n`. -/
lemma lists (l : List ℕ) : valid l → ∃ n, ∀ m, n ≤ m → l.toFinset ∈ T m := by
  intro h
  have two : ∀ l : List ℕ, valid l → ∀ k ∈ l, 2 ≤ k := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro h j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · exact ih h.2.2 j hj
  have apart : ∀ l : List ℕ, valid l → ∀ i ∈ l, i + 1 ∉ l := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro h i hi hj
      rcases List.mem_cons.mp hi with rfl | hi <;> rcases List.mem_cons.mp hj with hj | hj
      · omega
      · have := h.2.1 _ hj; omega
      · have := h.2.1 _ hi; omega
      · exact ih h.2.2 i hi hj
  refine ⟨l.sum, fun m hm => mem_T.mpr ⟨fun k hk => ?_, fun i hi hj => ?_⟩⟩
  · rw [List.mem_toFinset] at hk
    have := List.single_le_sum (by intros; omega) _ hk
    exact ⟨two l h k hk, by omega⟩
  · rw [List.mem_toFinset] at hi hj
    exact apart l h i hi hj

lemma descending (l : List ℕ) (h : valid l) : l.Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons k l ih => exact List.pairwise_cons.mpr ⟨fun j hj => by have := h.2.1 j hj; omega, ih h.2.2⟩

lemma value_eq (l : List ℕ) (h : valid l) : σ l.toFinset = value l :=
  List.sum_toFinset _ ((descending l h).imp fun h => (ne_of_gt h))

lemma valid_of {n : ℕ} (K : Finset ℕ) (hK : K ∈ T n) :
    ∃ l, valid l ∧ l.toFinset = K := by
  have s : ∀ l : List ℕ, l.Pairwise (· > ·) → (∀ k ∈ l, 2 ≤ k) → (∀ i ∈ l, i + 1 ∉ l) →
      valid l := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons k l ih =>
      intro p t a
      obtain ⟨p, q⟩ := List.pairwise_cons.mp p
      refine ⟨t k (by simp), fun j hj => ?_, ih q (fun j hj => t j (by simp [hj]))
        fun i hi hj => a i (by simp [hi]) (by simp [hj])⟩
      have := p j hj
      have : k ≠ j + 1 := fun e => a j (by simp [hj]) (by simp [e])
      omega
  rw [mem_T] at hK
  have m : ∀ k, k ∈ K.sort (· ≥ ·) ↔ k ∈ K := fun k => mem_sort _
  refine ⟨K.sort (· ≥ ·), s _ ?_ (fun k hk => (hK.1 k ((m k).mp hk)).1)
    (fun i hi hj => hK.2 i ((m _).mp hi) ((m _).mp hj)), sort_toFinset _ _⟩
  exact ((K.pairwise_sort (· ≥ ·)).and (K.sort_nodup (· ≥ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2.symm

/-- comb.count.zeckendorf.proof-by-counting. A representation is a descending list of indices
`k₁, …, k_r` with `k_i ≥ k_{i+1} + 2` and `k_r ≥ 2`; its value is `F_{k₁} + ⋯ + F_{k_r}`. -/
theorem byCounting (N : ℕ) : ∃! l, valid l ∧ value l = N := by
  -- one exists, since `N < F_{n+2}` for `n = N`
  obtain ⟨K, hK, e⟩ := step2 N N (by have := le_fib_add_one (N + 2); omega)
  obtain ⟨l, hl, rfl⟩ := valid_of K hK
  refine ⟨l, ⟨hl, (value_eq l hl).symm.trans e⟩, ?_⟩
  -- two representations lie in one `T n`
  rintro r ⟨hr, er⟩
  obtain ⟨a, ha⟩ := lists l hl
  obtain ⟨b, hb⟩ := lists r hr
  have same : r.toFinset = l.toFinset :=
    injective (max a b) (hb _ (le_max_right _ _)) (ha _ (le_max_left _ _))
      (by rw [value_eq r hr, er, e])
  have p : r.Perm l := List.perm_of_nodup_nodup_toFinset_eq
    ((descending r hr).imp ne_of_gt) ((descending l hl).imp ne_of_gt) same
  exact p.eq_of_pairwise' (descending r hr) (descending l hl)

end Arche.Lessons.Next.N7Moves.Zeckendorf
