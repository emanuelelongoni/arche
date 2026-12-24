import Arche.Lessons.GraphMinors.Brambles
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! The tree-width of the square grid. -/

namespace Arche.Lessons.GraphMinors.Grid
open SimpleGraph SharedB Brambles

/-- The `k × k` grid; the rows and columns are numbered from `0` to `k - 1`. -/
def grid (k : ℕ) : SimpleGraph (Fin k × Fin k) where
  Adj a b := ((a.1 : ℕ) - (b.1 : ℕ) : ℤ).natAbs + ((a.2 : ℕ) - (b.2 : ℕ) : ℤ).natAbs = 1
  symm := ⟨fun a b h => by omega⟩
  loopless := ⟨fun a h => by omega⟩

variable {k : ℕ}

lemma grid_adj {a b : Fin k × Fin k} : (grid k).Adj a b ↔
    ((a.1 : ℕ) - (b.1 : ℕ) : ℤ).natAbs + ((a.2 : ℕ) - (b.2 : ℕ) : ℤ).natAbs = 1 := Iff.rfl

/-- The number of a vertex if one reads line by line. -/
def num (v : Fin k × Fin k) : ℕ := v.1 * k + v.2

lemma num_inj : Function.Injective (num (k := k)) := by
  intro a b h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  unfold num at h
  linarith [mul_comm k a.1, mul_comm k b.1]

lemma num_lt (v : Fin k × Fin k) : num v < k * k := by
  have h1 : (v.1 : ℕ) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
  have h2 : (k - 1) * k + k = k * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := v.1.2; omega)]
  have := v.2.2
  unfold num; omega

/-- The numbers of neighbours differ by `1` or by `k`. -/
lemma num_adj {a b : Fin k × Fin k} (h : (grid k).Adj a b) :
    num b = num a + 1 ∨ num a = num b + 1 ∨ num b = num a + k ∨ num a = num b + k := by
  rw [grid_adj] at h
  unfold num
  have : ((a.1 : ℕ) = b.1 ∧ ((b.2 : ℕ) = a.2 + 1 ∨ (a.2 : ℕ) = b.2 + 1)) ∨
      ((a.2 : ℕ) = b.2 ∧ ((b.1 : ℕ) = a.1 + 1 ∨ (a.1 : ℕ) = b.1 + 1)) := by omega
  rcases this with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]; omega
  · rw [h1, h2]; omega
  · rw [h1, h2, Nat.succ_mul]; omega
  · rw [h1, h2, Nat.succ_mul]; omega

/-- Consecutive nodes of a path form a connected set. -/
lemma interval {n : ℕ} {S : Set (Fin n)} (hne : S.Nonempty)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S) : ((pathGraph n).induce S).Connected := by
  have h : ∀ (d : ℕ) (a b : Fin n), a ∈ S → b ∈ S → (b : ℕ) = a + d →
      Joined (pathGraph n).Adj S a b := by
    intro d
    induction d with
    | zero => intro a b ha _ h; obtain rfl : b = a := Fin.ext h
              exact .refl ha
    | succ d ih =>
      intro a b ha hb h
      have hc : (⟨a + d, by omega⟩ : Fin n) ∈ S :=
        hS a ha b hb _ (Fin.le_def.mpr (by simp)) (Fin.le_def.mpr (by simp; omega))
      refine (ih a _ ha hc rfl).step ?_ hb
      rw [pathGraph_adj]; left; simp; omega
  refine connected_iff.mpr ⟨hne, fun a ha b hb => ?_⟩
  rcases le_total a b with hab | hab
  · exact h (b - a) a b ha hb (by have := Fin.le_def.mp hab; omega)
  · exact (h (a - b) b a hb ha (by have := Fin.le_def.mp hab; omega)).symm fun _ _ e => e.symm

/-- Step 1. The tree-width is at most `k`. -/
lemma step1 (hk : 2 ≤ k) : treeWidth (grid k) ≤ k := by
  have hkk : k + k ≤ k * k := by nlinarith
  let bag : Fin (k * k - k) → Finset (Fin k × Fin k) := fun t =>
    Finset.univ.filter fun v => (t : ℕ) ≤ num v ∧ num v ≤ t + k
  have hmem : ∀ v t, v ∈ bag t ↔ (t : ℕ) ≤ num v ∧ num v ≤ t + k := by simp [bag]
  -- a node for two vertices with numbers that differ by at most `k`
  have hnode : ∀ u v, num u ≤ num v → num v ≤ num u + k → ∃ t, u ∈ bag t ∧ v ∈ bag t := by
    intro u v h1 h2
    have := num_lt v
    refine ⟨⟨min (num u) (k * k - k - 1), by omega⟩, ?_⟩
    rw [hmem, hmem]
    simp only
    omega
  have hT : TreeDecomposition (grid k) (pathGraph (k * k - k)) bag := by
    refine ⟨isTree_pathGraph.mpr (by omega), fun v => ?_, fun u v h => ?_, fun v => ?_⟩
    · exact (hnode v v le_rfl (by omega)).imp fun _ h => h.1
    · rcases num_adj h with h | h | h | h
      · exact hnode u v (by omega) (by omega)
      · exact (hnode v u (by omega) (by omega)).imp fun _ h => h.symm
      · exact hnode u v (by omega) (by omega)
      · exact (hnode v u (by omega) (by omega)).imp fun _ h => h.symm
    · refine interval ((hnode v v le_rfl (by omega)).imp fun _ h => h.1) ?_
      intro a ha b hb c hac hcb
      rw [Set.mem_ofPred_eq, hmem] at *
      rw [Fin.le_def] at hac hcb
      omega
  refine (Nat.sInf_le (show IsWidth (grid k) (width bag) from ⟨_, _, bag, hT, rfl⟩)).trans ?_
  have : (Finset.univ.sup fun t => (bag t).card) ≤ k + 1 := by
    refine Finset.sup_le fun t _ => ?_
    calc (bag t).card = ((bag t).image num).card := (Finset.card_image_of_injective _ num_inj).symm
      _ ≤ (Finset.Icc (t : ℕ) (t + k)).card := by
        refine Finset.card_le_card fun n hn => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_Icc.mpr ((hmem v t).mp hv)
      _ = k + 1 := by rw [Nat.card_Icc]; omega
  unfold width; omega

/-- The cross with the centre `(i, j)` in the smaller grid with `k - 1` lines. -/
def crossSet (k i j : ℕ) : Set (Fin k × Fin k) :=
  {v | ((v.1 : ℕ) = i ∧ (v.2 : ℕ) < k - 1) ∨ ((v.2 : ℕ) = j ∧ (v.1 : ℕ) < k - 1)}
/-- The last row. -/
def lastRow (k : ℕ) : Set (Fin k × Fin k) := {v | (v.1 : ℕ) = k - 1}
/-- The rest of the last column. -/
def lastCol (k : ℕ) : Set (Fin k × Fin k) := {v | (v.2 : ℕ) = k - 1 ∧ (v.1 : ℕ) < k - 1}

lemma row {S : Set (Fin k × Fin k)} {i : Fin k} {m : ℕ} (h : ∀ l : Fin k, (l : ℕ) < m → (i, l) ∈ S)
    {a b : Fin k} (ha : (a : ℕ) < m) (hb : (b : ℕ) < m) : Joined (grid k).Adj S (i, a) (i, b) := by
  have h0 : ∀ (n : ℕ) (hn : n < k), n < m →
      Joined (grid k).Adj S (i, ⟨0, by omega⟩) (i, ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => exact fun _ hm => .refl (h _ hm)
    | succ n ih =>
      exact fun hn hm => (ih (by omega) (by omega)).step
        (by rw [grid_adj]; simp) (h _ hm)
  exact ((h0 a a.2 ha).symm fun _ _ e => e.symm).trans (h0 b b.2 hb)

lemma col {S : Set (Fin k × Fin k)} {j : Fin k} {m : ℕ} (h : ∀ l : Fin k, (l : ℕ) < m → (l, j) ∈ S)
    {a b : Fin k} (ha : (a : ℕ) < m) (hb : (b : ℕ) < m) : Joined (grid k).Adj S (a, j) (b, j) := by
  have h0 : ∀ (n : ℕ) (hn : n < k), n < m →
      Joined (grid k).Adj S (⟨0, by omega⟩, j) (⟨n, hn⟩, j) := by
    intro n
    induction n with
    | zero => exact fun _ hm => .refl (h _ hm)
    | succ n ih =>
      exact fun hn hm => (ih (by omega) (by omega)).step
        (by rw [grid_adj]; simp) (h _ hm)
  exact ((h0 a a.2 ha).symm fun _ _ e => e.symm).trans (h0 b b.2 hb)

/-- The family of all crosses, the last row and the rest of the last column. -/
def family (k : ℕ) : Set (Set (Fin k × Fin k)) :=
  {B | (∃ i j, i < k - 1 ∧ j < k - 1 ∧ B = crossSet k i j) ∨ B = lastRow k ∨ B = lastCol k}

/-- Step 2, the sets are connected. -/
lemma step2_connected (hk : 2 ≤ k) : ∀ B ∈ family k, ((grid k).induce B).Connected := by
  rintro B (⟨i, j, hi, hj, rfl⟩ | rfl | rfl)
  · -- each vertex of the cross is joined to the centre
    have hc : ∀ v ∈ crossSet k i j, Joined (grid k).Adj (crossSet k i j)
        (⟨i, by omega⟩, ⟨j, by omega⟩) v := by
      rintro ⟨a, b⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [show a = ⟨i, by omega⟩ from Fin.ext h1]
        exact row (m := k - 1) (fun l hl => Or.inl ⟨rfl, hl⟩) hj h2
      · rw [show b = ⟨j, by omega⟩ from Fin.ext h1]
        exact col (m := k - 1) (fun l hl => Or.inr ⟨rfl, hl⟩) hi h2
    exact connected_iff.mpr ⟨⟨(⟨i, by omega⟩, ⟨j, by omega⟩), Or.inl ⟨rfl, hj⟩⟩, fun a ha b hb =>
      ((hc a ha).symm fun _ _ e => e.symm).trans (hc b hb)⟩
  · refine connected_iff.mpr ⟨⟨(⟨k - 1, by omega⟩, ⟨0, by omega⟩), rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha'
    obtain rfl : a = a' := Fin.ext (Eq.trans ha (Eq.symm ha'))
    exact row (m := k) (fun _ _ => ha) b.2 b'.2
  · refine connected_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨k - 1, by omega⟩), rfl, by simp; omega⟩, ?_⟩
    rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha'
    obtain rfl : b = b' := Fin.ext (ha.1.trans ha'.1.symm)
    exact col (m := k - 1) (S := lastCol k) (fun _ hl => ⟨ha.1, hl⟩) ha.2 ha'.2

lemma touch_symm {V : Type*} {G : SimpleGraph V} {A B : Set V} (h : Touch G A B) :
    Touch G B A := by
  rcases h with h | ⟨a, ha, b, hb, h⟩
  · exact Or.inl (by rwa [Set.inter_comm])
  · exact Or.inr ⟨b, hb, a, ha, h.symm⟩

/-- Step 2, any two of the sets touch. -/
lemma step2_touch (hk : 2 ≤ k) : ∀ A ∈ family k, ∀ B ∈ family k, Touch (grid k) A B := by
  have h1 : ∀ i j, i < k - 1 → j < k - 1 → Touch (grid k) (crossSet k i j) (lastRow k) :=
    fun i j hi hj => Or.inr ⟨(⟨k - 2, by omega⟩, ⟨j, by omega⟩), Or.inr ⟨rfl, by simp; omega⟩,
      (⟨k - 1, by omega⟩, ⟨j, by omega⟩), rfl, by rw [grid_adj]; simp; omega⟩
  have h2 : ∀ i j, i < k - 1 → j < k - 1 → Touch (grid k) (crossSet k i j) (lastCol k) :=
    fun i j hi hj => Or.inr ⟨(⟨i, by omega⟩, ⟨k - 2, by omega⟩), Or.inl ⟨rfl, by simp; omega⟩,
      (⟨i, by omega⟩, ⟨k - 1, by omega⟩), ⟨rfl, hi⟩, by rw [grid_adj]; simp; omega⟩
  have h3 : Touch (grid k) (lastRow k) (lastCol k) :=
    Or.inr ⟨(⟨k - 1, by omega⟩, ⟨k - 1, by omega⟩), rfl,
      (⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩), ⟨rfl, by simp; omega⟩, by rw [grid_adj]; simp; omega⟩
  have h4 : ∀ A ∈ family k, Touch (grid k) A A := fun A hA => by
    obtain ⟨⟨v, hv⟩, -⟩ := connected_iff.mp (step2_connected hk A hA)
    exact Or.inl ⟨v, hv, hv⟩
  rintro A hA B hB
  rcases hA with ⟨i, j, hi, hj, rfl⟩ | rfl | rfl <;>
    rcases hB with ⟨i', j', hi', hj', rfl⟩ | rfl | rfl
  · exact Or.inl ⟨(⟨i, by omega⟩, ⟨j', by omega⟩), Or.inl ⟨rfl, hj'⟩, Or.inr ⟨rfl, hi⟩⟩
  · exact h1 i j hi hj
  · exact h2 i j hi hj
  · exact touch_symm (h1 i' j' hi' hj')
  · exact h4 _ (Or.inr (Or.inl rfl))
  · exact h3
  · exact touch_symm (h2 i' j' hi' hj')
  · exact touch_symm h3
  · exact h4 _ (Or.inr (Or.inr rfl))

/-- Step 3. A set that meets all sets of the family has at least `k + 1` elements. -/
lemma step3 (hk : 2 ≤ k) (X : Finset (Fin k × Fin k)) (hX : ∀ B ∈ family k, ∃ v ∈ B, v ∈ X) :
    k + 1 ≤ X.card := by
  classical
  let Y := X.filter fun v => (v.1 : ℕ) < k - 1 ∧ (v.2 : ℕ) < k - 1
  have hY : k - 1 ≤ Y.card := by
    by_contra! hlt
    -- a row and a column of the smaller grid without an element of `X`
    have hmiss : ∀ f : Fin k × Fin k → ℕ, ∃ i < k - 1, ∀ v ∈ Y, f v ≠ i := by
      intro f
      obtain ⟨i, hi, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (Y.image f).card < (Finset.range (k - 1)).card by
          rw [Finset.card_range]; exact Finset.card_image_le.trans_lt hlt)
      exact ⟨i, Finset.mem_range.mp hi, fun v hv e => hn (Finset.mem_image.mpr ⟨v, hv, e⟩)⟩
    obtain ⟨i, hi, h1⟩ := hmiss fun v => v.1
    obtain ⟨j, hj, h2⟩ := hmiss fun v => v.2
    obtain ⟨v, hv, hvX⟩ := hX _ (Or.inl ⟨i, j, hi, hj, rfl⟩)
    rcases hv with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h1 v (Finset.mem_filter.mpr ⟨hvX, by omega, h4⟩) h3
    · exact h2 v (Finset.mem_filter.mpr ⟨hvX, h4, by omega⟩) h3
  obtain ⟨r, hr, hrX⟩ := hX _ (Or.inr (Or.inl rfl))
  obtain ⟨s, hs, hsX⟩ := hX _ (Or.inr (Or.inr rfl))
  have hr' : (r.1 : ℕ) = k - 1 := hr
  have hsY : s ∉ Y := fun h => by have := (Finset.mem_filter.mp h).2.2; have := hs.1; omega
  have hrY : r ∉ insert s Y := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · have := hs.2; omega
    · have := (Finset.mem_filter.mp h).2.1; omega
  have hsub : insert r (insert s Y) ⊆ X :=
    Finset.insert_subset hrX (Finset.insert_subset hsX (Finset.filter_subset _ _))
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hrY, Finset.card_insert_of_notMem hsY] at this
  omega

/-- comb.minors.grid.proof. For `k ≥ 2` the tree-width of the `k × k` grid is `k`; for `k = 1` it
is `0`. -/
theorem grid_treeWidth : (∀ k, 2 ≤ k → treeWidth (grid k) = k) ∧ treeWidth (grid 1) = 0 := by
  constructor
  · intro k hk
    refine le_antisymm (step1 hk) ?_
    have := (brambles.{0, 0} (grid k)).2 (family k) (step2_connected hk) (step2_touch hk) (k + 1)
      fun X hX => by
        by_contra! h
        exact hX.not_ge (step3 hk X h)
    simpa using this
  · refine Nat.le_zero.mp (Nat.sInf_le ?_)
    refine ⟨1, ⊥, fun _ => Finset.univ, ⟨.of_subsingleton, fun v => ⟨0, by simp⟩,
      fun u v _ => ⟨0, by simp⟩, fun v => ?_⟩, by simp [width]⟩
    exact connected_iff.mpr ⟨⟨0, by simp⟩, fun a _ b _ => Subsingleton.elim a b ▸ .refl (by simp)⟩

end Arche.Lessons.GraphMinors.Grid
