import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions4.Census

abbrev Roads := List (ℕ × ℕ)
abbrev Path := List ℕ

def order (n : ℕ) : ℕ := 6 * n + 4

def outerPorts : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | j + 1 => (6 + 6 * j, 7 + 6 * j, 8 + 6 * j)

def roads (n : ℕ) : Roads :=
  let layers := (List.range n).flatMap fun j =>
    let (u, w, z) := outerPorts j
    let a := 3 + 6 * j
    let b := a + 1
    let c := a + 2
    let d := a + 3
    let e := a + 4
    let f := a + 5
    [(u, a), (w, b), (z, c), (a, b), (a, d), (b, e), (c, d), (c, f), (e, f)]
  let (u, w, z) := outerPorts n
  let k := order n - 1
  [(0, 1), (0, 2), (1, 2)] ++ layers ++ [(u, k), (w, k), (z, k)]

def neighbors (r : Roads) (x : ℕ) : List ℕ :=
  r.filterMap fun (a, b) => if a = x then some b else if b = x then some a else none

def Adj (r : Roads) (x y : ℕ) : Prop := (x, y) ∈ r ∨ (y, x) ∈ r

private theorem mem_neighbors (r : Roads) (x y : ℕ) (h : x ≠ y) :
    y ∈ neighbors r x ↔ Adj r x y := by
  simp only [neighbors, Adj, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hm, he⟩
    split at he
    · rename_i hx
      simp only [Option.some.injEq] at he
      exact Or.inl (hx ▸ he ▸ hm)
    · split at he
      · rename_i hx
        simp only [Option.some.injEq] at he
        exact Or.inr (hx ▸ he ▸ hm)
      · contradiction
  · rintro (hm | hm)
    · exact ⟨(x, y), hm, by simp⟩
    · exact ⟨(y, x), hm, by simp [h.symm]⟩

abbrev Adjacency := Array (List ℕ)

def atVertex (t : Adjacency) (v : ℕ) : List ℕ := t[v]?.getD []

def table (n : ℕ) : Adjacency := ((List.range (order n)).map (neighbors (roads n))).toArray

private theorem table_at (n v : ℕ) (hv : v < order n) :
    atVertex (table n) v = neighbors (roads n) v := by
  simp [table, atVertex, hv]

def ValidTail (t : Adjacency) (close : Option ℕ) : ℕ → ℕ → Set ℕ → Path → Prop
  | 0, v, _, [] => ∀ u ∈ close, u ∈ atVertex t v
  | 0, _, _, _ :: _ => False
  | _ + 1, _, _, [] => False
  | fuel + 1, v, available, x :: xs =>
    x ∈ atVertex t v ∧ x ∈ available ∧ ValidTail t close fuel x (available \ {x}) xs

def suffixes (t : Adjacency) (close : Option ℕ) : ℕ → ℕ → ℕ → List Path
  | 0, v, _ =>
    if (close.all fun u => (atVertex t v).contains u) then [[]] else []
  | fuel + 1, v, mask =>
    (atVertex t v).flatMap fun x =>
      if mask.testBit x then
        (suffixes t close fuel x (mask ^^^ (2 ^ x))).map (x :: ·)
      else []

private theorem mask_remove {mask x : ℕ} (hx : mask.testBit x = true) :
    {y | (mask ^^^ 2 ^ x).testBit y = true} = {y | mask.testBit y = true} \ {x} := by
  ext y
  by_cases h : x = y
  · subst y
    simp [Nat.testBit_two_pow, hx]
  · simp [Nat.testBit_two_pow, h, Ne.symm h]

theorem mem_suffixes (t : Adjacency) (close : Option ℕ) (fuel v mask : ℕ) (xs : Path) :
    xs ∈ suffixes t close fuel v mask ↔
      ValidTail t close fuel v {x | mask.testBit x = true} xs := by
  induction fuel generalizing v mask xs with
  | zero =>
    cases xs with
    | nil => cases close <;> simp [suffixes, ValidTail]
    | cons x xs =>
      simp only [suffixes, ValidTail]
      split <;> simp
  | succ fuel ih =>
    cases xs with
    | nil =>
      simp only [suffixes, ValidTail, List.mem_flatMap, iff_false]
      rintro ⟨x, _, h⟩
      split at h <;> simp at h
    | cons x xs =>
      simp only [suffixes, ValidTail, List.mem_flatMap]
      constructor
      · rintro ⟨y, hy, hm⟩
        split at hm
        · rename_i hbit
          obtain ⟨rest, hr, he⟩ := List.mem_map.mp hm
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          exact ⟨hy, hbit, mask_remove hbit ▸ (ih _ _ _).mp hr⟩
        · simp at hm
      · rintro ⟨hx, hbit, ht⟩
        have hbit' : mask.testBit x = true := hbit
        refine ⟨x, hx, ?_⟩
        rw [ite_eq_left hbit']
        exact List.mem_map.mpr ⟨xs, (ih _ _ _).mpr (by rwa [mask_remove hbit']), rfl⟩

private theorem initial_mask (n : ℕ) :
    {x | ((2 ^ order n - 1) ^^^ 1).testBit x = true} = {x | x < order n ∧ x ≠ 0} := by
  ext x
  have ht : (1 : ℕ).testBit x = decide (0 = x) :=
    Nat.testBit_two_pow (n := 0) (m := x)
  simp only [Set.mem_ofPred_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht]
  by_cases h : x = 0
  · simp [h, order]
  · simp [h, Ne.symm h]

def closedWords (n : ℕ) : List Path :=
  (suffixes (table n) (some 0) (order n - 1) 0 ((2 ^ order n - 1) ^^^ 1)).map (0 :: ·)

theorem mem_closedWords (n : ℕ) (xs : Path) :
    0 :: xs ∈ closedWords n ↔
      ValidTail (table n) (some 0) (order n - 1) 0 {x | x < order n ∧ x ≠ 0} xs := by
  rw [← initial_mask n, ← mem_suffixes]
  simp [closedWords]

private theorem valid_tail_data (t : Adjacency) (close : Option ℕ) (fuel v : ℕ)
    (available : Set ℕ) (xs : Path) (h : ValidTail t close fuel v available xs) :
    xs.length = fuel ∧ xs.Nodup ∧ (∀ x ∈ xs, x ∈ available) ∧
    (v :: xs).IsChain (fun a b => b ∈ atVertex t a) ∧
    ∀ u ∈ close, u ∈ atVertex t ((v :: xs).getLastD v) := by
  induction fuel generalizing v available xs with
  | zero =>
    cases xs with
    | nil => simpa [ValidTail] using h
    | cons x xs => exact (show False from h).elim
  | succ fuel ih =>
    cases xs with
    | nil => exact (show False from h).elim
    | cons x xs =>
      obtain ⟨hx, ha, ht⟩ := h
      obtain ⟨hl, hd, hav, hc, he⟩ := ih x _ xs ht
      refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun hm => (hav x hm).2 rfl, hd⟩,
        ?_, List.isChain_cons_cons.mpr ⟨hx, hc⟩, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ha
        · exact (hav _ hw).1
      · cases xs <;> exact he

theorem closedWord_data (n : ℕ) (p : Path) (h : p ∈ closedWords n) :
    p.length = order n ∧ p.Nodup ∧ (∀ x : ℕ, x ∈ p ↔ x < order n) ∧ p.head? = some 0 ∧
    p.IsChain (Adj (roads n)) ∧ Adj (roads n) (p.getLastD 0) 0 := by
  obtain ⟨xs, _, rfl⟩ := List.mem_map.mp h
  obtain ⟨hl, hd, hav, hc, he⟩ := valid_tail_data _ _ _ _ _ _ ((mem_closedWords n xs).mp h)
  have length_eq : (0 :: xs).length = order n := by simp [hl, order]
  have nodup : (0 :: xs).Nodup := List.nodup_cons.mpr ⟨fun hz => (hav 0 hz).2 rfl, hd⟩
  have bounded : ∀ x ∈ (0 :: xs), x < order n := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [order]
    · exact (hav x hx).1
  have hs : (0 :: xs).toFinset = Finset.range (order n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_range.mpr (bounded x (List.mem_toFinset.mp hx))
    · rw [Finset.card_range, List.toFinset_card_of_nodup nodup, length_eq]
  refine ⟨length_eq, nodup, fun x => ?_, rfl, ?_, ?_⟩
  · rw [← List.mem_toFinset, hs, Finset.mem_range]
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have ha := List.isChain_iff_getElem.mp hc i hi
    rw [table_at n _ (bounded _ (List.getElem_mem _))] at ha
    apply (mem_neighbors _ _ _ ?_).mp ha
    exact fun h => (show i ≠ i + 1 by omega) (nodup.getElem_inj_iff.mp h)
  · have hm := he 0 (by simp)
    have hmemb : (0 :: xs).getLastD 0 ∈ 0 :: xs := by
      rw [List.getLastD_cons]
      exact List.getLastD_mem_cons
    rw [table_at n _ (bounded _ hmemb)] at hm
    apply (mem_neighbors _ _ _ ?_).mp hm
    intro hz
    have hne : xs ≠ [] := by
      intro hx
      simp [hx, order] at length_eq
    have hlast : (0 :: xs).getLastD 0 ∈ xs := by
      rw [List.getLastD_cons]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
      exact List.getLast_mem hne
    exact (hav _ hlast).2 hz


def closingEdges (p : Path) : Roads := p.zip (p.tail ++ p.take 1)

def edgeKey (r : Roads) (p : Path) : Roads :=
  r.filter fun (a, b) => (closingEdges p).contains (a, b) || (closingEdges p).contains (b, a)

def cycleEdges (n : ℕ) : List Roads :=
  ((closedWords n).map (edgeKey (roads n))).eraseDups

end Arche.Lessons.Astra.CombCorridorsHardQuestions4.Census
