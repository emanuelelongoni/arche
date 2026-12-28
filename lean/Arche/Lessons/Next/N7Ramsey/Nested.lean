import Arche.Lessons.Next.N7Ramsey.Numbers

/-! A colouring inside a colouring: the numbers of points multiply, and so do the sizes of the
largest sets of one colour. -/

namespace Arche.Lessons.Next.N7Ramsey.Nested
open Finset Arche.Lessons.Ramsey.Graphs

/-- The pairs of `n` points can be coloured red (`true`) and blue (`false`) such that no `k` points
have only pairs of one colour. -/
def Avoid (n k : ℕ) : Prop :=
  ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧ ∀ b, ¬ Has c univ b k

/-- The names of the points do not matter. -/
lemma avoid_of {V : Type} {c : V → V → Bool} (sym : ∀ x y, c x y = c y x) {S : Finset V}
    {n k : ℕ} (hS : S.card = n) (no : ∀ b, ¬ Has c S b k) : Avoid n k := by
  let e : Fin n ≃ S := (S.equivFinOfCardEq hS).symm
  let f : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨fun i j => c (f i) (f j), fun _ _ => sym _ _, ?_⟩
  rintro b ⟨U, -, size, one⟩
  refine no b ⟨U.map f, ?_, by rw [card_map, size], ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact (e i).2
  · intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact one hi hj fun h => ne (h ▸ rfl)

section product
variable {P Q : Type} [DecidableEq P]

/-- The colouring of the pairs `(x, y)`: the outer colour if the first coordinates differ, and the
inner colour if they are equal. -/
def nest (c : P → P → Bool) (d : Q → Q → Bool) (p q : P × Q) : Bool :=
  if p.1 = q.1 then d p.2 q.2 else c p.1 q.1

lemma nest_sym {c : P → P → Bool} {d : Q → Q → Bool} (hc : ∀ x y, c x y = c y x)
    (hd : ∀ x y, d x y = d y x) (p q : P × Q) : nest c d p q = nest c d q p := by
  simp only [nest, hc p.1 q.1, hd p.2 q.2, eq_comm (a := p.1)]

/-- If no `k + 1` points have only pairs of the colour `r`, a set with only such pairs has at most
`k` points. -/
lemma card_le {V : Type} [Fintype V] {c : V → V → Bool} {r : Bool} {k : ℕ}
    (no : ¬ Has c univ r (k + 1)) {T : Finset V}
    (one : (T : Set V).Pairwise fun i j => c i j = r) : T.card ≤ k := by
  by_contra! lt
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq (show k + 1 ≤ T.card from lt)
  exact no ⟨U, subset_univ _, size, one.mono (coe_subset.mpr sub)⟩

variable [DecidableEq Q] [Fintype P] [Fintype Q]

/-- Step 1. A set `S` with only pairs of one colour has at most `a * b` points. -/
lemma size_le {c : P → P → Bool} {d : Q → Q → Bool} {r : Bool} {a b : ℕ}
    (hc : ¬ Has c univ r (a + 1)) (hd : ¬ Has d univ r (b + 1)) {S : Finset (P × Q)}
    (one : (S : Set (P × Q)).Pairwise fun p q => nest c d p q = r) : S.card ≤ a * b := by
  -- the first coordinates that occur in `S`
  have outer : (S.image Prod.fst).card ≤ a := by
    refine card_le hc fun x hx x' hx' ne => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx'
    simpa [nest, ne] using one hp hq fun h => ne (congrArg Prod.fst h)
  -- the second coordinates that occur with a given first one
  have inner (x : P) : ((S.filter fun p => p.1 = x).image Prod.snd).card ≤ b := by
    refine card_le hd fun y hy y' hy' ne => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy'
    obtain ⟨hp, px⟩ := mem_filter.mp hp
    obtain ⟨hq, qx⟩ := mem_filter.mp hq
    simpa [nest, px, qx] using one hp hq fun h => ne (congrArg Prod.snd h)
  have fibre (x : P) : (S.filter fun p => p.1 = x).card ≤ b := by
    rw [← card_image_of_injOn (f := Prod.snd)]
    · exact inner x
    · intro p hp q hq e
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  calc S.card = ∑ x ∈ S.image Prod.fst, (S.filter fun p => p.1 = x).card :=
        card_eq_sum_card_image _ _
    _ ≤ ∑ _x ∈ S.image Prod.fst, b := sum_le_sum fun x _ => fibre x
    _ = (S.image Prod.fst).card * b := by rw [sum_const, smul_eq_mul]
    _ ≤ a * b := Nat.mul_le_mul_right b outer

end product

/-- Step 1, the general claim. It needs no condition on the four numbers. -/
lemma product {m n a b : ℕ} (hm : Avoid m (a + 1)) (hn : Avoid n (b + 1)) :
    Avoid (m * n) (a * b + 1) := by
  obtain ⟨c, hc, noc⟩ := hm
  obtain ⟨d, hd, nod⟩ := hn
  refine avoid_of (S := univ) (nest_sym hc hd) (by simp) ?_
  rintro r ⟨S, -, size, one⟩
  have := size_le (noc r) (nod r) one
  omega

/-- Seventeen points, from the certified theorem on `R(4, 4)`. -/
lemma seventeen : Avoid 17 4 := by
  have h := Numbers.eighteen.2.1
  unfold Numbers.Enough at h
  push Not at h
  obtain ⟨V, _, c, sym, S, hS, red, blue⟩ := h
  exact avoid_of sym hS (Bool.forall_bool.mpr ⟨blue, red⟩)

/-- comb.disorder.nested.proof. The general claim, and the two numbers. -/
theorem nested :
    (∀ m n a b : ℕ, 1 ≤ m → 1 ≤ n → 1 ≤ a → 1 ≤ b →
      Avoid m (a + 1) → Avoid n (b + 1) → Avoid (m * n) (a * b + 1)) ∧
    Avoid 289 10 ∧ Avoid 4913 28 := by
  -- Step 2
  have two : Avoid 289 10 := product (m := 17) (n := 17) (a := 3) (b := 3) seventeen seventeen
  exact ⟨fun _ _ _ _ _ _ _ _ => product, two,
    product (m := 289) (n := 17) (a := 9) (b := 3) two seventeen⟩

end Arche.Lessons.Next.N7Ramsey.Nested
