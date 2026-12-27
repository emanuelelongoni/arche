import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# Telephone numbers of different lengths

A telephone number is a list of the ten digits. The numbers in use are a finite set of lists.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N12Entropy.Telephone
open Finset

/-- A row of digits. -/
abbrev Row := List (Fin 10)

/-- No number of the set begins with another one. -/
def Allowed (A : Finset Row) : Prop := ∀ a ∈ A, ∀ b ∈ A, a <+: b → a = b

/-- All rows of `k` digits. -/
def rows (k : ℕ) : Finset Row := univ.image fun v : List.Vector (Fin 10) k => v.val

lemma mem_rows (v : Row) (k : ℕ) : v ∈ rows k ↔ v.length = k := by
  simp only [rows, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨w, rfl⟩; exact w.property, fun h => ⟨⟨v, h⟩, rfl⟩⟩

lemma card_rows (k : ℕ) : #(rows k) = 10 ^ k := by
  rw [rows, card_image_of_injective (f := fun v : List.Vector (Fin 10) k => v.val) _
    fun _ _ e => Subtype.ext e, card_univ, card_vector,
    Fintype.card_fin]

/-- The rows of `k` digits that begin with `a`. -/
def after (k : ℕ) (a : Row) : Finset Row := (rows k).filter (a <+: ·)

/-- A number with `l` digits is the beginning of `10 ^ (k - l)` rows of `k` digits. -/
lemma card_after {k : ℕ} {a : Row} (h : a.length ≤ k) : #(after k a) = 10 ^ (k - a.length) := by
  have e : after k a = (rows (k - a.length)).image (a ++ ·) := by
    ext v
    simp only [after, mem_filter, mem_image, mem_rows]
    constructor
    · rintro ⟨l, u, rfl⟩
      rw [List.length_append] at l
      exact ⟨u, by omega, rfl⟩
    · rintro ⟨u, l, rfl⟩
      exact ⟨by rw [List.length_append]; omega, u, rfl⟩
  rw [e, card_image_of_injective _ fun _ _ => List.append_cancel_left, card_rows]

/-- The rows of `k` digits that begin with a number of `A`. -/
def blocked (k : ℕ) (A : Finset Row) : Finset Row := A.biUnion (after k)

/-- Step 1: no row begins with two numbers of `A`, so the blocked rows can be added up. -/
lemma card_blocked {k : ℕ} {A : Finset Row} (h : Allowed A) (len : ∀ a ∈ A, a.length ≤ k) :
    #(blocked k A) = ∑ a ∈ A, 10 ^ (k - a.length) := by
  rw [blocked, card_biUnion]
  · exact sum_congr rfl fun a ha => card_after (len a ha)
  · intro a ha b hb ne
    refine disjoint_left.mpr fun v va vb => ?_
    rcases List.prefix_or_prefix_of_prefix (mem_filter.mp va).2 (mem_filter.mp vb).2 with e | e
    · exact ne (h a ha b hb e)
    · exact ne (h b hb a ha e).symm

/-- The rows of `k` digits that are not blocked. -/
def free (k : ℕ) (A : Finset Row) : Finset Row := rows k \ blocked k A

lemma mem_free {k : ℕ} {A : Finset Row} {v : Row} :
    v ∈ free k A ↔ v.length = k ∧ ∀ a ∈ A, ¬ a <+: v := by
  simp only [free, blocked, after, mem_sdiff, mem_biUnion, mem_filter, mem_rows, not_exists,
    not_and]
  exact ⟨fun h => ⟨h.1, fun a ha => h.2 a ha h.1⟩, fun h => ⟨h.1, fun a ha _ => h.2 a ha⟩⟩

lemma card_free {k : ℕ} {A : Finset Row} (h : Allowed A) (len : ∀ a ∈ A, a.length ≤ k) :
    #(free k A) = 10 ^ k - ∑ a ∈ A, 10 ^ (k - a.length) := by
  rw [free, card_sdiff_of_subset, card_rows, card_blocked h len]
  exact biUnion_subset.mpr fun a _ => filter_subset _ _

/-- Step 2: new rows of `k` digits can be added exactly if none of them is blocked. -/
lemma add_iff {k : ℕ} {A B : Finset Row} (h : Allowed A) (len : ∀ a ∈ A, a.length ≤ k)
    (new : Disjoint A B) (hB : ∀ b ∈ B, b.length = k) : Allowed (A ∪ B) ↔ B ⊆ free k A := by
  constructor
  · intro all b hb
    refine mem_free.mpr ⟨hB b hb, fun a ha e => ?_⟩
    have := all a (mem_union_left _ ha) b (mem_union_right _ hb) e
    exact disjoint_left.mp new ha (this ▸ hb)
  · intro sub a ha b hb e
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact h a ha b hb e
    · exact ((mem_free.mp (sub hb)).2 a ha e).elim
    · -- the old number `b` is not longer than the new one
      exact e.eq_of_length_le ((len b hb).trans_eq (hB a ha).symm)
    · exact e.eq_of_length ((hB a ha).trans (hB b hb).symm)

/-- `A` consists of `x` numbers with two digits and `y` numbers with three digits. -/
structure Plan (x y : ℕ) (A : Finset Row) : Prop where
  allowed : Allowed A
  digits : ∀ a ∈ A, a.length = 2 ∨ a.length = 3
  two : #(A.filter fun a => a.length = 2) = x
  three : #(A.filter fun a => a.length = 3) = y

lemma Plan.sum {x y : ℕ} {A : Finset Row} (h : Plan x y A) (f : ℕ → ℕ) :
    ∑ a ∈ A, f a.length = x * f 2 + y * f 3 := by
  rw [← sum_filter_add_sum_filter_not A fun a => a.length = 2]
  have e : (A.filter fun a => ¬ a.length = 2) = A.filter fun a => a.length = 3 :=
    filter_congr fun a ha => by have := h.digits a ha; omega
  rw [e, sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const, h.two, smul_eq_mul]
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const, h.three, smul_eq_mul]

/-- The sizes of the sets of numbers with four digits that can be added to `A`. -/
def sizes (A : Finset Row) : Set ℕ :=
  {m | ∃ B : Finset Row, (∀ b ∈ B, b.length = 4) ∧ Allowed (A ∪ B) ∧ #B = m}

/-- All free rows can be added at once, and no others. -/
lemma greatest {x y : ℕ} {A : Finset Row} (h : Plan x y A) :
    IsGreatest (sizes A) (10 ^ 4 - (x * 100 + y * 10)) := by
  have len : ∀ a ∈ A, a.length ≤ 4 := fun a ha => by have := h.digits a ha; omega
  have new (B : Finset Row) (hB : ∀ b ∈ B, b.length = 4) : Disjoint A B :=
    disjoint_left.mpr fun a ha hb => by have := h.digits a ha; have := hB a hb; omega
  have c : #(free 4 A) = 10 ^ 4 - (x * 100 + y * 10) := by
    rw [card_free h.allowed len, h.sum fun l => 10 ^ (4 - l)]
    simp
  have four : ∀ b ∈ free 4 A, b.length = 4 := fun b hb => (mem_free.mp hb).1
  rw [← c]
  refine ⟨⟨_, four, (add_iff h.allowed len (new _ four) four).mpr Subset.rfl, rfl⟩, ?_⟩
  rintro m ⟨B, hB, all, rfl⟩
  exact card_le_card ((add_iff h.allowed len (new B hB) hB).mp all)

/-- Numbers with three digits can be added as long as free rows are left. -/
lemma add_three {x y : ℕ} {A C : Finset Row} (h : Plan x y A) (new : Disjoint A C)
    (hC : ∀ c ∈ C, c.length = 3) (all : Allowed (A ∪ C)) : Plan x (y + #C) (A ∪ C) where
  allowed := all
  digits a ha := (mem_union.mp ha).elim (h.digits a) fun c => .inr (hC a c)
  two := by
    rw [filter_union, filter_false_of_mem (s := C) fun c hc => by rw [hC c hc]; decide,
      union_empty, h.two]
  three := by
    rw [filter_union, filter_true_of_mem hC, card_union_of_disjoint, h.three]
    exact disjoint_of_subset_left (filter_subset _ _) new

/-- Of the rows of three digits `1000 - (10 x + y)` are free. -/
lemma room {x y : ℕ} {A : Finset Row} (h : Plan x y A) {m : ℕ} (hm : m ≤ 1000 - (x * 10 + y)) :
    ∃ C : Finset Row, Disjoint A C ∧ (∀ c ∈ C, c.length = 3) ∧ #C = m ∧ Allowed (A ∪ C) := by
  have len : ∀ a ∈ A, a.length ≤ 3 := fun a ha => by have := h.digits a ha; omega
  have c : #(free 3 A) = 1000 - (x * 10 + y) := by
    rw [card_free h.allowed len, h.sum fun l => 10 ^ (3 - l)]
    simp
  obtain ⟨C, sub, e⟩ := exists_subset_card_eq (hm.trans_eq c.symm)
  have three : ∀ v ∈ C, v.length = 3 := fun v hv => (mem_free.mp (sub hv)).1
  have new : Disjoint A C :=
    disjoint_left.mpr fun a ha hc => (mem_free.mp (sub hc)).2 a ha (List.prefix_refl a)
  exact ⟨C, new, three, e, (add_iff h.allowed len new three).mpr sub⟩

/-- There are sets of old numbers as in the problem. -/
lemma old_exists : ∃ A, Plan 5 800 A := by
  obtain ⟨T, sub, e⟩ := exists_subset_card_eq (s := rows 2) (n := 5) (by rw [card_rows]; decide)
  have two : ∀ a ∈ T, a.length = 2 := fun a ha => (mem_rows a 2).mp (sub ha)
  have h : Plan 5 0 T := {
    allowed := fun a ha b hb p => p.eq_of_length ((two a ha).trans (two b hb).symm)
    digits := fun a ha => .inl (two a ha)
    two := by rw [filter_true_of_mem two, e]
    three := by
      rw [filter_false_of_mem fun a ha => by rw [two a ha]; decide, card_empty] }
  obtain ⟨C, new, three, c, all⟩ := room h (m := 800) (by norm_num)
  exact ⟨T ∪ C, by simpa [c] using add_three h new three all⟩

/-- x.prob.codes.telephone.solution. The old numbers are any set `A` as in the problem, and there is
one. They block `8500` rows of four digits.
(a) The greatest number of numbers with four digits that can be added is `1500`.
(b) Of the rows of three digits `150` are free. One can add `100` numbers with three digits, and
however they are chosen, the greatest number of numbers with four digits is then `500`. -/
theorem telephone : (∃ A, Plan 5 800 A) ∧ ∀ A, Plan 5 800 A →
    #(blocked 4 A) = 8500 ∧ IsGreatest (sizes A) 1500 ∧ #(free 3 A) = 150 ∧
    (∃ C : Finset Row, Disjoint A C ∧ (∀ c ∈ C, c.length = 3) ∧ #C = 100 ∧ Allowed (A ∪ C)) ∧
    ∀ C : Finset Row, Disjoint A C → (∀ c ∈ C, c.length = 3) → #C = 100 → Allowed (A ∪ C) →
      IsGreatest (sizes (A ∪ C)) 500 := by
  refine ⟨old_exists, fun A h => ⟨?_, greatest h, ?_, room h (by norm_num), ?_⟩⟩
  · rw [card_blocked h.allowed fun a ha => by have := h.digits a ha; omega,
      h.sum fun l => 10 ^ (4 - l)]
    simp
  · rw [card_free h.allowed fun a ha => by have := h.digits a ha; omega,
      h.sum fun l => 10 ^ (3 - l)]
    simp
  · intro C new three c all
    -- the new numbers with three digits block `1000` further rows
    have := greatest (add_three h new three all)
    rwa [c] at this

end Arche.Lessons.Next.N12Entropy.Telephone
