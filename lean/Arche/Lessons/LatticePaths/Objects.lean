import Arche.Lessons.Counting.Catalan
import Arche.Lessons.LatticePaths.Shared
import Mathlib.Data.Tree.Basic
import Mathlib.Order.Partition.Finpartition

namespace Arche.Lessons.LatticePaths.Objects
open Finset Shared
open Counting.Catalan (W parts empty generating)

/-! ### Step 1: brackets -/

/-- The number `C_n`. -/
def number (n : ℕ) : ℚ := 1/((n:ℚ)+1) * ((2*n).choose n : ℕ)

/-- The number of the balanced sequences with `n` pairs. -/
noncomputable def C (n : ℕ) : ℕ := Nat.card (W n)

lemma C_formula (n : ℕ) : (C n : ℚ) = number n := by
  have := generating n
  have h : (C n : ℚ) * (n+1) = (2*n).choose n := by exact_mod_cast this
  have : (n:ℚ)+1 ≠ 0 := by positivity
  rw [number, ← h]; field_simp

lemma C_zero : C 0 = 1 := empty

/-- A balanced sequence with `n+1` pairs is `(u)v` with balanced `u` and `v`. -/
lemma C_succ (n : ℕ) : C (n+1) = ∑ i ∈ range (n+1), C i * C (n-i) := by
  rw [C, Nat.card_congr (parts n), Nat.card_sigma]
  simp only [Nat.card_prod]
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => C i * C j)]
  exact sum_coe_sort (antidiagonal n) fun p => C p.1 * C p.2

/-- The recursion and the start value determine the numbers. -/
lemma determined (f : ℕ → ℕ) (h₀ : f 0 = 1)
    (h : ∀ n, f (n+1) = ∑ i ∈ range (n+1), f i * f (n-i)) (n : ℕ) : f n = C n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [h₀, C_zero]
    · rw [h, C_succ]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ih i (by omega), ih (n-i) (by omega)]

/-! ### Step 2: trees -/

/-- The binary trees with `n` nodes. -/
abbrev Trees (n : ℕ) := {t : BinaryTree Unit // t.numNodes = n}

/-- A tree with `n+1` nodes consists of a root and two trees with `n` nodes in total. -/
def cutTree (n : ℕ) : Trees (n+1) ≃ Σ p : antidiagonal n, Trees p.1.1 × Trees p.1.2 where
  toFun
    | ⟨.nil, h⟩ => absurd h (by simp [BinaryTree.numNodes])
    | ⟨.node _ u v, h⟩ => ⟨⟨(u.numNodes, v.numNodes), by
        rw [HasAntidiagonal.mem_antidiagonal]; simpa [BinaryTree.numNodes] using h⟩, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
  invFun p := ⟨.node () p.2.1.1 p.2.2.1, by
    have := HasAntidiagonal.mem_antidiagonal.mp p.1.2
    rw [BinaryTree.numNodes, p.2.1.2, p.2.2.2, this]⟩
  left_inv
    | ⟨.nil, h⟩ => absurd h (by simp [BinaryTree.numNodes])
    | ⟨.node _ u v, h⟩ => rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, h⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp only at hu hv
    subst hu hv
    rfl

lemma trees_zero : Nat.card (Trees 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have all (t : Trees 0) : t = ⟨.nil, rfl⟩ := by
    obtain ⟨_ | _, h⟩ := t
    · rfl
    · simp [BinaryTree.numNodes] at h
  exact ⟨⟨fun a b => (all a).trans (all b).symm⟩, ⟨⟨.nil, rfl⟩⟩⟩

instance finite_trees (n : ℕ) : Finite (Trees n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact Nat.finite_of_card_ne_zero (by rw [trees_zero]; decide)
    · have (p : antidiagonal n) : Finite (Trees p.1.1 × Trees p.1.2) := by
        have := HasAntidiagonal.mem_antidiagonal.mp p.2
        have := ih p.1.1 (by omega)
        have := ih p.1.2 (by omega)
        infer_instance
      exact Finite.of_equiv _ (cutTree n).symm

/-- Part (a). -/
theorem trees (n : ℕ) : Nat.card (Trees n) = C n := by
  refine determined (fun n => Nat.card (Trees n)) trees_zero (fun n => ?_) n
  rw [Nat.card_congr (cutTree n), Nat.card_sigma]
  simp only [Nat.card_prod]
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.card (Trees i) * Nat.card (Trees j))]
  exact sum_coe_sort (antidiagonal n) fun p => Nat.card (Trees p.1) * Nat.card (Trees p.2)

/-! ### Step 3: triangulations -/

/-- The triangle at one side leaves two polygons, which are divided independently. The polygon has
the vertices `p,…,p+n+1`. -/
lemma card_fulls (n : ℕ) : ∀ p, #(fulls p (p+n+1)) = C n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    rcases n with _ | n
    · rw [add_zero, fulls_segment, card_singleton, C_zero]
    · have cut := card_cut (p := p) (q := p+(n+1)+1) (by omega) fun _ => True
      simp only [filter_true, card_product] at cut
      rw [cut, C_succ]
      symm
      refine sum_bij (fun i _ => p+i+1) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range] at hi; exact mem_Ioo.mpr (by omega)
      · intro i _ j _ e; omega
      · intro r hr
        rw [mem_Ioo] at hr
        exact ⟨r-p-1, mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [mem_range] at hi
        rw [ih i (by omega) p, show p+(n+1)+1 = (p+i+1)+(n-i)+1 by omega,
          ih (n-i) (by omega) (p+i+1)]

/-- Part (b). -/
theorem polygons (n : ℕ) : #(triangulations (n+2)) = C n := by
  have h := with_sides (n+2) fun _ => True
  simp only [filter_true] at h
  rw [h, show n+2-1 = 0+n+1 by omega, card_fulls]

/-! ### Step 4: noncrossing partitions -/

/-- There are no `a < b < c < d` with `a, c` in one block and `b, d` in another one. -/
def NonCrossing {s : Finset ℕ} (P : Finpartition s) : Prop :=
  ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧
    ∃ B ∈ P.parts, ∃ B' ∈ P.parts, B ≠ B' ∧ a ∈ B ∧ c ∈ B ∧ b ∈ B' ∧ d ∈ B'

/-- A noncrossing partition of `{p+1,…,q}` as the relation "equal or in one block". -/
structure NC (p q : ℕ) (r : Setoid ℕ) : Prop where
  inside : ∀ x y, r x y → x = y ∨ (p < x ∧ x ≤ q ∧ p < y ∧ y ≤ q)
  apart : ∀ a b c d, a < b → b < c → c < d → r a c → r b d → r a b

lemma finite_NC (p q : ℕ) : {r : Setoid ℕ | NC p q r}.Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun r : Setoid ℕ =>
    ({x ∈ range (q+1) ×ˢ range (q+1) | r x.1 x.2} : Finset (ℕ × ℕ)))
    (((range (q+1) ×ˢ range (q+1)).powerset.finite_toSet).subset ?_) ?_
  · rintro _ ⟨r, -, rfl⟩
    exact mem_coe.mpr (mem_powerset.mpr (filter_subset _ _))
  · intro r hr r' hr' e
    have key (x y : ℕ) (hx : x ≤ q) (hy : y ≤ q) : r x y ↔ r' x y := by
      have := congrArg (fun s : Finset (ℕ × ℕ) => (x, y) ∈ s) e
      simpa [Nat.lt_succ_iff, hx, hy] using this
    ext x y
    constructor
    · intro h
      rcases hr.inside x y h with rfl | b
      · exact r'.refl _
      · exact (key x y b.2.1 b.2.2.2).mp h
    · intro h
      rcases hr'.inside x y h with rfl | b
      · exact r.refl _
      · exact (key x y b.2.1 b.2.2.2).mpr h

noncomputable def ncs (p q : ℕ) : Finset (Setoid ℕ) := (finite_NC p q).toFinset

lemma mem_ncs {p q : ℕ} {r : Setoid ℕ} : r ∈ ncs p q ↔ NC p q r := by simp [ncs]

/-- The restriction to `{u+1,…,v}`. -/
def res (u v : ℕ) (r : Setoid ℕ) : Setoid ℕ where
  r x y := x = y ∨ (r x y ∧ u < x ∧ x ≤ v ∧ u < y ∧ y ≤ v)
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro x y (rfl | h)
      · exact .inl rfl
      · exact .inr ⟨r.symm h.1, by omega⟩
    · rintro x y z (rfl | h) (rfl | h')
      · exact .inl rfl
      · exact .inr h'
      · exact .inr h
      · exact .inr ⟨r.trans h.1 h'.1, by omega⟩

lemma res_iff {u v : ℕ} {r : Setoid ℕ} {x y : ℕ} :
    res u v r x y ↔ x = y ∨ (r x y ∧ u < x ∧ x ≤ v ∧ u < y ∧ y ≤ v) := Iff.rfl

lemma res_NC {p q u v : ℕ} {r : Setoid ℕ} (h : NC p q r) : NC u v (res u v r) := by
  refine ⟨fun x y w => w.imp id And.right, fun a b c d h₁ h₂ h₃ w w' => ?_⟩
  rw [res_iff] at *
  have := h.apart a b c d h₁ h₂ h₃ (w.resolve_left (by omega)).1 (w'.resolve_left (by omega)).1
  exact .inr ⟨this, by omega⟩

variable {p q j : ℕ}

/-- Send the new element `q+1` to `j`, if there is such an element. -/
def back (p q j x : ℕ) : ℕ := if x = q+1 ∧ p < j then j else x

/-- A partition of `{p+1,…,j}`, where `q+1` is added to the block of `j`, and a partition of
`{j+1,…,q}`. -/
def join (hpj : p ≤ j) (hjq : j ≤ q) {A B : Setoid ℕ} (hA : NC p j A) (hB : NC j q B) :
    Setoid ℕ where
  r x y := A (back p q j x) (back p q j y) ∨ B x y
  iseqv := by
    refine ⟨fun x => .inr (B.refl x), ?_, ?_⟩
    · rintro x y (h | h)
      · exact .inl (A.symm h)
      · exact .inr (B.symm h)
    · have mix {x y z : ℕ} (h : A (back p q j x) (back p q j y)) (h' : B y z) :
          x = y ∨ y = z := by
        have a := hA.inside _ _ h
        have b := hB.inside _ _ h'
        unfold back at a
        split_ifs at a <;> omega
      rintro x y z (h | h) (h' | h')
      · exact .inl (A.trans h h')
      · rcases mix h h' with rfl | rfl
        · exact .inr h'
        · exact .inl h
      · rcases mix (A.symm h') (B.symm h) with rfl | rfl
        · exact .inr h
        · exact .inl h'
      · exact .inr (B.trans h h')

/-- `j` is the greatest element smaller than `q+1` in the block of `q+1`, and `j = p` if there
is none. -/
def Last (p q j : ℕ) (r : Setoid ℕ) : Prop :=
  (p < j → r j (q+1)) ∧ ∀ x, j < x → x ≤ q → ¬ r x (q+1)

section join
variable (hpj : p ≤ j) (hjq : j ≤ q) {A B : Setoid ℕ} (hA : NC p j A) (hB : NC j q B)
include hpj hjq hA hB

lemma join_iff {x y : ℕ} : join hpj hjq hA hB x y ↔
    A (back p q j x) (back p q j y) ∨ B x y := Iff.rfl

/-- These two partitions are arbitrary. -/
lemma join_NC : NC p (q+1) (join hpj hjq hA hB) := by
  constructor
  · rintro x y (h | h)
    · have := hA.inside _ _ h
      unfold back at this
      split_ifs at this <;> omega
    · have := hB.inside _ _ h
      omega
  · intro a b c d h₁ h₂ h₃ h h'
    rw [join_iff] at h h' ⊢
    rcases h with h | h <;> rcases h' with h' | h'
    · left
      have i := hA.inside _ _ h
      have i' := hA.inside _ _ h'
      have top : d ≤ q+1 := by
        unfold back at i'
        split_ifs at i' <;> omega
      unfold back at i i' h h' ⊢
      by_cases e : d = q+1 ∧ p < j
      · rw [ite_eq_right (by omega), ite_eq_left e] at h'
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h ⊢
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at i
        rcases (show c < j ∨ c = j by omega) with l | rfl
        · exact hA.apart a b c j h₁ h₂ l h h'
        · exact A.trans h (A.symm h')
      · rw [ite_eq_right (by omega), ite_eq_right e] at h' i'
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h ⊢
        exact hA.apart a b c d h₁ h₂ h₃ h h'
    · have i := hA.inside _ _ h
      have i' := hB.inside _ _ h'
      unfold back at i
      split_ifs at i <;> omega
    · have i := hB.inside _ _ h
      have i' := hA.inside _ _ h'
      unfold back at i'
      split_ifs at i' <;> omega
    · exact .inr (hB.apart a b c d h₁ h₂ h₃ h h')

lemma join_last : Last p q j (join hpj hjq hA hB) := by
  constructor
  · intro h
    refine .inl ?_
    unfold back
    rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, h⟩]
  · rintro x h h' (w | w)
    · have := hA.inside _ _ w
      unfold back at this
      split_ifs at this <;> omega
    · have := hB.inside _ _ w
      omega

lemma res_join : res p j (join hpj hjq hA hB) = A ∧ res j q (join hpj hjq hA hB) = B := by
  constructor <;> ext x y <;> rw [res_iff, join_iff]
  · constructor
    · rintro (rfl | ⟨w | w, h⟩)
      · exact A.refl _
      · unfold back at w
        rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at w
      · obtain rfl : x = y := by have := hB.inside _ _ w; omega
        exact A.refl _
    · intro w
      refine (hA.inside _ _ w).imp id fun h => ⟨.inl ?_, h⟩
      unfold back
      rwa [ite_eq_right (by omega), ite_eq_right (by omega)]
  · constructor
    · rintro (rfl | ⟨w | w, h⟩)
      · exact B.refl _
      · obtain rfl : x = y := by
          have := hA.inside _ _ w
          unfold back at this
          split_ifs at this <;> omega
        exact B.refl _
      · exact w
    · exact fun w => (hB.inside _ _ w).imp id fun h => ⟨.inr w, h⟩

end join

/-- The partition consists of its restrictions, because no block contains an element of
`{p+1,…,j}` and one of `{j+1,…,q}`. -/
lemma join_res (hpj : p ≤ j) (hjq : j ≤ q) {r : Setoid ℕ} (h : NC p (q+1) r) (l : Last p q j r) :
    join hpj hjq (res_NC (u := p) (v := j) h) (res_NC (u := j) (v := q) h) = r := by
  have cut {x y : ℕ} (hx : x ≤ j) (hy : j < y) (hy' : y ≤ q) : ¬ r x y := fun w => by
    have i := h.inside x y w
    have m := l.1 (by omega)
    refine l.2 y hy hy' ?_
    rcases hx.eq_or_lt with rfl | hx
    · exact r.trans (r.symm w) m
    · exact r.trans (r.trans (r.symm w) (h.apart x j y (q+1) hx hy (by omega) w m)) m
  have top {x : ℕ} (hx : x ≤ q) (w : r x (q+1)) :
      join hpj hjq (res_NC (u := p) (v := j) h) (res_NC (u := j) (v := q) h) x (q+1) := by
    have i := h.inside _ _ w
    have : x ≤ j := by by_contra! t; exact l.2 x t hx w
    refine .inl ?_
    unfold back
    rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩]
    exact .inr ⟨r.trans w (r.symm (l.1 (by omega))), by omega⟩
  have small {x y : ℕ} (hxy : x < y) (w : r x y) :
      join hpj hjq (res_NC (u := p) (v := j) h) (res_NC (u := j) (v := q) h) x y := by
    have i := h.inside _ _ w
    rcases (show y = q+1 ∨ y ≤ q by omega) with rfl | hy
    · exact top (by omega) w
    by_cases hx : x ≤ j
    · have : y ≤ j := by by_contra! t; exact cut hx t hy w
      refine .inl ?_
      unfold back
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact .inr ⟨w, by omega⟩
    · exact .inr (.inr ⟨w, by omega⟩)
  ext x y
  constructor
  · rintro (w | w)
    · have b (x : ℕ) : r x (back p q j x) := by
        unfold back
        split_ifs with e
        · rw [e.1]; exact r.symm (l.1 e.2)
        · exact r.refl x
      rcases w with w | w
      · exact r.trans (b x) (w ▸ r.symm (b y))
      · exact r.trans (b x) (r.trans w.1 (r.symm (b y)))
    · rcases w with rfl | w
      · exact r.refl _
      · exact w.1
  · intro w
    rcases lt_trichotomy x y with t | rfl | t
    · exact small t w
    · exact Setoid.refl' _ _
    · exact Setoid.symm' _ (small t (r.symm w))

/-- The recursion for the noncrossing partitions. -/
lemma card_ncs_succ (hpq : p ≤ q) : #(ncs p (q+1)) = ∑ j ∈ Icc p q, #(ncs p j) * #(ncs j q) := by
  simp only [← card_product]
  rw [← card_sigma]
  symm
  refine card_bij (fun y hy => join (p := p) (q := q) (j := y.1) (A := y.2.1) (B := y.2.2)
    (mem_Icc.mp (mem_sigma.mp hy).1).1 (mem_Icc.mp (mem_sigma.mp hy).1).2
    (mem_ncs.mp (mem_product.mp (mem_sigma.mp hy).2).1)
    (mem_ncs.mp (mem_product.mp (mem_sigma.mp hy).2).2)) ?_ ?_ ?_
  · intro y hy
    exact mem_ncs.mpr (join_NC ..)
  · rintro ⟨j, A, B⟩ hy ⟨j', A', B'⟩ hy' e
    have m := hy
    have m' := hy'
    simp only [mem_sigma, mem_Icc, mem_product, mem_ncs] at m m'
    dsimp only at e
    have l := join_last m.1.1 m.1.2 m.2.1 m.2.2
    have l' := join_last m'.1.1 m'.1.2 m'.2.1 m'.2.2
    rw [← e] at l'
    have R : j = j' := by
      rcases lt_trichotomy j j' with t | t | t
      · exact absurd (l'.1 (by omega)) (l.2 j' t m'.1.2)
      · exact t
      · exact absurd (l.1 (by omega)) (l'.2 j t m.1.2)
    subst R
    have s := res_join m.1.1 m.1.2 m.2.1 m.2.2
    have s' := res_join m'.1.1 m'.1.2 m'.2.1 m'.2.2
    rw [e] at s
    rw [← s.1, ← s.2, s'.1, s'.2]
  · intro r hr
    rw [mem_ncs] at hr
    obtain ⟨j, h₁, h₂, l⟩ : ∃ j, p ≤ j ∧ j ≤ q ∧ Last p q j r := by
      classical
      by_cases ne : ({x ∈ Ioc p q | r x (q+1)} : Finset ℕ).Nonempty
      · obtain ⟨j, hj, last⟩ := exists_max_image _ id ne
        rw [mem_filter, mem_Ioc] at hj
        refine ⟨j, by omega, hj.1.2, fun _ => hj.2, fun x h h' w => ?_⟩
        have := last x (mem_filter.mpr ⟨mem_Ioc.mpr (by omega), w⟩)
        simp only [id] at this
        omega
      · refine ⟨p, le_rfl, hpq, fun h => absurd h (lt_irrefl _), fun x h h' w => ne ⟨x, ?_⟩⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, h'⟩, w⟩
    exact ⟨⟨j, res p j r, res j q r⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₁, h₂⟩,
      mem_product.mpr ⟨mem_ncs.mpr (res_NC hr), mem_ncs.mpr (res_NC hr)⟩⟩, join_res h₁ h₂ hr l⟩

lemma ncs_empty (p : ℕ) : #(ncs p p) = 1 := by
  rw [card_eq_one]
  refine ⟨⊥, ?_⟩
  ext r
  rw [mem_ncs, mem_singleton]
  constructor
  · intro h
    ext x y
    rw [Setoid.bot_def]
    exact ⟨fun w => (h.inside x y w).resolve_right (by omega), fun w => w ▸ r.refl _⟩
  · rintro rfl
    exact ⟨fun x y w => .inl w, fun a b c d h₁ h₂ _ w _ => absurd (show a = c from w) (by omega)⟩

lemma card_ncs (n : ℕ) : ∀ p, #(ncs p (p+n)) = C n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    rcases n with _ | n
    · rw [add_zero, ncs_empty, C_zero]
    · rw [← add_assoc, card_ncs_succ (by omega), C_succ]
      symm
      refine sum_bij (fun i _ => p+i) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr (by omega)
      · intro i _ j _ e; omega
      · intro r hr
        rw [mem_Icc] at hr
        exact ⟨r-p, mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [mem_range] at hi
        rw [ih i (by omega) p]
        conv_rhs => rw [show p+n = (p+i)+(n-i) by omega]
        rw [ih (n-i) (by omega) (p+i)]

/-- The relation "equal or in one block" of a partition. -/
def rel {s : Finset ℕ} (P : Finpartition s) : Setoid ℕ where
  r x y := x = y ∨ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨B, h, a, b⟩)
      · exact .inl rfl
      · exact .inr ⟨B, h, b, a⟩
    · rintro x y z (rfl | ⟨B, h, a, b⟩) (rfl | ⟨B', h', a', b'⟩)
      · exact .inl rfl
      · exact .inr ⟨B', h', a', b'⟩
      · exact .inr ⟨B, h, a, b⟩
      · obtain rfl := P.eq_of_mem_parts h h' b a'
        exact .inr ⟨B, h, a, b'⟩

lemma rel_iff {s : Finset ℕ} {P : Finpartition s} {x y : ℕ} :
    rel P x y ↔ x = y ∨ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B := Iff.rfl

/-- The blocks are the classes of the relation. -/
lemma rel_block {s : Finset ℕ} {P : Finpartition s} {B : Finset ℕ} (hB : B ∈ P.parts) {x : ℕ}
    (hx : x ∈ B) (y : ℕ) : y ∈ B ↔ rel P x y := by
  rw [rel_iff]
  constructor
  · exact fun h => .inr ⟨B, hB, hx, h⟩
  · rintro (rfl | ⟨B', h, a, b⟩)
    · exact hx
    · rwa [P.eq_of_mem_parts hB h hx a]

/-- Part (c). -/
theorem partitions (n : ℕ) : Nat.card {P : Finpartition (Icc 1 n) // NonCrossing P} = C n := by
  have inv {P P' : Finpartition (Icc 1 n)} (e : rel P = rel P') : P.parts ⊆ P'.parts := by
    intro B hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨B', hB', hx'⟩ := P'.exists_mem (P.le hB hx)
    have : B = B' := by
      ext y
      rw [rel_block hB hx, rel_block hB' hx', e]
    exact this ▸ hB'
  have nc {P : Finpartition (Icc 1 n)} (h : NonCrossing P) : NC 0 n (rel P) := by
    refine ⟨fun x y w => w.imp id ?_, fun a b c d h₁ h₂ h₃ w w' => ?_⟩
    · rintro ⟨B, hB, a, b⟩
      have := mem_Icc.mp (P.le hB a)
      have := mem_Icc.mp (P.le hB b)
      omega
    · obtain ⟨B, hB, a₁, a₂⟩ := w.resolve_left (by omega)
      obtain ⟨B', hB', b₁, b₂⟩ := w'.resolve_left (by omega)
      by_contra t
      exact h ⟨a, b, c, d, h₁, h₂, h₃, B, hB, B', hB',
        fun e => t (.inr ⟨B, hB, a₁, e ▸ b₁⟩), a₁, a₂, b₁, b₂⟩
  have count : Nat.card {P : Finpartition (Icc 1 n) // NonCrossing P} = Nat.card (ncs 0 n) := by
    refine Nat.card_eq_of_bijective (fun P => ⟨rel P.1, mem_ncs.mpr (nc P.2)⟩) ⟨?_, ?_⟩
    · intro P P' e
      have e := congrArg Subtype.val e
      exact Subtype.ext (Finpartition.ext (subset_antisymm (inv e) (inv e.symm)))
    · rintro ⟨r, hr⟩
      rw [mem_ncs] at hr
      classical
      let P : Finpartition (Icc 1 n) := .ofExistsUnique
        ((Icc 1 n).image fun x => {y ∈ Icc 1 n | r x y})
        (fun B hB => by
          obtain ⟨x, -, rfl⟩ := mem_image.mp hB
          exact filter_subset _ _)
        (fun x hx => by
          refine ⟨{y ∈ Icc 1 n | r x y}, ⟨mem_image_of_mem _ hx, mem_filter.mpr ⟨hx, r.refl x⟩⟩, ?_⟩
          rintro B ⟨hB, h⟩
          obtain ⟨z, -, rfl⟩ := mem_image.mp hB
          have zx := (mem_filter.mp h).2
          ext y
          rw [mem_filter, mem_filter]
          exact and_congr_right fun _ => ⟨fun w => r.trans (r.symm zx) w, fun w => r.trans zx w⟩)
        (fun h => by
          obtain ⟨x, hx, e⟩ := mem_image.mp h
          exact notMem_empty x (e ▸ mem_filter.mpr ⟨hx, r.refl x⟩))
      have same (x y : ℕ) : rel P x y ↔ r x y := by
        constructor
        · rintro (rfl | ⟨B, hB, a, b⟩)
          · exact r.refl _
          · obtain ⟨z, -, rfl⟩ := mem_image.mp hB
            exact r.trans (r.symm (mem_filter.mp a).2) (mem_filter.mp b).2
        · intro w
          refine (hr.inside x y w).imp id fun h => ?_
          have hx : x ∈ Icc 1 n := mem_Icc.mpr (by omega)
          have hy : y ∈ Icc 1 n := mem_Icc.mpr (by omega)
          exact ⟨_, mem_image_of_mem _ hx, mem_filter.mpr ⟨hx, r.refl x⟩, mem_filter.mpr ⟨hy, w⟩⟩
      refine ⟨⟨P, ?_⟩, Subtype.ext (Setoid.ext same)⟩
      rintro ⟨a, b, c, d, h₁, h₂, h₃, B, hB, B', hB', ne, a₁, a₂, b₁, b₂⟩
      have w := hr.apart a b c d h₁ h₂ h₃ ((same _ _).mp (.inr ⟨B, hB, a₁, a₂⟩))
        ((same _ _).mp (.inr ⟨B', hB', b₁, b₂⟩))
      exact ne (P.eq_of_mem_parts hB hB' ((rel_block hB a₁ b).mpr ((same _ _).mpr w)) b₁)
  rw [count, Nat.card_eq_fintype_card, Fintype.card_coe]
  have := card_ncs n 0
  rwa [zero_add] at this

/-- comb.paths.objects.proof. The number of the binary trees with `n` nodes, the number of the
triangulations of the polygon with `n+2` vertices and the number of the noncrossing partitions
of `{1,…,n}` are `1/(n+1)·C(2n,n)`, and these numbers satisfy the recursion. -/
theorem objects (n : ℕ) :
    number n = 1/((n:ℚ)+1) * ((2*n).choose n : ℕ) ∧
    (Nat.card {t : BinaryTree Unit // t.numNodes = n} : ℚ) = number n ∧
    (#(triangulations (n+2)) : ℚ) = number n ∧
    (Nat.card {P : Finpartition (Icc 1 n) // NonCrossing P} : ℚ) = number n ∧
    number (n+1) = ∑ i ∈ range (n+1), number i * number (n-i) := by
  refine ⟨rfl, by rw [trees, C_formula], by rw [polygons, C_formula], by rw [partitions, C_formula], ?_⟩
  simp only [← C_formula]
  exact_mod_cast C_succ n

end Arche.Lessons.LatticePaths.Objects
