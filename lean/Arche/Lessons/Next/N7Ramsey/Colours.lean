import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! Triangles of one colour for any number of colours, and Schur's theorem with a number. -/

namespace Arche.Lessons.Next.N7Ramsey.Colours
open Finset

/-- The numbers `T_c`. The atom starts with `T₁ = 3`; the value `T₀ = 2` gives the same numbers. -/
def T : ℕ → ℕ
  | 0 => 2
  | c + 1 => (c + 1) * (T c - 1) + 2

lemma T_ge (c : ℕ) : 2 ≤ T c := by cases c <;> simp [T]

lemma T_rec (c : ℕ) (h : 2 ≤ c) : T c = c * (T (c - 1) - 1) + 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rfl

lemma T_mono : Monotone T := by
  refine monotone_nat_of_le_succ fun c => ?_
  have h := T_ge c
  have := Nat.le_mul_of_pos_left (T c - 1) (Nat.succ_pos c)
  change T c ≤ (c + 1) * (T c - 1) + 2
  simp only [Nat.succ_eq_add_one] at this
  omega

/-- Three points of `S` whose three pairs have the same colour. -/
def Triangle {V C : Type*} (c : V → V → C) (S : Finset V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x y = c y z

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

omit [DecidableEq V] [DecidableEq C] in
/-- Step 1: with one colour any three points are as claimed. -/
lemma one_colour (c : V → V → C) (S : Finset V) (K : Finset C) (hK : K.card = 1)
    (col : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∈ K) (size : 3 ≤ S.card) : Triangle c S := by
  obtain ⟨k, rfl⟩ := card_eq_one.mp hK
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp (show 2 < S.card by omega)
  have e : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → c a b = k := fun a ha b hb n => mem_singleton.mp (col a ha b hb n)
  exact ⟨x, hx, y, hy, z, hz, xy, xz, yz, (e x hx y hy xy).trans (e x hx z hz xz).symm,
    (e x hx y hy xy).trans (e y hy z hz yz).symm⟩

/-- The induction on the number of colours. The colours that occur lie in the set `K`, so that
"the other colours" are the set `K` without green. -/
lemma triangle (n : ℕ) (hn : 1 ≤ n) (c : V → V → C) :
    ∀ (S : Finset V) (K : Finset C), K.card = n →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∈ K) → T n ≤ S.card → Triangle c S := by
  induction n, hn using Nat.le_induction with
  | base => exact fun S K hK col size => one_colour c S K hK col size
  | succ n hn ih =>
    intro S K hK col size
    -- one of the points and its lines
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by have := T_ge (n + 1); omega)
    have lines : (n + 1) * (T n - 1) < (S.erase x).card := by
      rw [card_erase_of_mem hx]
      change (n + 1) * (T n - 1) + 2 ≤ S.card at size
      omega
    -- at least `T n` lines are green
    obtain ⟨green, hg, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S.erase x) (t := K) (f := c x) (n := T n - 1)
      (fun y hy => col x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)
      (by rw [hK]; exact lines)
    let A := (S.erase x).filter (fun y => c x y = green)
    have inS : ∀ y ∈ A, y ∈ S ∧ x ≠ y ∧ c x y = green := fun y hy =>
      ⟨mem_of_mem_erase (mem_filter.mp hy).1, (ne_of_mem_erase (mem_filter.mp hy).1).symm,
        (mem_filter.mp hy).2⟩
    by_cases h : ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ c y z = green
    · obtain ⟨y, hy, z, hz, yz, e⟩ := h
      obtain ⟨sy, xy, ey⟩ := inS y hy
      obtain ⟨sz, xz, ez⟩ := inS z hz
      exact ⟨x, hx, y, sy, z, sz, xy, xz, yz, ey.trans ez.symm, ey.trans e.symm⟩
    · push Not at h
      obtain ⟨y, hy, z, hz, w, hw, rest⟩ := ih A (K.erase green)
        (by rw [card_erase_of_mem hg, hK]; rfl)
        (fun y hy z hz yz => mem_erase.mpr ⟨h y hy z hz yz, col y (inS y hy).1 z (inS z hz).1 yz⟩)
        (by have : T n - 1 < A.card := many; omega)
      exact ⟨y, (inS y hy).1, z, (inS z hz).1, w, (inS w hw).1, rest⟩

/-- comb.disorder.many-colours.proof. The numbers `T_c`, and the triangle of one colour for every
number `c ≥ 1` of colours and every set with `T_c` points. -/
theorem manyColours :
    (T 1 = 3 ∧ (∀ c, 2 ≤ c → T c = c * (T (c - 1) - 1) + 2) ∧ T 2 = 6 ∧ T 3 = 17 ∧ T 4 = 66) ∧
    ∀ c : ℕ, 1 ≤ c → ∀ (V : Type) (S : Finset V), S.card = T c →
      ∀ f : V → V → Fin c, (∀ x y, f x y = f y x) →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f x y = f x z ∧ f x y = f y z := by
  classical
  refine ⟨⟨rfl, T_rec, rfl, rfl, rfl⟩, fun c hc V S size f _ => ?_⟩
  exact triangle c hc f S univ (by simp) (fun _ _ _ _ _ => mem_univ _) size.ge

/-- In an ordered set the colours can be given for the pairs `i < j` only, and the triangle can be
written in increasing order. -/
lemma sorted {V : Type*} [LinearOrder V] [Fintype C] (n : ℕ)
    (hC : Fintype.card C ≤ n) (c : V → V → C) (S : Finset V) (size : T n ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ c i j = c j k ∧ c i j = c i k := by
  let d : V → V → C := fun x y => c (min x y) (max x y)
  have two : 2 ≤ S.card := (T_ge n).trans size
  obtain ⟨p, -, q, -, -⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have pos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨c p q⟩
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz, e, f⟩ := triangle (Fintype.card C) pos d
    S univ card_univ
    (fun _ _ _ _ _ => mem_univ _) ((T_mono hC).trans size)
  have lt {a b : V} (h : a < b) : d a b = c a b := by simp [d, h.le]
  have gt {a b : V} (h : a < b) : d b a = c a b := by simp [d, h.le]
  rcases lt_or_gt_of_ne xy with h | h <;> rcases lt_or_gt_of_ne xz with h' | h' <;>
    rcases lt_or_gt_of_ne yz with h'' | h'' <;>
    simp only [lt, gt, h, h', h''] at e f
  · exact ⟨x, hx, y, hy, z, hz, h, h'', f, e⟩
  · exact ⟨x, hx, z, hz, y, hy, h', h'', e.symm.trans f, e.symm⟩
  · exact (lt_asymm (h.trans h'') h').elim
  · exact ⟨z, hz, x, hx, y, hy, h', h, e.symm, e.symm.trans f⟩
  · exact ⟨y, hy, x, hx, z, hz, h, h', e, f⟩
  · exact (lt_asymm (h'.trans h'') h).elim
  · exact ⟨y, hy, z, hz, x, hx, h'', h', f.symm.trans e, f.symm⟩
  · exact ⟨z, hz, y, hy, x, hx, h'', h, f.symm, f.symm.trans e⟩

/-- comb.ramsey.schur.proof-with-a-number. The numbers `1, …, T_c - 1` are enough for `c` colours.
The marks of the ruler are `0, …, T_c - 1`, and a pair `i < j` has the colour of `j - i`.
The values of `f` outside `1, …, T_c - 1` are not used. -/
theorem schur :
    (∀ c : ℕ, 1 ≤ c → ∀ f : ℕ → Fin c, ∃ x y z : ℕ,
      1 ≤ x ∧ x ≤ T c - 1 ∧ 1 ≤ y ∧ y ≤ T c - 1 ∧ 1 ≤ z ∧ z ≤ T c - 1 ∧
      x + y = z ∧ f x = f y ∧ f x = f z) ∧
    T 1 = 3 ∧ (∀ c, 2 ≤ c → T c = c * (T (c - 1) - 1) + 2) ∧
    T 1 - 1 = 2 ∧ T 2 - 1 = 5 ∧ T 3 - 1 = 16 := by
  refine ⟨fun c hc f => ?_, rfl, T_rec, rfl, rfl, rfl⟩
  obtain ⟨i, hi, j, hj, k, hk, ij, jk, e, e'⟩ := sorted c (by simp) (fun i j => f (j - i))
    (range (T c)) (by simp)
  have := mem_range.mp hk
  exact ⟨j - i, k - j, k - i, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, e, e'⟩

end Arche.Lessons.Next.N7Ramsey.Colours
