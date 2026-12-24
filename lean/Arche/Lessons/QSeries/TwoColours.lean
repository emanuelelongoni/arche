import Mathlib
import Arche.Lessons.QSeries.Cube

namespace Arche.Lessons.QSeries.TwoColours
open PowerSeries Finset Shared
open Arche.Lessons.Partitions.Recursion (E P p)
noncomputable section

/-- A partition of `n` with coloured parts: a multiset of pairs of a positive part and a colour
(`true` for red, `false` for blue), so the order of the parts does not matter. -/
def Coloured (n : ℕ) : Type :=
  {s : Multiset (ℕ × Bool) // (∀ c ∈ s, 0 < c.1) ∧ (s.map Prod.fst).sum = n}

/-- The parts of one colour. -/
def side (b : Bool) (s : Multiset (ℕ × Bool)) : Multiset ℕ :=
  (s.filter fun c => c.2 = b).map Prod.fst

/-- Give all parts the colour `b`. -/
def paint (b : Bool) (t : Multiset ℕ) : Multiset (ℕ × Bool) := t.map fun k => (k, b)

lemma side_paint (b : Bool) (t : Multiset ℕ) : side b (paint b t) = t := by
  simp [side, paint, Multiset.filter_map]

lemma side_paint_ne {b c : Bool} (h : c ≠ b) (t : Multiset ℕ) : side b (paint c t) = 0 := by
  simp [side, paint, Multiset.filter_map, h]

lemma side_add (b : Bool) (s t : Multiset (ℕ × Bool)) : side b (s+t) = side b s + side b t := by
  simp [side]

lemma paint_side (s : Multiset (ℕ × Bool)) : paint true (side true s) + paint false (side false s) = s := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons c s ih =>
    obtain ⟨k, b⟩ := c
    conv_rhs => rw [← ih]
    cases b <;> simp [side, paint]

/-- Pairs of partitions of `i` and `j` with `i + j = n`. -/
abbrev Pairs (n : ℕ) :=
  Σ x : {x : ℕ × ℕ // x ∈ antidiagonal n}, Nat.Partition x.val.1 × Nat.Partition x.val.2

/-- Paint the first partition red and the second one blue. -/
def colour (n : ℕ) (x : Pairs n) : Coloured n :=
  ⟨paint true x.2.1.parts + paint false x.2.2.parts, by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp h
      exact x.2.1.parts_pos hk
    · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp h
      exact x.2.2.parts_pos hk, by
    have := HasAntidiagonal.mem_antidiagonal.mp x.1.property
    simpa [paint, Function.comp_def, x.2.1.parts_sum, x.2.2.parts_sum] using this⟩

lemma side_true (s t : Multiset ℕ) : side true (paint true s + paint false t) = s := by
  rw [side_add, side_paint, side_paint_ne (by decide), add_zero]

lemma side_false (s t : Multiset ℕ) : side false (paint true s + paint false t) = t := by
  rw [side_add, side_paint, side_paint_ne (by decide), zero_add]

/-- A partition in two colours is a pair of partitions. -/
lemma colour_bijective (n : ℕ) : Function.Bijective (colour n) := by
  constructor
  · rintro ⟨⟨⟨i, j⟩, h⟩, ⟨b, hb, hi⟩, ⟨c, hc, hj⟩⟩ ⟨⟨⟨i', j'⟩, h'⟩, ⟨b', hb', hi'⟩, ⟨c', hc', hj'⟩⟩ e
    have e := congrArg Subtype.val e
    simp only [colour] at e
    have r := congrArg (side true) e
    have t := congrArg (side false) e
    rw [side_true, side_true] at r
    rw [side_false, side_false] at t
    dsimp only at hi hj hi' hj'
    subst r t hi hj hi' hj'
    rfl
  · intro s
    have pos (b : Bool) {i : ℕ} (hi : i ∈ side b s.val) : 0 < i := by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hi
      exact s.property.1 c (Multiset.mem_filter.mp hc).1
    refine ⟨⟨⟨((side true s.val).sum, (side false s.val).sum), ?_⟩,
      ⟨side true s.val, pos true, rfl⟩, ⟨side false s.val, pos false, rfl⟩⟩,
      Subtype.ext (paint_side s.val)⟩
    rw [HasAntidiagonal.mem_antidiagonal]
    have := congrArg (fun t => (t.map Prod.fst).sum) (paint_side s.val)
    simpa [paint, Function.comp_def, s.property.2] using this

def pairs (n : ℕ) : Pairs n ≃ Coloured n := Equiv.ofBijective _ (colour_bijective n)

/-- The number of the partitions of `n` in two colours. -/
def a (n : ℕ) : ℕ := Nat.card (Coloured n)

lemma a_eq (n : ℕ) : a n = ∑ x ∈ antidiagonal n,
    Fintype.card (Nat.Partition x.1) * Fintype.card (Nat.Partition x.2) := by
  rw [a, Nat.card_congr (pairs n).symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  exact sum_coe_sort (antidiagonal n) fun x =>
    Fintype.card (Nat.Partition x.1) * Fintype.card (Nat.Partition x.2)

/-- The generating function is `E^(-2)`, the square of `P = 1/E`. -/
lemma generating (n : ℕ) : (a n : ℤ) = coeff n (P^2) := by
  rw [a_eq, sq, coeff_mul]
  push_cast
  simp [P, p]

/-- The partitions of 2 are `2` and `1+1`. -/
lemma of_two : Fintype.card (Nat.Partition 2) = 2 := by
  have h : (univ : Finset (Nat.Partition 2)) = {⟨{2}, by simp, by simp⟩, ⟨{1,1}, by simp, by simp⟩} := by
    ext q
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases t : 2 ∈ q.parts
    · left
      obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem t
      have s := q.parts_sum
      rw [hm, Multiset.sum_cons] at s
      have z : m = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
        have := q.parts_pos (hm ▸ Multiset.mem_cons_of_mem hx)
        have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
        omega
      exact Nat.Partition.ext (by rw [hm, z]; rfl)
    · right
      have o : ∀ x ∈ q.parts, x = 1 := fun x hx => by
        have := q.parts_pos hx
        have := q.le_of_mem_parts hx
        have : x ≠ 2 := fun e => t (e ▸ hx)
        omega
      have r := Multiset.eq_replicate_card.mpr o
      have s := q.parts_sum
      rw [r, Multiset.sum_replicate, smul_eq_mul, mul_one] at s
      exact Nat.Partition.ext (by rw [r, s]; rfl)
  rw [← card_univ, h, card_pair]
  intro e
  have := congrArg (fun q => Multiset.card q.parts) e
  simp at this

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `E^(-2) = E^3 E^(-5)` modulo 5, and `E^(-5)` is a series in `q^5`. -/
lemma factored : red 5 (P^2) =
    red 5 (E^3) * expand 5 (Fact.out : (5:ℕ).Prime).ne_zero (red 5 P) := by
  have i : red 5 P * red 5 E = 1 := by
    rw [← map_mul, Arche.Lessons.Partitions.Recursion.inverse, map_one]
  have h := P_eq 5
  rw [map_pow, map_pow]
  linear_combination (red 5 P) * h +
    red 5 E^3 * expand 5 (Fact.out : (5:ℕ).Prime).ne_zero (red 5 P) * i

/-- Step 1. If the coefficients of `E^3` in the class of `n` modulo 5 are divisible by 5, so is
`a(n)`. -/
theorem reduction (n : ℕ) (h : ∀ i, i % 5 = n % 5 → (5:ℤ) ∣ coeff i (E^3)) : 5 ∣ a n := by
  have g : coeff n (red 5 (P^2)) = 0 := by
    rw [factored]
    exact same_class _ _ _ n fun i hi => (red_zero 5 _ _).mpr (h i hi)
  have := (red_zero 5 _ _).mp g
  rw [← generating] at this
  exact Int.natCast_dvd_natCast.mp this

/-- Step 2. The classes 2 and 4 contain no triangular number, and the class 3 contains
`s(s+1)/2` only for `s ≡ 2`, where `2s+1` is divisible by 5. -/
theorem triangular_classes (i : ℕ) (h : i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4) :
    (5:ℤ) ∣ coeff i (E^3) := by
  by_cases t : ∃ s : ℕ, s*(s+1)/2 = i
  · obtain ⟨s, rfl⟩ := t
    rw [Cube.at_triangle]
    apply Dvd.dvd.mul_left
    have two : s % 5 = 2 := by
      have e := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self s))
      have m : s*(s+1) % 5 = (s%5)*(s%5+1) % 5 := by simp [Nat.mul_mod, Nat.add_mod]
      have b : s % 5 < 5 := Nat.mod_lt _ (by decide)
      generalize s*(s+1)/2 = c at *
      generalize s*(s+1) = f at *
      generalize s % 5 = r at *
      interval_cases r <;> omega
    omega
  · rw [Cube.off_triangles i (by simpa using t)]
    exact dvd_zero _

/-- x.nt.q-series.two-colours.solution. The three congruences for the partitions in two colours,
the generating function `∑ a(n) q^n · E^2 = 1`, and the example `a(2) = 5`. -/
theorem two_colours :
    (∀ n, 5 ∣ a (5*n+2) ∧ 5 ∣ a (5*n+3) ∧ 5 ∣ a (5*n+4)) ∧
    (PowerSeries.mk fun n => (a n : ℤ)) * E^2 = 1 ∧ (∀ n, Finite (Coloured n)) ∧ a 2 = 5 := by
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, ?_, fun n => Finite.of_equiv _ (pairs n), ?_⟩
  · exact reduction _ fun i hi => triangular_classes i (by omega)
  · exact reduction _ fun i hi => triangular_classes i (by omega)
  · exact reduction _ fun i hi => triangular_classes i (by omega)
  · have : (PowerSeries.mk fun n => (a n : ℤ)) = P^2 := by ext n; simp [generating]
    rw [this, ← mul_pow, Arche.Lessons.Partitions.Recursion.inverse, one_pow]
  · rw [a_eq, show antidiagonal 2 = {(0,2), (1,1), (2,0)} from rfl]
    simp [of_two]

end
end Arche.Lessons.QSeries.TwoColours
