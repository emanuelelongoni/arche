import Arche.Lessons.Next.N12Walks.LastZero

/-!
# The tosses that belong to Ann

Ann's tosses are counted along the path of independent fair tosses. This file has the first two
steps of `x.prob.walks.time-ahead.solution`: the chance that she has all tosses, and the sum over
the time of the first tie. The law is in `TimeAhead.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Ahead
open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Shared AtHome Avoid LastZero

/-- The number of the first `m` tosses that belong to Ann: her account is not negative before the
toss and not negative after it. -/
def ann (m : ℕ) (x : ℕ → Bool) : ℕ := #{t ∈ range m | 0 ≤ pos x t ∧ 0 ≤ pos x (t + 1)}

lemma ann_le (m : ℕ) (x : ℕ → Bool) : ann m x ≤ m := by
  simpa [ann] using card_filter_le (range m) fun t => 0 ≤ pos x t ∧ 0 ≤ pos x (t + 1)

lemma ann_upto (m c : ℕ) : Upto m {x | ann m x = c} :=
  upto_pos fun x y h i => by
    rw [Set.mem_ofPred_eq, ← i, ann, ann]
    congr 1
    refine filter_congr fun t ht => ?_
    have := mem_range.1 ht
    rw [h t (by omega), h (t + 1) (by omega)]

/-- All tosses belong to Ann exactly if her account is never negative. -/
lemma ann_all (m : ℕ) (x : ℕ → Bool) : ann m x = m ↔ ∀ t ≤ m, 0 ≤ pos x t := by
  have k : ann m x = m ↔ ∀ t ∈ range m, 0 ≤ pos x t ∧ 0 ≤ pos x (t + 1) := by
    rw [ann, ← card_filter_eq_iff, card_range]
  rw [k]
  constructor
  · intro u t ht
    cases t with
    | zero => simp
    | succ t => exact (u t (mem_range.2 (by omega))).2
  · intro u t ht
    have := mem_range.1 ht
    exact ⟨u t (by omega), u (t + 1) (by omega)⟩

/-- A toss belongs to Bob exactly if the account is at most `0` before it and after it. So the
exchange of heads and tails exchanges Ann and Bob. -/
lemma ann_swap (m : ℕ) (x : ℕ → Bool) : ann m x + ann m (swap x) = m := by
  refine Eq.trans ?_ ((card_filter_add_card_filter_not (s := range m)
    fun t => 0 ≤ pos x t ∧ 0 ≤ pos x (t + 1)).trans (card_range m))
  rw [ann, ann]
  congr 2
  refine filter_congr fun t _ => ?_
  rw [pos_swap, pos_swap, pos_succ]
  split <;> omega

/-- After a tie a new game begins. -/
lemma ann_add {m : ℕ} {x : ℕ → Bool} (h : pos x m = 0) (r : ℕ) :
    ann (m + r) x = ann m x + ann r (later m x) := by
  simp only [ann, card_filter, sum_range_add, add_assoc, pos_add x m, h, zero_add]

/-- The number of Ann's tosses is even: two tosses with the numbers `2i + 1` and `2i + 2` belong to
the same person, since the account between them is not `0`. -/
lemma ann_even (n : ℕ) (x : ℕ → Bool) : Even (ann (2 * n) x) := by
  induction n with
  | zero => simp [ann]
  | succ n ih =>
    have odd : pos x (2 * n + 1) ≠ 0 := fun k => by
      have := even_of_home k; rw [Nat.even_iff] at this; omega
    have p := pos_succ x (2 * n)
    have q := pos_succ x (2 * n + 1)
    have same : (0 ≤ pos x (2 * n) ∧ 0 ≤ pos x (2 * n + 1)) ↔
        0 ≤ pos x (2 * n + 1) ∧ 0 ≤ pos x (2 * n + 1 + 1) := by
      split at p <;> split at q <;> omega
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [ann, card_filter, sum_range_succ] at ih ⊢
    simp only [same, add_assoc]
    exact ih.add ⟨_, rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-! ## Step 1 -/

/-- If the walk goes up first and does not come back, it stays above `0`. -/
lemma keep {x : ℕ → Bool} {l : ℕ} (h : ∀ t, 1 ≤ t → t ≤ l → pos x t ≠ 0) (h1 : 0 < pos x 1) :
    ∀ t, 1 ≤ t → t ≤ l → 0 < pos x t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h1
  | succ t ht ih =>
    intro hl
    have a := ih (by omega)
    have b := h (t + 1) (by omega) hl
    rw [pos_succ] at b ⊢
    split at b <;> rename_i c <;> simp only [c] at b ⊢ <;> simp at b ⊢ <;> omega

lemma one_ne (x : ℕ → Bool) : pos x 1 = 1 ∨ pos x 1 = -1 := by
  rw [pos_one]; split <;> simp

/-- The account is positive after each of the tosses `1, …, 2n`. -/
def above (n : ℕ) : Set (ℕ → Bool) := {x | ∀ t, 1 ≤ t → t ≤ 2 * n → 0 < pos x t}

lemma above_upto (n : ℕ) : Upto (2 * n) (above n) :=
  upto_pos fun _ _ h u t h1 h2 => h t h2 ▸ u t h1 h2

/-- By symmetry this has half the chance of not coming back. -/
lemma above_half (h : FairTosses μ X) {n : ℕ} (hn : 1 ≤ n) :
    μ.real (ev X (above n)) = 1 / 2 * a n := by
  have sw : Upto (2 * n) {x | swap x ∈ above n} :=
    upto_pos fun x y e u t h1 h2 => by
      have := u t h1 h2
      rw [pos_swap] at this ⊢
      rwa [← e t h2]
  have k := two_cases h (E := away n) (above_upto n) sw (fun x => ?_) fun x u v => ?_
  · rw [away_chance h, symmetric h (above_upto n)] at k
    linarith
  · constructor
    · intro u
      rcases one_ne x with c | c
      · exact Or.inl (keep u (by omega))
      · refine Or.inr (keep (fun t h1 h2 => ?_) (by rw [pos_swap]; omega))
        rw [pos_swap]; exact neg_ne_zero.2 (u t h1 h2)
    · rintro (u | u) t h1 h2
      · exact (u t h1 h2).ne'
      · have := u t h1 h2; rw [pos_swap] at this; omega
  · have p := u 1 le_rfl (by omega)
    have q := v 1 le_rfl (by omega)
    rw [pos_swap] at q; omega

/-- Put a head in front of a sequence with `S_t ≥ 0` for all `t ≤ 2n`: this gives the sequences
that are positive after each of the tosses `1, …, 2n`, since at the time `2n` a positive account is
at least `2`. -/
lemma front {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Bool) :
    x ∈ above n ↔ x 0 = true ∧ later 1 x ∈ {x | ann (2 * n) x = 2 * n} := by
  refine Iff.trans ?_ (and_congr_right fun _ => (ann_all (2 * n) (later 1 x)).symm)
  constructor
  · intro u
    have c : x 0 = true := by
      have := u 1 le_rfl (by omega)
      rw [pos_one] at this
      by_contra k; simp [k] at this
    refine ⟨c, fun t ht => ?_⟩
    have e := pos_add x 1 t
    rw [pos_one, c, add_comm 1 t] at e
    simp only [ite_true] at e
    rcases ht.lt_or_eq with l | rfl
    · have := u (t + 1) (by omega) (by omega); omega
    · have p := u (2 * n) (by omega) le_rfl
      obtain ⟨i, hi⟩ := pos_parity x (2 * n)
      rw [pos_succ] at e
      split at e <;> push_cast at hi <;> omega
  · rintro ⟨c, u⟩ t h1 h2
    have e := pos_add x 1 (t - 1)
    rw [pos_one, c, show 1 + (t - 1) = t by omega] at e
    simp only [ite_true] at e
    have := u (t - 1) (by omega)
    omega

/-- Part (a). -/
lemma all_ann (h : FairTosses μ X) (n : ℕ) : μ.real (ev X {x | ann (2 * n) x = 2 * n}) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ev, ann]
  have k := step h true (ann_upto (2 * n) (2 * n))
  rw [← show above n = {x | x 0 = true ∧ later 1 x ∈ {x | ann (2 * n) x = 2 * n}} from
    Set.ext (front hn), above_half h hn] at k
  linarith

/-! ## Step 2 -/

lemma upto_cut {m n : ℕ} {A B : Set (ℕ → Bool)} (hA : Upto m A) (hB : Upto n B) :
    Upto (m + n) {x | x ∈ A ∧ later m x ∈ B} := fun x y e =>
  and_congr (hA x y fun i hi => e i (by omega)) (hB _ _ fun i hi => e (m + i) (by omega))

/-- If there is a tie, there is a first one. -/
lemma first_tie {x : ℕ → Bool} {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * n) (h : pos x t = 0) :
    ∃ j ∈ Icc 1 n, x ∈ first (2 * j) := by
  classical
  have ex : ∃ s, 1 ≤ s ∧ pos x s = 0 := ⟨t, h1, h⟩
  have p := Nat.find_spec ex
  have q := Nat.find_min' ex ⟨h1, h⟩
  obtain ⟨j, hj⟩ := even_of_home p.2
  refine ⟨j, mem_Icc.2 (by omega), ?_⟩
  rw [show 2 * j = Nat.find ex by omega]
  exact ⟨p.2, fun s h1 h2 k => Nat.find_min ex h2 ⟨h1, k⟩⟩

lemma first_unique {x : ℕ → Bool} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (u : x ∈ first k)
    (v : x ∈ first l) : k = l := by
  rcases lt_trichotomy k l with c | c | c
  exacts [(v.2 k hk c u.1).elim, c, (u.2 l hl c v.1).elim]

/-- Part (b). -/
lemma renewal (h : FairTosses μ X) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Icc 1 m, μ.real (ev X (first (2 * j))) * a (m - j) = a m := by
  rw [← home h m]
  refine Eq.symm ((cases_sum h (m := 2 * m) (E := {x | pos x (2 * m) = 0}) (Icc 1 m)
    (fun j => {x | x ∈ first (2 * j) ∧ later (2 * j) x ∈ {x | pos x (2 * (m - j)) = 0}})
    ?_ ?_ ?_).trans ?_)
  · intro j hj
    have := mem_Icc.1 hj
    exact (upto_cut (first_upto _) (home_upto _)).mono (by omega)
  · intro x
    have e (j) (hj : j ∈ Icc 1 m) (u : x ∈ first (2 * j)) :
        pos x (2 * m) = pos (later (2 * j) x) (2 * (m - j)) := by
      have := mem_Icc.1 hj
      rw [show 2 * m = 2 * j + 2 * (m - j) by omega, pos_add, u.1, zero_add]
    constructor
    · intro u
      obtain ⟨j, hj, v⟩ := first_tie (by omega) le_rfl u
      exact ⟨j, hj, v, (e j hj v).symm.trans u⟩
    · rintro ⟨j, hj, v, w⟩
      exact (e j hj v).trans w
  · intro i hi j hj x u v
    have := first_unique (by simp at hi; omega) (by simp at hj; omega) u.1 v.1
    omega
  · refine sum_congr rfl fun j _ => ?_
    rw [cut h (first_upto _) (home_upto _), ← home h (m - j)]
    rfl

end Arche.Lessons.Next.N12Walks.Ahead
