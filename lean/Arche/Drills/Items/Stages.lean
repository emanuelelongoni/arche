import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

set_option autoImplicit false

open Set

namespace Arche.Drills.Items.Stages

/-!
Certificates for the drills of `library/drills/dev.top.net.recover.stages.yaml`.
-/

/-! ### Is there always a later one? -/

/-- Every element is `≤` itself, and from `i ≤ j` and `j ≤ k` follows `i ≤ k`. -/
def IsOrder {I : Type*} (r : I → I → Prop) : Prop :=
  (∀ i, r i i) ∧ ∀ i j k, r i j → r j k → r i k

/-- For any two elements `i` and `j` there is a `k` with `i ≤ k` and `j ≤ k`. -/
def IsDirectedRel {I : Type*} (r : I → I → Prop) : Prop := ∀ i j, ∃ k, r i k ∧ r j k

/-- The subsets of `{1, 2, 3}` with at most two elements. -/
abbrev AtMostTwo : Type := {F : Finset ℕ // F ⊆ {1, 2, 3} ∧ F.card ≤ 2}

/-- The drill `which-are-directed`. All five sets are not empty, and all five relations have the two
properties that the question asks for. The first, the second and the fifth are directed, by the
union, the product and the smaller number. In the third nothing contains `{1, 2}` and `{2, 3}`, and
in the fourth no number divides `2` and `3`. -/
theorem which_are_directed :
    -- the finite sets of real numbers with inclusion
    (IsOrder (fun F G : Finset ℝ => F ⊆ G) ∧ IsDirectedRel (fun F G : Finset ℝ => F ⊆ G)) ∧
    -- `1, 2, 3, ...`, where `m ≤ n` means that `m` divides `n`
    (IsOrder (fun m n : ℕ+ => (m : ℕ) ∣ n) ∧ IsDirectedRel (fun m n : ℕ+ => (m : ℕ) ∣ n) ∧
      ∀ m n : ℕ+, (m : ℕ) ∣ (m * n : ℕ+) ∧ (n : ℕ) ∣ (m * n : ℕ+)) ∧
    -- the subsets of `{1, 2, 3}` with at most two elements
    (IsOrder (fun F G : AtMostTwo => F.1 ⊆ G.1) ∧
      ¬ IsDirectedRel (fun F G : AtMostTwo => F.1 ⊆ G.1) ∧
      ¬ ∃ K : AtMostTwo, {1, 2} ⊆ K.1 ∧ {2, 3} ⊆ K.1) ∧
    -- `2, 3, 4, ...`, where `m ≤ n` means that `n` divides `m`
    (IsOrder (fun m n : {n : ℕ // 2 ≤ n} => n.1 ∣ m.1) ∧
      ¬ IsDirectedRel (fun m n : {n : ℕ // 2 ≤ n} => n.1 ∣ m.1) ∧
      ¬ ∃ k : ℕ, 2 ≤ k ∧ k ∣ 2 ∧ k ∣ 3) ∧
    -- the positive real numbers, where `r ≤ s` means that `s` is not larger than `r`
    (IsOrder (fun r s : {r : ℝ // 0 < r} => ¬ s.1 > r.1) ∧
      IsDirectedRel (fun r s : {r : ℝ // 0 < r} => ¬ s.1 > r.1) ∧
      ∀ r s : ℝ, 0 < r → 0 < s → 0 < min r s ∧ ¬ min r s > r ∧ ¬ min r s > s) ∧
    -- none of the five sets is empty
    (Nonempty (Finset ℝ) ∧ Nonempty ℕ+ ∧ Nonempty AtMostTwo ∧ Nonempty {n : ℕ // 2 ≤ n} ∧
      Nonempty {r : ℝ // 0 < r}) := by
  classical
  have three : ¬ ∃ K : AtMostTwo, {1, 2} ⊆ K.1 ∧ {2, 3} ⊆ K.1 := by
    rintro ⟨⟨K, _, hK⟩, h1, h2⟩
    have : ({1, 2, 3} : Finset ℕ) ⊆ K := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h1 (by simp)
      · exact h1 (by simp)
      · exact h2 (by simp)
    exact absurd ((Finset.card_le_card this).trans hK) (by decide)
  have four : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ∣ 2 ∧ k ∣ 3 := by
    rintro ⟨k, h, h2, h3⟩
    have := (Nat.dvd_sub h3 h2 : k ∣ 1)
    have := Nat.le_of_dvd one_pos this
    omega
  refine ⟨⟨⟨fun F => Finset.Subset.refl F, fun _ _ _ => Finset.Subset.trans⟩,
      fun F G => ⟨F ∪ G, Finset.subset_union_left, Finset.subset_union_right⟩⟩,
    ⟨⟨fun _ => dvd_rfl, fun _ _ _ => dvd_trans⟩,
      fun m n => ⟨m * n, Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩,
      fun m n => ⟨Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩⟩,
    ⟨⟨fun F => Finset.Subset.refl F.1, fun _ _ _ => Finset.Subset.trans⟩, fun h => ?_, three⟩,
    ⟨⟨fun _ => dvd_rfl, fun _ _ _ h k => dvd_trans k h⟩, fun h => ?_, four⟩,
    ⟨⟨fun _ => lt_irrefl _, fun _ _ _ h k => not_lt.2 ((not_lt.1 k).trans (not_lt.1 h))⟩,
      fun r s => ⟨⟨min r.1 s.1, lt_min r.2 s.2⟩, not_lt.2 (min_le_left _ _),
        not_lt.2 (min_le_right _ _)⟩,
      fun r s hr hs => ⟨lt_min hr hs, not_lt.2 (min_le_left _ _), not_lt.2 (min_le_right _ _)⟩⟩,
    ⟨⟨∅⟩, ⟨1⟩, ⟨⟨∅, by simp⟩⟩, ⟨⟨2, le_rfl⟩⟩, ⟨⟨1, one_pos⟩⟩⟩⟩
  · exact three (h ⟨{1, 2}, by decide⟩ ⟨{2, 3}, by decide⟩)
  · obtain ⟨k, h2, h3⟩ := h ⟨2, le_rfl⟩ ⟨3, by norm_num⟩
    exact four ⟨k.1, k.2, h2, h3⟩

/-! ### Two numbers at once -/

/-- The family `x` converges to `c`: for each `ε > 0` there is a stage `(m, n)` such that at all
stages `(m', n')` with `m' ≥ m` and `n' ≥ n` the value differs from `c` by less than `ε`. -/
def Tends (x : ℕ+ → ℕ+ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ m n : ℕ+, ∀ m' n', m ≤ m' → n ≤ n' → |x m' n' - c| < ε

/-- The drill `nets-on-pairs`: the first, the third and the fourth family converge, all to 0. The
second converges to no number, since after every stage it has the values `1/2` and `1/4`. -/
theorem nets_on_pairs :
    Tends (fun m n => 1 / (m : ℝ) + 1 / n) 0 ∧
    (¬ ∃ c, Tends (fun m n => (m : ℝ) / (m + n)) c) ∧
    Tends (fun m _ => 1 / (m : ℝ)) 0 ∧
    Tends (fun m n => (-1) ^ (m : ℕ) / (n : ℝ)) 0 ∧
    -- the bounds of the explanation
    (∀ k m n : ℕ+, k ≤ m → k ≤ n → 1 / (m : ℝ) + 1 / n ≤ 2 / k) ∧
    (∀ k m : ℕ+, k ≤ m → 1 / (m : ℝ) ≤ 1 / k) ∧
    (∀ m n : ℕ+, |(-1) ^ (m : ℕ) / (n : ℝ)| = 1 / n) ∧
    (∀ k : ℕ+, (k : ℝ) / (k + k) = 1 / 2 ∧ (k : ℝ) / (k + (3 * k : ℕ+)) = 1 / 4) ∧
    ∀ m n : ℕ+, ∃ k : ℕ+, m ≤ k ∧ n ≤ k ∧ n ≤ 3 * k := by
  have pos (n : ℕ+) : (0 : ℝ) < n := by exact_mod_cast n.pos
  have inv (k m : ℕ+) (h : k ≤ m) : 1 / (m : ℝ) ≤ 1 / k :=
    one_div_le_one_div_of_le (pos k) (by exact_mod_cast h)
  have sum (k m n : ℕ+) (h : k ≤ m) (h' : k ≤ n) : 1 / (m : ℝ) + 1 / n ≤ 2 / k := by
    have : (2 : ℝ) / k = 1 / k + 1 / k := by ring
    linarith [inv k m h, inv k n h']
  have sgn (m n : ℕ+) : |(-1) ^ (m : ℕ) / (n : ℝ)| = 1 / n := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (pos n)]
  have small (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ+, 1 / (k : ℝ) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨⟨n + 1, n.succ_pos⟩, by simpa using hn⟩
  have vals (k : ℕ+) : (k : ℝ) / (k + k) = 1 / 2 ∧ (k : ℝ) / (k + (3 * k : ℕ+)) = 1 / 4 := by
    have := pos k
    constructor
    · field_simp
      norm_num
    · push_cast
      field_simp
      norm_num
  have late (m n : ℕ+) : ∃ k : ℕ+, m ≤ k ∧ n ≤ k ∧ n ≤ 3 * k := by
    refine ⟨max m n, le_max_left _ _, le_max_right _ _, (le_max_right m n).trans ?_⟩
    change ((max m n : ℕ+) : ℕ) ≤ 3 * ((max m n : ℕ+) : ℕ)
    omega
  refine ⟨fun ε hε => ?_, ?_, fun ε hε => ?_, fun ε hε => ?_, sum, inv, sgn, vals, late⟩
  · obtain ⟨k, hk⟩ := small (ε / 2) (by linarith)
    refine ⟨k, k, fun m n hm hn => ?_⟩
    have h1 : 0 < 1 / (m : ℝ) + 1 / n := by have := pos m; have := pos n; positivity
    have h2 := inv k m hm
    have h3 := inv k n hn
    rw [sub_zero, abs_of_pos h1]
    linarith
  · rintro ⟨c, hc⟩
    obtain ⟨m, n, h⟩ := hc (1 / 8) (by norm_num)
    obtain ⟨k, h1, h2, h3⟩ := late m n
    have a := h k k h1 h2
    have b := h k (3 * k) h1 h3
    simp only [(vals k).1, (vals k).2] at a b
    linarith [(abs_lt.1 a).2, (abs_lt.1 b).1]
  · obtain ⟨k, hk⟩ := small ε hε
    refine ⟨k, 1, fun m _ hm _ => ?_⟩
    have := pos m
    rw [sub_zero, abs_of_pos (by positivity)]
    exact (inv k m hm).trans_lt hk
  · obtain ⟨k, hk⟩ := small ε hε
    refine ⟨1, k, fun m n _ hn => ?_⟩
    rw [sub_zero, sgn]
    exact (inv k n hn).trans_lt hk

/-! ### In or not in? -/

/-- The set `S` contains all terms of the sequence `x 1, x 2, ...` from some place on. -/
def Finally {X : Type*} (x : ℕ+ → X) (S : Set X) : Prop := ∃ i, ∀ j ≥ i, x j ∈ S

/-- The sequence `0, 1, 0, 1/2, 0, 1/3, 0, 1/4, ...`: `0` at the odd places and `1/k` at the place
`2 k`. -/
noncomputable def term (n : ℕ+) : ℝ := if (n : ℕ) % 2 = 1 then 0 else 1 / ((n / 2 : ℕ) : ℝ)

theorem term_odd {n : ℕ+} (h : (n : ℕ) % 2 = 1) : term n = 0 := ite_eq_left h

theorem term_even (k : ℕ+) : term (2 * k) = 1 / k := by
  have h : ((2 * k : ℕ+) : ℕ) = 2 * k := rfl
  rw [term, ite_eq_right (by omega), h, Nat.mul_div_cancel_left _ two_pos]

theorem term_cases (n : ℕ+) : ((n : ℕ) % 2 = 1 ∧ term n = 0) ∨ ∃ k : ℕ+, n = 2 * k := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · right
    have := n.pos
    exact ⟨⟨n / 2, by omega⟩, PNat.coe_injective (show (n : ℕ) = 2 * (n / 2) by omega)⟩
  · exact .inl ⟨h, term_odd h⟩

/-- After every place there is an odd place, and an even place. -/
theorem later (i : ℕ+) : i ≤ 2 * i ∧ i ≤ 2 * i + 1 ∧ ((2 * i + 1 : ℕ+) : ℕ) % 2 = 1 := by
  refine ⟨show (i : ℕ) ≤ 2 * i by omega, show (i : ℕ) ≤ 2 * i + 1 by omega, ?_⟩
  change (2 * (i : ℕ) + 1) % 2 = 1
  omega

/-- The drill `sets-in-the-record`: the second and the fourth set contain all terms from some place
on, the others do not. -/
theorem sets_in_the_record :
    (term 1 = 0 ∧ term 2 = 1 ∧ term 3 = 0 ∧ term 4 = 1 / 2 ∧ term 5 = 0 ∧ term 6 = 1 / 3) ∧
    ¬ Finally term {0} ∧
    Finally term ({0} ∪ {x | ∃ n : ℕ+, 5 ≤ n ∧ x = 1 / (n : ℝ)}) ∧
    ¬ Finally term {x | ∃ n : ℕ+, x = 1 / (n : ℝ)} ∧
    Finally term {x | 0 ≤ x ∧ x ≤ 1} ∧
    ¬ Finally term {x | 0 < x ∧ x < 1 / 100} ∧
    -- the explanation: `{0}` misses every second term, and so does the third set; the second set
    -- misses only `1, 1/2, 1/3, 1/4`; the fourth contains all terms; the last misses `0`, which
    -- comes at every second place
    (∀ k : ℕ+, term (2 * k) = 1 / k ∧ term (2 * k) ∉ ({0} : Set ℝ)) ∧
    (∀ n : ℕ+, (n : ℕ) % 2 = 1 → term n = 0) ∧
    (0 : ℝ) ∉ {x : ℝ | ∃ n : ℕ+, x = 1 / (n : ℝ)} ∧
    range term \ ({0} ∪ {x | ∃ n : ℕ+, 5 ≤ n ∧ x = 1 / (n : ℝ)}) = {1, 1 / 2, 1 / 3, 1 / 4} ∧
    (∀ n, term n ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1}) ∧
    (0 : ℝ) ∉ {x : ℝ | 0 < x ∧ x < 1 / 100} := by
  have pos (n : ℕ+) : (0 : ℝ) < n := by exact_mod_cast n.pos
  have ne (k : ℕ+) : term (2 * k) ∉ ({0} : Set ℝ) := by
    rw [term_even]
    exact (one_div_pos.2 (pos k)).ne'
  have no : (0 : ℝ) ∉ {x : ℝ | ∃ n : ℕ+, x = 1 / (n : ℝ)} := fun ⟨n, h⟩ =>
    (one_div_pos.2 (pos n)).ne h
  have all (n) : term n ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1} := by
    rcases term_cases n with ⟨_, h⟩ | ⟨k, rfl⟩
    · rw [h]; exact ⟨le_rfl, zero_le_one⟩
    · rw [term_even]
      exact ⟨(one_div_pos.2 (pos k)).le, (div_le_one (pos k)).2 (by exact_mod_cast k.pos)⟩
  have odd {S : Set ℝ} (h : 0 ∉ S) : ¬ Finally term S := fun ⟨i, hi⟩ =>
    h (term_odd (later i).2.2 ▸ hi _ (later i).2.1)
  refine ⟨⟨term_odd rfl, ?_, term_odd rfl, ?_, term_odd rfl, ?_⟩,
    fun ⟨i, hi⟩ => ne i (hi _ (later i).1), ⟨10, fun n hn => ?_⟩, odd no, ⟨1, fun n _ => all n⟩,
    odd fun h => lt_irrefl _ h.1, fun k => ⟨term_even k, ne k⟩, fun n => term_odd, no, ?_, all,
    fun h => lt_irrefl _ h.1⟩
  · have := term_even 1; norm_num at this; exact this
  · have := term_even 2; norm_num at this; norm_num; exact this
  · have := term_even 3; norm_num at this; norm_num; exact this
  · rcases term_cases n with ⟨_, h⟩ | ⟨k, rfl⟩
    · exact .inl h
    · have h : (10 : ℕ) ≤ 2 * k := hn
      exact .inr ⟨k, show (5 : ℕ) ≤ k by omega, term_even k⟩
  · ext y
    constructor
    · rintro ⟨⟨n, rfl⟩, hn⟩
      rcases term_cases n with ⟨_, h⟩ | ⟨k, rfl⟩
      · exact absurd (.inl h) hn
      · rw [term_even] at hn ⊢
        have : (k : ℕ) < 5 := by
          by_contra h
          exact hn (.inr ⟨k, show (5 : ℕ) ≤ k by omega, rfl⟩)
        have hp := k.pos
        obtain h | h | h | h : (k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 3 ∨ (k : ℕ) = 4 := by omega
        all_goals rw [h]; norm_num
    · intro hy
      obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ+, (k : ℕ) < 5 ∧ y = 1 / (k : ℝ) := by
        rcases hy with rfl | rfl | rfl | rfl
        · exact ⟨1, by decide, by norm_num⟩
        · exact ⟨2, by decide, by norm_num⟩
        · exact ⟨3, by decide, by norm_num⟩
        · exact ⟨4, by decide, by norm_num⟩
      refine ⟨⟨2 * k, term_even k⟩, ?_⟩
      rintro (h | ⟨n, hn, h⟩)
      · exact (one_div_pos.2 (pos k)).ne' h
      · have h1 : (k : ℝ) = n := by simpa using h
        have h2 : (k : ℕ) = n := by exact_mod_cast h1
        have h3 : (5 : ℕ) ≤ n := hn
        omega

theorem coe_twice (i : ℕ+) : ((2 * i : ℕ+) : ℕ) = 2 * i := rfl
theorem coe_twice_one (i : ℕ+) : ((2 * i + 1 : ℕ+) : ℕ) = 2 * i + 1 := rfl

/-- The record of a sequence of numbers among the subsets of `{1, 2, 3}`. -/
def recordIn (x : ℕ+ → ℕ) : Set (Set ℕ) := {S | S ⊆ {1, 2, 3} ∧ Finally x S}

/-- `1, 2, 3, 3, 3, 3, ...` -/
def s₁ (n : ℕ+) : ℕ := if (n : ℕ) = 1 then 1 else if (n : ℕ) = 2 then 2 else 3

/-- `1, 2, 3, 2, 3, 2, 3, ...` -/
def s₂ (n : ℕ+) : ℕ := if (n : ℕ) = 1 then 1 else if (n : ℕ) % 2 = 0 then 2 else 3

/-- `1, 2, 3, 1, 2, 3, 1, 2, 3, ...` -/
def s₃ (n : ℕ+) : ℕ := ((n : ℕ) - 1) % 3 + 1

/-- `2, 1, 3, 1, 3, 1, 3, ...` -/
def s₄ (n : ℕ+) : ℕ := if (n : ℕ) = 1 then 2 else if (n : ℕ) % 2 = 0 then 1 else 3

/-- The value `a` comes again and again without end. -/
def Forever (x : ℕ+ → ℕ) (a : ℕ) : Prop := ∀ i, ∃ j ≥ i, x j = a

/-- A set belongs to the record of a sequence with values in `{1, 2, 3}` exactly if it contains
every number that comes without end. -/
theorem finally_iff {x : ℕ+ → ℕ} (hx : ∀ n, x n ∈ ({1, 2, 3} : Set ℕ)) (S : Set ℕ) :
    Finally x S ↔ ∀ a, Forever x a → a ∈ S := by
  constructor
  · rintro ⟨i, hi⟩ a ha
    obtain ⟨j, hj, rfl⟩ := ha i
    exact hi j hj
  · intro h
    have stop (a : ℕ) : ∃ i, ∀ j ≥ i, x j = a → a ∈ S := by
      by_cases ha : Forever x a
      · exact ⟨1, fun _ _ _ => h a ha⟩
      · unfold Forever at ha
        push Not at ha
        obtain ⟨i, hi⟩ := ha
        exact ⟨i, fun j hj e => absurd e (hi j hj)⟩
    obtain ⟨i, hi⟩ := stop 1
    obtain ⟨j, hj⟩ := stop 2
    obtain ⟨k, hk⟩ := stop 3
    refine ⟨max i (max j k), fun n hn => ?_⟩
    have h1 : i ≤ n := (le_max_left _ _).trans hn
    have h2 : j ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h3 : k ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    rcases hx n with e | e | e
    · rw [e]; exact hi n h1 e
    · rw [e]; exact hj n h2 e
    · rw [e]; exact hk n h3 e

/-- The drill `same-record`: only the third sequence has the record whose only member is
`{1, 2, 3}`. -/
theorem same_record :
    recordIn s₁ ≠ {{1, 2, 3}} ∧ recordIn s₂ ≠ {{1, 2, 3}} ∧ recordIn s₃ = {{1, 2, 3}} ∧
      recordIn s₄ ≠ {{1, 2, 3}} ∧
    -- the reasons
    (∀ x ∈ ({s₁, s₂, s₃, s₄} : Set (ℕ+ → ℕ)), ∀ S : Set ℕ, S ⊆ {1, 2, 3} →
      (S ∈ recordIn x ↔ ∀ a, Forever x a → a ∈ S)) ∧
    (∀ a, Forever s₁ a ↔ a = 3) ∧ {3} ∈ recordIn s₁ ∧
    (∀ a, Forever s₂ a ↔ a = 2 ∨ a = 3) ∧ {2, 3} ∈ recordIn s₂ ∧
    (∀ a, Forever s₃ a ↔ a = 1 ∨ a = 2 ∨ a = 3) ∧
    (∀ a, Forever s₄ a ↔ a = 1 ∨ a = 3) ∧ {1, 3} ∈ recordIn s₄ ∧
    -- the first terms
    (s₁ 1, s₁ 2, s₁ 3, s₁ 4) = (1, 2, 3, 3) ∧ (s₂ 1, s₂ 2, s₂ 3, s₂ 4, s₂ 5) = (1, 2, 3, 2, 3) ∧
    (s₃ 1, s₃ 2, s₃ 3, s₃ 4, s₃ 5) = (1, 2, 3, 1, 2) ∧
    (s₄ 1, s₄ 2, s₄ 3, s₄ 4, s₄ 5) = (2, 1, 3, 1, 3) := by
  have v : ∀ x ∈ ({s₁, s₂, s₃, s₄} : Set (ℕ+ → ℕ)), ∀ n, x n ∈ ({1, 2, 3} : Set ℕ) := by
    rintro x (rfl | rfl | rfl | rfl) n <;>
      simp only [s₁, s₂, s₃, s₄, mem_insert_iff, mem_singleton_iff] <;>
      (try split_ifs) <;> omega
  have f1 (a) : Forever s₁ a ↔ a = 3 := by
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := h 3
      have : (3 : ℕ) ≤ j := hj
      simp only [s₁]
      split_ifs <;> omega
    · rintro rfl i
      refine ⟨i + 2, show (i : ℕ) ≤ i + 2 by omega, ?_⟩
      have : ((i + 2 : ℕ+) : ℕ) = i + 2 := rfl
      have := i.pos
      simp only [s₁]
      split_ifs <;> omega
  have f2 (a) : Forever s₂ a ↔ a = 2 ∨ a = 3 := by
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := h 2
      have : (2 : ℕ) ≤ j := hj
      simp only [s₂]
      split_ifs <;> omega
    · rintro (rfl | rfl) i
      · refine ⟨2 * i, (later i).1, ?_⟩
        rw [s₂, coe_twice, ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine ⟨2 * i + 1, (later i).2.1, ?_⟩
        have := i.pos
        rw [s₂, coe_twice_one, ite_eq_right (by omega), ite_eq_right (by omega)]
  have f3 (a) : Forever s₃ a ↔ a = 1 ∨ a = 2 ∨ a = 3 := by
    constructor
    · intro h
      obtain ⟨j, -, rfl⟩ := h 1
      simp only [s₃]
      omega
    · have e1 (i : ℕ+) : ((3 * i : ℕ+) : ℕ) = 3 * i := rfl
      have e2 (i : ℕ+) : ((3 * i + 1 : ℕ+) : ℕ) = 3 * i + 1 := rfl
      have e3 (i : ℕ+) : ((3 * i + 2 : ℕ+) : ℕ) = 3 * i + 2 := rfl
      rintro (rfl | rfl | rfl) i
      · refine ⟨3 * i + 1, show (i : ℕ) ≤ 3 * i + 1 by omega, ?_⟩
        rw [s₃, e2]; omega
      · refine ⟨3 * i + 2, show (i : ℕ) ≤ 3 * i + 2 by omega, ?_⟩
        rw [s₃, e3]; omega
      · refine ⟨3 * i, show (i : ℕ) ≤ 3 * i by omega, ?_⟩
        have := i.pos
        rw [s₃, e1]; omega
  have f4 (a) : Forever s₄ a ↔ a = 1 ∨ a = 3 := by
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := h 2
      have : (2 : ℕ) ≤ j := hj
      simp only [s₄]
      split_ifs <;> omega
    · rintro (rfl | rfl) i
      · refine ⟨2 * i, (later i).1, ?_⟩
        rw [s₄, coe_twice, ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine ⟨2 * i + 1, (later i).2.1, ?_⟩
        have := i.pos
        rw [s₄, coe_twice_one, ite_eq_right (by omega), ite_eq_right (by omega)]
  have r : ∀ x ∈ ({s₁, s₂, s₃, s₄} : Set (ℕ+ → ℕ)), ∀ S : Set ℕ, S ⊆ {1, 2, 3} →
      (S ∈ recordIn x ↔ ∀ a, Forever x a → a ∈ S) := fun x hx S hS =>
    ⟨fun h => (finally_iff (v x hx) S).1 h.2, fun h => ⟨hS, (finally_iff (v x hx) S).2 h⟩⟩
  have m1 : {3} ∈ recordIn s₁ := (r s₁ (by simp) _ (by simp)).2 fun a h => (f1 a).1 h
  have m2 : {2, 3} ∈ recordIn s₂ := (r s₂ (by simp) _ (by simp)).2 fun a h => (f2 a).1 h
  have m4 : {1, 3} ∈ recordIn s₄ := (r s₄ (by simp) _ (by
    rintro a (rfl | rfl) <;> simp)).2 fun a h => (f4 a).1 h
  refine ⟨fun h => ?_, fun h => ?_, ?_, fun h => ?_, r, f1, m1, f2, m2, f3, f4, m4, rfl, rfl, rfl,
    rfl⟩
  · rw [h] at m1
    have : (1 : ℕ) ∈ ({3} : Set ℕ) := (show ({3} : Set ℕ) = {1, 2, 3} from m1) ▸ .inl rfl
    simp at this
  · rw [h] at m2
    have : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := (show ({2, 3} : Set ℕ) = {1, 2, 3} from m2) ▸ .inl rfl
    simp at this
  · ext S
    constructor
    · intro h
      exact h.1.antisymm fun a ha => (r s₃ (by simp) S h.1).1 h a ((f3 a).2 ha)
    · rintro rfl
      exact (r s₃ (by simp) _ subset_rfl).2 fun a h => (f3 a).1 h
  · rw [h] at m4
    have : (2 : ℕ) ∈ ({1, 3} : Set ℕ) :=
      (show ({1, 3} : Set ℕ) = {1, 2, 3} from m4) ▸ .inr (.inl rfl)
    simp at this

/-! ### Count the stages -/

/-- The family `F` with the members `{1, 2}` and `{1, 2, 3}`. -/
def family : Finset (Finset ℕ) := {{1, 2}, {1, 2, 3}}

/-- The stages: the pairs `(S, a)` with `S` in `F` and `a` in `S`. -/
def stages : Finset (Finset ℕ × ℕ) := (family ×ˢ {1, 2, 3}).filter fun s => s.2 ∈ s.1

/-- `(T, b)` is later than `(S, a)` if `T ⊆ S`. -/
abbrev Later (t s : Finset ℕ × ℕ) : Prop := t.1 ⊆ s.1

/-- The drill `stages-of-a-small-filter`: the numbers are 5, 2, 2. -/
theorem stages_of_a_small_filter :
    (∀ s, s ∈ stages ↔ s.1 ∈ family ∧ s.2 ∈ s.1) ∧
    stages.card = 5 ∧
    (stages.filter fun t => ∀ s ∈ stages, Later t s).card = 2 ∧
    ((Finset.powerset {1, 2, 3}).filter fun R =>
      ∃ s ∈ stages, ∀ t ∈ stages, Later t s → t.2 ∈ R).card = 2 ∧
    -- two pairs over `{1, 2}` and three over `{1, 2, 3}`
    ((stages.filter fun s => s.1 = {1, 2}).card = 2 ∧
      (stages.filter fun s => s.1 = {1, 2, 3}).card = 3) ∧
    -- the two pairs that are later than all stages, also than each other
    (stages.filter fun t => ∀ s ∈ stages, Later t s) = {({1, 2}, 1), ({1, 2}, 2)} ∧
    (Later ({1, 2}, 1) ({1, 2}, 2) ∧ Later ({1, 2}, 2) ({1, 2}, 1)) ∧
    -- the values from either of them on
    (∀ s ∈ stages.filter (fun t => ∀ s ∈ stages, Later t s),
      (stages.filter fun t => Later t s).image Prod.snd = {1, 2}) ∧
    -- the sets that contain all values from some stage on are the family again
    ((Finset.powerset {1, 2, 3}).filter fun R =>
      ∃ s ∈ stages, ∀ t ∈ stages, Later t s → t.2 ∈ R) = family := by
  refine ⟨fun s => ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  simp only [stages, Finset.mem_filter, Finset.mem_product]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  obtain ⟨h1, h2⟩ := h
  simp only [family, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
  rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> simp at h2 <;> omega

end Arche.Drills.Items.Stages
