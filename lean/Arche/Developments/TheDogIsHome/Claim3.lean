import Arche.Lessons.First.G1Between.Polygon

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.geo.between.hull.the-dog-is-home`, stated in the section
"The broken collar", in the pause and in the paragraph after it.

As in `Arche.Lessons.First.G1Between.Polygon`, a list of `n` things that is read cyclically is a
function on the natural numbers of which only the values at `1, ..., n + 1` are used, and the value
at `n + 1` is the value at 1. `IsWall K H` says that `H` is a hyperplane: the zeros of an affine
function that is not constant.
-/

namespace Arche.Developments.TheDogIsHome.Claim3

open Arche.Lessons.First.G1Between
open Finset

/-- The places `i` with `1 ≤ i ≤ n` at which the sign changes from `a` to `b`. -/
def changes (e : ℕ → ℤ) (n : ℕ) (a b : ℤ) : Finset ℕ :=
  (Icc 1 n).filter fun i => e i = a ∧ e (i + 1) = b

/-- All places `i` with `1 ≤ i ≤ n` at which the sign changes. -/
def allChanges (e : ℕ → ℤ) (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun i => e i ≠ e (i + 1)

/-- The steps `e_(i+1) - e_i` add up to `e_(n+1) - e_1`. -/
theorem sum_steps (e : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Icc 1 n, (e (i + 1) - e i) = e (n + 1) - e 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; ring

/-- A cyclic list of signs: the values are 1 or -1, and `e_(n+1) = e_1`. -/
def IsSigns (e : ℕ → ℤ) (n : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → e i = 1 ∨ e i = -1) ∧ e (n + 1) = e 1

theorem IsSigns.next {e : ℕ → ℤ} {n : ℕ} (h : IsSigns e n) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    e (i + 1) = 1 ∨ e (i + 1) = -1 := by
  rcases h2.eq_or_lt with rfl | h3
  · rw [h.2]; exact h.1 1 le_rfl h1
  · exact h.1 (i + 1) (by omega) h3

/-- At the end one is where one began, so there are as many steps down as steps up. -/
theorem down_eq_up {e : ℕ → ℤ} {n : ℕ} (h : IsSigns e n) :
    (changes e n 1 (-1)).card = (changes e n (-1) 1).card := by
  have h1 := sum_steps e n
  rw [h.2, sub_self] at h1
  have h2 : ∀ i ∈ Icc 1 n, e (i + 1) - e i =
      2 * (if e i = -1 ∧ e (i + 1) = 1 then 1 else 0) -
        2 * (if e i = 1 ∧ e (i + 1) = -1 then 1 else 0) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    rcases h.1 i hi1 hi2 with h3 | h3 <;> rcases h.next hi1 hi2 with h4 | h4 <;> simp [h3, h4]
  rw [sum_congr rfl h2, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole] at h1
  unfold changes
  have h3 := sub_eq_zero.1 h1
  exact_mod_cast (mul_left_cancel₀ (two_ne_zero) h3).symm

/-- Every change goes down or up. -/
theorem card_all {e : ℕ → ℤ} {n : ℕ} (h : IsSigns e n) :
    (allChanges e n).card = (changes e n 1 (-1)).card + (changes e n (-1) 1).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [allChanges, changes, mem_union, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hi, hne⟩
      rcases h.1 i hi.1 hi.2 with h3 | h3 <;> rcases h.next hi.1 hi.2 with h4 | h4 <;>
        simp_all
    · rintro (⟨hi, h3, h4⟩ | ⟨hi, h3, h4⟩) <;> simp [hi, h3, h4]
  · rw [disjoint_left]
    intro i h1 h2
    have h3 := (mem_filter.1 h1).2.1
    rw [(mem_filter.1 h2).2.1] at h3
    exact absurd h3 (by decide)

/-- The product of `e_i e_(i+1)` has a factor -1 for each change, and every sign occurs twice. -/
theorem product {e : ℕ → ℤ} {n : ℕ} (h : IsSigns e n) :
    (-1) ^ (allChanges e n).card = ∏ i ∈ Icc 1 n, e i * e (i + 1) ∧
      ∏ i ∈ Icc 1 n, e i * e (i + 1) = 1 := by
  constructor
  · rw [allChanges, ← prod_const, prod_filter]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    rcases h.1 i hi1 hi2 with h3 | h3 <;> rcases h.next hi1 hi2 with h4 | h4 <;> simp [h3, h4]
  · rw [Polygon.prod_cyclic e n h.2]
    refine prod_eq_one fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    rcases h.1 i hi1 hi2 with h3 | h3 <;> simp [h3]

section Path
variable {K V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [AddTorsor V X]

variable (K) in
/-- The numbers `i` with `1 ≤ i ≤ n` for which the segment `[P_i, P_(i+1)]` meets `H`. -/
def crossings (H : Set X) (n : ℕ) (P : ℕ → X) : Set ℕ :=
  {i | 1 ≤ i ∧ i ≤ n ∧ (Sides.segment K (P i) (P (i + 1)) ∩ H).Nonempty}

variable [IsStrictOrderedRing K]

/-- The crossings that begin where `f > 0`, and those that begin where `f < 0`, as changes of
sign. -/
theorem crossings_eq (f : X →ᵃ[K] K) {n : ℕ} {P : ℕ → X}
    (hP : ∀ i, 1 ≤ i → i ≤ n → f (P i) ≠ 0) (hc : P (n + 1) = P 1) :
    IsSigns (fun i => Polygon.sign f (P i)) n ∧
    {i ∈ crossings K {R | f R = 0} n P | 0 < f (P i) ∧ f (P (i + 1)) < 0} =
      (changes (fun i => Polygon.sign f (P i)) n 1 (-1) : Set ℕ) ∧
    {i ∈ crossings K {R | f R = 0} n P | f (P i) < 0 ∧ 0 < f (P (i + 1))} =
      (changes (fun i => Polygon.sign f (P i)) n (-1) 1 : Set ℕ) ∧
    crossings K {R | f R = 0} n P = (allChanges (fun i => Polygon.sign f (P i)) n : Set ℕ) := by
  have hnext : ∀ i, 1 ≤ i → i ≤ n → f (P (i + 1)) ≠ 0 := by
    intro i h1 h2
    rcases h2.eq_or_lt with rfl | h
    · rw [hc]; exact hP 1 le_rfl h1
    · exact hP (i + 1) (by omega) h
  have hpos : ∀ Q, Polygon.sign f Q = 1 ↔ 0 < f Q := fun Q => by
    unfold Polygon.sign; split_ifs with h <;> simp [h]
  have hneg : ∀ Q, f Q ≠ 0 → (Polygon.sign f Q = -1 ↔ f Q < 0) := fun Q hQ => by
    unfold Polygon.sign
    split_ifs with h
    · simp [h.le]
    · simpa using lt_of_le_of_ne (not_lt.1 h) hQ
  refine ⟨⟨fun i _ _ => ?_, by simp only [hc]⟩, ?_, ?_, ?_⟩
  · change Polygon.sign f (P i) = 1 ∨ Polygon.sign f (P i) = -1
    unfold Polygon.sign
    split_ifs <;> simp
  · ext i
    simp only [crossings, changes, Set.mem_ofPred_eq, coe_filter, mem_Icc, hpos]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3, h4⟩
      exact ⟨⟨h1, h2⟩, h3, (hneg _ (hnext i h1 h2)).2 h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h4 := (hneg _ (hnext i h1 h2)).1 h4
      exact ⟨⟨h1, h2, (Sides.meets_iff (hP i h1 h2) (hnext i h1 h2)).2 (Or.inl ⟨h3, h4⟩)⟩, h3, h4⟩
  · ext i
    simp only [crossings, changes, Set.mem_ofPred_eq, coe_filter, mem_Icc, hpos]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3, h4⟩
      exact ⟨⟨h1, h2⟩, (hneg _ (hP i h1 h2)).2 h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h3 := (hneg _ (hP i h1 h2)).1 h3
      exact ⟨⟨h1, h2, (Sides.meets_iff (hP i h1 h2) (hnext i h1 h2)).2 (Or.inr ⟨h3, h4⟩)⟩, h3, h4⟩
  · ext i
    simp only [crossings, allChanges, Set.mem_ofPred_eq, coe_filter, mem_Icc, and_assoc]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [Sides.meets_iff (hP i h1 h2) (hnext i h1 h2)]
    have a := hP i h1 h2
    have b := hnext i h1 h2
    unfold Sides.DifferentSides Polygon.sign
    rcases a.lt_or_gt with a | a <;> rcases b.lt_or_gt with b | b <;>
      simp [a, b, a.not_gt, b.not_gt]

/-- A closed path crosses `f = 0` as often in the one direction as in the other. -/
theorem path (f : X →ᵃ[K] K) {n : ℕ} {P : ℕ → X}
    (hP : ∀ i, 1 ≤ i → i ≤ n → f (P i) ≠ 0) (hc : P (n + 1) = P 1) :
    {i ∈ crossings K {R | f R = 0} n P | 0 < f (P i) ∧ f (P (i + 1)) < 0}.ncard =
      {i ∈ crossings K {R | f R = 0} n P | f (P i) < 0 ∧ 0 < f (P (i + 1))}.ncard ∧
    (crossings K {R | f R = 0} n P).ncard =
      {i ∈ crossings K {R | f R = 0} n P | 0 < f (P i) ∧ f (P (i + 1)) < 0}.ncard +
      {i ∈ crossings K {R | f R = 0} n P | f (P i) < 0 ∧ 0 < f (P (i + 1))}.ncard := by
  obtain ⟨hs, h1, h2, h3⟩ := crossings_eq f hP hc
  rw [h1, h2, h3, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨down_eq_up hs, card_all hs⟩

end Path

/-- The path with `n` corners and `m` crossings of the line `y = 0`: the corners are
`(1, 1), (2, -1), (3, 1), ..., (m, -1)` and then `(m + 1, 1), ..., (n, 1)`. -/
noncomputable def zigzag (n m : ℕ) (i : ℕ) : ℝ × ℝ :=
  if i = n + 1 then (1, 1) else (i, if i ≤ m ∧ Even i then -1 else 1)

theorem zigzag_crossings {n m : ℕ} (hm : Even m) (hmn : m ≤ n) :
    (∀ i, 1 ≤ i → i ≤ n → zigzag n m i ∉ {p : ℝ × ℝ | p.2 = 0}) ∧
    zigzag n m (n + 1) = zigzag n m 1 ∧
    (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → zigzag n m i = zigzag n m j → i = j) ∧
    (crossings ℝ {p : ℝ × ℝ | p.2 = 0} n (zigzag n m)).ncard = m := by
  have hy : ∀ i, 1 ≤ i → i ≤ n + 1 →
      (zigzag n m i).2 = if i ≤ m ∧ Even i then -1 else 1 := by
    intro i _ h2
    unfold zigzag
    split_ifs with h3 h4 h4
    · omega
    · rfl
    · rfl
    · rfl
  have hne : ∀ i, 1 ≤ i → i ≤ n + 1 → (zigzag n m i).2 ≠ 0 := by
    intro i h1 h2
    rw [hy i h1 h2]
    split_ifs <;> norm_num
  refine ⟨fun i h1 h2 => hne i h1 (by omega), ?_, ?_, ?_⟩
  · simp [zigzag]
  · intro i j _ hi _ hj h
    have h1 := congrArg Prod.fst h
    simpa [zigzag, show i ≠ n + 1 by omega, show j ≠ n + 1 by omega] using h1
  · have hset : crossings ℝ {p : ℝ × ℝ | p.2 = 0} n (zigzag n m) = (Icc 1 m : Finset ℕ) := by
      ext i
      simp only [crossings, Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc]
      have key : ∀ h1 : 1 ≤ i, ∀ h2 : i ≤ n,
          ((Sides.segment ℝ (zigzag n m i) (zigzag n m (i + 1)) ∩ {p | p.2 = 0}).Nonempty ↔
            i ≤ m) := by
        intro h1 h2
        have h := Sides.meets_iff (f := (LinearMap.snd ℝ ℝ ℝ).toAffineMap)
          (hne i h1 (by omega)) (hne (i + 1) (by omega) (by omega))
        refine h.trans ?_
        change (0 < (zigzag n m i).2 ∧ (zigzag n m (i + 1)).2 < 0) ∨
          ((zigzag n m i).2 < 0 ∧ 0 < (zigzag n m (i + 1)).2) ↔ i ≤ m
        rw [hy i h1 (by omega), hy (i + 1) (by omega) (by omega)]
        by_cases hi : i ≤ m
        · by_cases he : Even i
          · have h3 : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
            simp [hi, he, h3]
          · have h3 : Even (i + 1) := Nat.even_add_one.2 he
            have h4 : i + 1 ≤ m := by
              rcases hi.eq_or_lt with rfl | h
              · exact absurd hm he
              · exact h
            simp [he, h3, h4, hi]
        · simp [hi, show ¬ i + 1 ≤ m by omega, (zero_lt_one' ℝ).not_gt]
      constructor
      · rintro ⟨h1, h2, h⟩
        exact ⟨h1, (key h1 h2).1 h⟩
      · rintro ⟨h1, h⟩
        exact ⟨h1, h.trans hmn, (key h1 (h.trans hmn)).2 h⟩
    rw [hset, Set.ncard_coe_finset]
    simp

/-- The claim `m3`. -/
theorem certificate :
    -- let `e_1, ..., e_n` be signs, and `e_(n+1) = e_1`
    (∀ (n : ℕ) (e : ℕ → ℤ), 1 ≤ n → (∀ i, 1 ≤ i → i ≤ n → e i = 1 ∨ e i = -1) →
      e (n + 1) = e 1 →
      -- there are as many changes from `+` to `-` as from `-` to `+`
      (changes e n 1 (-1)).card = (changes e n (-1) 1).card ∧
      -- the number `m` of all changes is even
      Even (allChanges e n).card ∧
      -- `(-1)^m` is the product of the `e_i e_(i+1)`, and this is 1
      (-1) ^ (allChanges e n).card = ∏ i ∈ Icc 1 n, e i * e (i + 1) ∧
      ∏ i ∈ Icc 1 n, e i * e (i + 1) = 1) ∧
    -- let `f` be an affine function, not constant, on an affine space over an ordered field, and
    -- `P_1, ..., P_n, P_1` a closed path with `n ≥ 2` corners outside the hyperplane `f = 0`
    (∀ (K V X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
      [Module K V] [AddTorsor V X] (f : X →ᵃ[K] K), (∃ A B, f A ≠ f B) →
      ∀ (n : ℕ) (P : ℕ → X), 2 ≤ n → (∀ i, 1 ≤ i → i ≤ n → P i ∉ {R | f R = 0}) →
      P (n + 1) = P 1 →
      -- it crosses as often from `f > 0` to `f < 0` as from `f < 0` to `f > 0`
      {i ∈ crossings K {R | f R = 0} n P | 0 < f (P i) ∧ f (P (i + 1)) < 0}.ncard =
        {i ∈ crossings K {R | f R = 0} n P | f (P i) < 0 ∧ 0 < f (P (i + 1))}.ncard ∧
      -- these are all crossings
      (crossings K {R | f R = 0} n P).ncard =
        {i ∈ crossings K {R | f R = 0} n P | 0 < f (P i) ∧ f (P (i + 1)) < 0}.ncard +
        {i ∈ crossings K {R | f R = 0} n P | f (P i) < 0 ∧ 0 < f (P (i + 1))}.ncard ∧
      -- so their number is even and not 7
      Even (crossings K {R | f R = 0} n P).ncard ∧ (crossings K {R | f R = 0} n P).ncard ≠ 7) ∧
    -- in the real plane every even number `m ≤ n` occurs, even with `n` different corners
    ∀ n m : ℕ, 2 ≤ n → Even m → m ≤ n →
      ∃ H : Set (ℝ × ℝ), Sides.IsWall ℝ H ∧ ∃ P : ℕ → ℝ × ℝ,
        (∀ i, 1 ≤ i → i ≤ n → P i ∉ H) ∧ P (n + 1) = P 1 ∧
        (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → P i = P j → i = j) ∧
        (crossings ℝ H n P).ncard = m := by
  refine ⟨fun n e _ h1 h2 => ?_, ?_, fun n m _ hm hmn => ?_⟩
  · have h : IsSigns e n := ⟨h1, h2⟩
    exact ⟨down_eq_up h, ⟨_, (card_all h).trans (by rw [down_eq_up h])⟩, product h⟩
  · intro K V X _ _ _ _ _ _ f _ n P _ hP hc
    obtain ⟨h1, h2⟩ := path f hP hc
    have h3 : Even (crossings K {R | f R = 0} n P).ncard := ⟨_, h2.trans (by rw [h1])⟩
    exact ⟨h1, h2, h3, fun h => absurd (h ▸ h3) (by decide)⟩
  · exact ⟨{p | p.2 = 0}, ⟨(LinearMap.snd ℝ ℝ ℝ).toAffineMap, ⟨(0, 0), (0, 1), by simp⟩, rfl⟩,
      zigzag n m, zigzag_crossings hm hmn⟩

end Arche.Developments.TheDogIsHome.Claim3
