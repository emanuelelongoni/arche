import Arche.Developments.FromOutside.Claim1
import Arche.Developments.TwoPointMaps.Claim2
import Arche.Lessons.First.W4Topology.Kuratowski

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Items.FromOutside

/-!
Certificates for the drills of `library/drills/dev.top.nearness.touching.from-outside.yaml`.

The moves of the game on the real line, `add` and the complement, are defined in the certificate of
the claim `m1` of the same reading.
-/

open Arche.Developments.FromOutside
open Arche.Lessons.First.W4Topology.Fourteen (seven)

/-- The fractions, as a set of real numbers. -/
def fractions : Set ℝ := range ((↑) : ℚ → ℝ)

/-- The whole numbers, as a set of real numbers. -/
def whole : Set ℝ := range ((↑) : ℤ → ℝ)

theorem fraction_between {a b : ℝ} (h : a < b) : ∃ y ∈ Ioo a b, y ∈ fractions := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  exact ⟨q, ⟨h1, h2⟩, q, rfl⟩

theorem other_between {a b : ℝ} (h : a < b) : ∃ y ∈ Ioo a b, y ∉ fractions := by
  obtain ⟨y, hy, h1, h2⟩ := exists_irrational_btwn h
  exact ⟨y, ⟨h1, h2⟩, hy⟩

/-! ### Who touches whom? -/

open Arche.Developments.TwoPointMaps (Three lost)
open Arche.Developments.TwoPointMaps.Three renaming a → p1, b → p2, c → p3

/-- The drill `three-points`. The points 1, 2, 3 are called `p1`, `p2`, `p3`. For every topology with the
five open sets of the question the numbers are 1, 3, 2 and 0, and there is such a topology. -/
theorem three_points :
    (∀ t : TopologicalSpace Three,
      {U : Set Three | IsOpen[t] U} = {∅, {p2}, {p1, p2}, {p2, p3}, univ} →
      ((closure {p1} : Set Three).ncard = 1 ∧ (closure {p2} : Set Three).ncard = 3 ∧
        (closure {p1, p3} : Set Three).ncard = 2 ∧ (interior {p1, p3} : Set Three).ncard = 0) ∧
      -- closure and interior as in the question
      (∀ (A : Set Three) (x : Three), x ∈ closure A ↔ ∀ N ∈ 𝓝 x, (N ∩ A).Nonempty) ∧
      (∀ A : Set Three, IsGreatest {U | IsOpen U ∧ U ⊆ A} (interior A)) ∧
      -- the smallest open sets around the points, and the sets themselves
      (IsLeast {U : Set Three | IsOpen U ∧ p1 ∈ U} {p1, p2} ∧
        IsLeast {U : Set Three | IsOpen U ∧ p2 ∈ U} {p2} ∧
        IsLeast {U : Set Three | IsOpen U ∧ p3 ∈ U} {p2, p3}) ∧
      (closure {p1} : Set Three) = {p1} ∧ (closure {p2} : Set Three) = univ ∧
      (closure {p1, p3} : Set Three) = {p1, p3} ∧ (interior {p1, p3} : Set Three) = ∅) ∧
    ∃ t : TopologicalSpace Three,
      {U : Set Three | IsOpen[t] U} = {∅, {p2}, {p1, p2}, {p2, p3}, univ} := by
  refine ⟨fun t h => ?_, lost, rfl⟩
  have op (U : Set Three) :
      IsOpen U ↔ U = ∅ ∨ U = {p2} ∨ U = {p1, p2} ∨ U = {p2, p3} ∨ U = univ := Set.ext_iff.1 h U
  have mem (A : Set Three) (x : Three) : x ∈ closure A ↔ ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ A :=
    mem_closure_iff
  have l1 : IsLeast {U : Set Three | IsOpen U ∧ p1 ∈ U} {p1, p2} := by
    refine ⟨⟨(op _).2 (by simp), by simp⟩, ?_⟩
    rintro U ⟨hU, hx⟩
    rcases (op U).1 hU with rfl | rfl | rfl | rfl | rfl <;> simp at hx ⊢
  have l2 : IsLeast {U : Set Three | IsOpen U ∧ p2 ∈ U} {p2} :=
    ⟨⟨(op _).2 (by simp), rfl⟩, fun U hU => singleton_subset_iff.2 hU.2⟩
  have l3 : IsLeast {U : Set Three | IsOpen U ∧ p3 ∈ U} {p2, p3} := by
    refine ⟨⟨(op _).2 (by simp), by simp⟩, ?_⟩
    rintro U ⟨hU, hx⟩
    rcases (op U).1 hU with rfl | rfl | rfl | rfl | rfl <;> simp at hx ⊢
  have via {x : Three} {M : Set Three} (hM : IsLeast {U : Set Three | IsOpen U ∧ x ∈ U} M)
      (A : Set Three) : x ∈ closure A ↔ ∃ y ∈ M, y ∈ A := by
    rw [mem]
    exact ⟨fun k => k M hM.1.1 hM.1.2, fun ⟨y, hy, hA⟩ U hU hx => ⟨y, hM.2 ⟨hU, hx⟩ hy, hA⟩⟩
  have c1 : (closure {p1} : Set Three) = {p1} := by
    ext x
    cases x <;> simp [via l1, via l2, via l3]
  have c2 : (closure {p2} : Set Three) = univ := by
    ext x
    cases x <;> simp [via l1, via l2, via l3]
  have c3 : (closure {p1, p3} : Set Three) = {p1, p3} := by
    ext x
    cases x <;> simp [via l1, via l2, via l3]
  have c4 : (interior {p1, p3} : Set Three) = ∅ := by
    have k : p2 ∉ (interior {p1, p3} : Set Three) := fun k => by simpa using interior_subset k
    rcases (op _).1 (isOpen_interior (s := ({p1, p3} : Set Three))) with e | e | e | e | e
    · exact e
    all_goals exact absurd (by rw [e]; simp) k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun A x => mem_closure_iff_nhds, fun A =>
    ⟨⟨isOpen_interior, interior_subset⟩, fun U hU => interior_maximal hU.2 hU.1⟩, ⟨l1, l2, l3⟩,
    c1, c2, c3, c4⟩
  · rw [c1, ncard_singleton]
  · rw [c2, ncard_univ, Nat.card_eq_fintype_card]
    rfl
  · rw [c3, ncard_pair (by decide)]
  · rw [c4, ncard_empty]

/-- The boundary of the question: every open interval around `x` contains a number of `A` and a number
that is not in `A`. -/
def boundary (A : Set ℝ) : Set ℝ :=
  {x | ∀ a b : ℝ, x ∈ Ioo a b → (∃ y ∈ Ioo a b, y ∈ A) ∧ ∃ y ∈ Ioo a b, y ∉ A}

theorem boundary_eq (A : Set ℝ) : boundary A = add A ∩ add Aᶜ :=
  ext fun _ => ⟨fun h => ⟨fun a b hx => (h a b hx).1, fun a b hx => (h a b hx).2⟩,
    fun h a b hx => ⟨h.1 a b hx, h.2 a b hx⟩⟩

theorem boundary_frontier (A : Set ℝ) : boundary A = frontier A := by
  rw [boundary_eq, add_eq, add_eq, frontier_eq_closure_inter_closure]

theorem closed_whole : IsClosed whole := Int.isClosedEmbedding_coe_real.isClosed_range

/-- Every open interval contains a number that is not whole. -/
theorem interior_whole : interior whole = ∅ := by
  refine subset_empty_iff.1 fun x hx => ?_
  have sub : interior whole ⊆ fractions := interior_subset.trans (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by push_cast; rfl⟩)
  obtain ⟨y, hy, k⟩ := dense_irrational.exists_mem_open isOpen_interior ⟨x, hx⟩
  exact hy (sub k)

/-- The drill `boundary-two-points`. The first, the second and the fourth set have the boundary
`{0, 1}`, the other two have not. -/
theorem boundary_two_points :
    (boundary {x | 0 ≤ x ∧ x < 1} = {0, 1} ∧ boundary {0, 1} = {0, 1} ∧
      boundary {x | x ∈ fractions ∧ 0 < x ∧ x < 1} ≠ {0, 1} ∧
      boundary {x | x ≠ 0 ∧ x ≠ 1} = {0, 1} ∧ boundary whole ≠ {0, 1}) ∧
    -- the explanation and the notes
    boundary {x | x ∈ fractions ∧ 0 < x ∧ x < 1} = {x | 0 ≤ x ∧ x ≤ 1} ∧
    1 / 2 ∈ boundary {x | x ∈ fractions ∧ 0 < x ∧ x < 1} ∧
    boundary whole = whole ∧ 5 ∈ boundary whole ∧
    (∀ a b : ℝ, a < b → (∃ y ∈ Ioo a b, y ∈ fractions) ∧ ∃ y ∈ Ioo a b, y ∉ fractions) := by
  have b3 : boundary {x | x ∈ fractions ∧ 0 < x ∧ x < 1} = {x | 0 ≤ x ∧ x ≤ 1} := by
    ext x
    constructor
    · intro h
      refine ⟨le_of_not_gt fun k => ?_, le_of_not_gt fun k => ?_⟩
      · obtain ⟨y, hy, -, h0, -⟩ := (h (x - 1) 0 ⟨by linarith, k⟩).1
        exact lt_asymm hy.2 h0
      · obtain ⟨y, hy, -, -, h1⟩ := (h 1 (x + 1) ⟨k, by linarith⟩).1
        exact lt_asymm hy.1 h1
    · rintro ⟨h0, h1⟩ a b ⟨ha, hb⟩
      have lt : max a 0 < min b 1 :=
        max_lt (lt_min (ha.trans hb) (by linarith)) (lt_min (by linarith) one_pos)
      obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := fraction_between lt
      obtain ⟨z, hz, hz'⟩ := other_between (ha.trans hb)
      rw [max_lt_iff] at hy1
      rw [lt_min_iff] at hy2
      exact ⟨⟨y, ⟨hy1.1, hy2.1⟩, hy, hy1.2, hy2.2⟩, z, hz, fun k => hz' k.1⟩
  have b5 : boundary whole = whole := by
    rw [boundary_frontier, closed_whole.frontier_eq, interior_whole, sdiff_empty]
  have half : (1 / 2 : ℝ) ∈ boundary {x | x ∈ fractions ∧ 0 < x ∧ x < 1} := by
    rw [b3]
    constructor <;> norm_num
  have five : (5 : ℝ) ∈ boundary whole := b5.symm ▸ ⟨5, by norm_num⟩
  have sub : ({0, 1} : Set ℝ) ⊆ whole := by
    rintro _ (rfl | rfl)
    exacts [⟨0, Int.cast_zero⟩, ⟨1, Int.cast_one⟩]
  have two : boundary {0, 1} = {0, 1} := by
    rw [boundary_frontier, (toFinite ({0, 1} : Set ℝ)).isClosed.frontier_eq,
      subset_empty_iff.1 ((interior_mono sub).trans interior_whole.subset), sdiff_empty]
  refine ⟨⟨?_, two, fun h => ?_, ?_, fun h => ?_⟩, b3, half, b5, five, fun a b h =>
    ⟨fraction_between h, other_between h⟩⟩
  · rw [boundary_frontier]
    exact frontier_Ico zero_lt_one
  · rw [h] at half
    norm_num at half
  · have : {x : ℝ | x ≠ 0 ∧ x ≠ 1} = {0, 1}ᶜ := by
      ext x
      simp
    rw [this, boundary_frontier, frontier_compl, ← boundary_frontier, two]
  · rw [h] at five
    norm_num at five

/-! ### Which come from a topology? -/

open Arche.Lessons.First.W4Topology.Kuratowski (Rules rules_closure kuratowski)

/-- There is a topology on the integers in which `c A` is the closure of `A` for every `A`. -/
def IsAClosure (c : Set ℤ → Set ℤ) : Prop := ∃ t : TopologicalSpace ℤ, ∀ A, @closure ℤ t A = c A

/-- `A` together with all `a + 1`. -/
def c₁ (A : Set ℤ) : Set ℤ := A ∪ {n | ∃ a ∈ A, n = a + 1}

/-- All `n` with `n ≥ a` for some `a` in `A`. -/
def c₂ (A : Set ℤ) : Set ℤ := {n | ∃ a ∈ A, n ≥ a}

open Classical in
/-- `A` itself if `A` is finite, and all integers if `A` is infinite. -/
noncomputable def c₃ (A : Set ℤ) : Set ℤ := if A.Finite then A else univ

/-- All sums and differences that can be made from elements of `A`, and `0`: the smallest set that
contains `A` and `0` and with two numbers their sum and their difference. -/
def c₄ (A : Set ℤ) : Set ℤ :=
  ⋂₀ {S | A ⊆ S ∧ 0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ x - y ∈ S}

/-- All integers that lie between two elements of `A` or are equal to one. -/
def c₅ (A : Set ℤ) : Set ℤ := {n | n ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a < n ∧ n < b}

theorem isAClosure_iff (c : Set ℤ → Set ℤ) : IsAClosure c ↔ Rules c := by
  constructor
  · rintro ⟨t, h⟩
    have : c = @closure ℤ t := funext fun A => (h A).symm
    rw [this]
    exact @rules_closure ℤ t
  · intro h
    exact (kuratowski.2 ℤ c h).1.exists

theorem rules₂ : Rules c₂ where
  k1 := by simp [c₂]
  k2 A n hn := ⟨n, hn, le_rfl⟩
  k3 A := by
    ext n
    exact ⟨fun ⟨a, ⟨b, hb, h⟩, k⟩ => ⟨b, hb, le_trans h k⟩, fun h => ⟨n, h, le_rfl⟩⟩
  k4 A B := by
    ext n
    simp only [c₂, mem_union, mem_ofPred_eq, or_and_right, exists_or]

theorem rules₃ : Rules c₃ where
  k1 := by simp [c₃]
  k2 A := by
    unfold c₃
    split_ifs
    exacts [Subset.rfl, subset_univ A]
  k3 A := by
    by_cases h : A.Finite <;> simp [c₃, h, infinite_univ.not_finite]
  k4 A B := by
    by_cases h : A.Finite <;> by_cases k : B.Finite <;> simp [c₃, h, k, finite_union]

/-- The drill `which-are-closures`. The second and the third operation are the closure of a topology,
the others are not. -/
theorem which_are_closures :
    (¬ IsAClosure c₁ ∧ IsAClosure c₂ ∧ IsAClosure c₃ ∧ ¬ IsAClosure c₄ ∧ ¬ IsAClosure c₅) ∧
    -- the four rules decide
    (∀ c, IsAClosure c ↔ c ∅ = ∅ ∧ (∀ A, A ⊆ c A) ∧ (∀ A, c (c A) = c A) ∧
      ∀ A B, c (A ∪ B) = c A ∪ c B) ∧
    -- the reasons of the explanation
    c₁ {0} ⊂ c₁ (c₁ {0}) ∧
    (∀ A B : Set ℤ, (A ∪ B).Infinite ↔ A.Infinite ∨ B.Infinite) ∧
    c₄ ∅ = {0} ∧
    (c₅ {0} ∪ c₅ {5}).ncard = 2 ∧ (c₅ ({0} ∪ {5})).ncard = 6 := by
  have r (c : Set ℤ → Set ℤ) : IsAClosure c ↔ c ∅ = ∅ ∧ (∀ A, A ⊆ c A) ∧ (∀ A, c (c A) = c A) ∧
      ∀ A B, c (A ∪ B) = c A ∪ c B :=
    (isAClosure_iff c).trans ⟨fun h => ⟨h.k1, h.k2, h.k3, h.k4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1,
      h.2.2.2⟩⟩
  have more : c₁ {0} ⊂ c₁ (c₁ {0}) := by
    refine ⟨subset_union_left, fun h => ?_⟩
    have : (2 : ℤ) ∈ c₁ {0} := h (.inr ⟨1, .inr ⟨0, rfl, rfl⟩, rfl⟩)
    simp [c₁] at this
  have zero : c₄ ∅ = {0} := by
    apply Subset.antisymm
    · exact sInter_subset_of_mem ⟨empty_subset _, rfl, by rintro x rfl y rfl; simp⟩
    · rintro _ rfl S hS
      exact hS.2.1
  have one (m : ℤ) : c₅ {m} = {m} := by
    ext n
    simp only [c₅, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
    omega
  have n2 : (c₅ {0} ∪ c₅ {5}).ncard = 2 := by
    rw [one, one]
    exact ncard_pair (by decide)
  have n6 : (c₅ ({0} ∪ {5})).ncard = 6 := by
    have : c₅ ({0} ∪ {5}) = ((Finset.Icc 0 5 : Finset ℤ) : Set ℤ) := by
      ext n
      simp only [c₅, mem_ofPred_eq, mem_union, mem_singleton_iff, or_and_right, exists_or,
        exists_eq_left, Finset.coe_Icc, mem_Icc]
      omega
    rw [this, ncard_coe_finset]
    rfl
  refine ⟨⟨fun h => ?_, (isAClosure_iff _).2 rules₂, (isAClosure_iff _).2 rules₃, fun h => ?_,
    fun h => ?_⟩, r, more, fun A B => infinite_union, zero, n2, n6⟩
  · exact more.ne (((r _).1 h).2.2.1 {0}).symm
  · have := ((r _).1 h).1
    rw [zero] at this
    exact (singleton_nonempty (0 : ℤ)).ne_empty this
  · have := ((r _).1 h).2.2.2 {0} {5}
    rw [this, n2] at n6
    omega

/-! ### What does the step tear? -/

/-- There is always a largest whole number that is not greater than `x`, so the map of the drill
exists. -/
theorem largest_whole (x : ℝ) : IsGreatest {n | n ∈ whole ∧ n ≤ x} (⌊x⌋ : ℝ) :=
  ⟨⟨⟨_, rfl⟩, Int.floor_le x⟩, by
    rintro _ ⟨⟨n, rfl⟩, k⟩
    exact Int.cast_le.2 (Int.le_floor.2 k)⟩

/-- The drill `steps-tear`. The map `h` tears `x` from `A` in the first and the fourth case, and not in
the others. `x ∈ add A` says that every open interval around `x` contains a number of `A`. -/
theorem steps_tear (h : ℝ → ℝ) (hh : ∀ x, IsGreatest {n | n ∈ whole ∧ n ≤ x} (h x)) :
    ((1 ∈ add {a | 0 < a ∧ a < 1} ∧ h 1 ∉ add (h '' {a | 0 < a ∧ a < 1})) ∧
      ¬ (1 ∈ add {a | 1 < a ∧ a < 2} ∧ h 1 ∉ add (h '' {a | 1 < a ∧ a < 2})) ∧
      ¬ (2 ∈ add whole ∧ h 2 ∉ add (h '' whole)) ∧
      (3 ∈ add {a | a ∈ fractions ∧ a < 3} ∧ h 3 ∉ add (h '' {a | a ∈ fractions ∧ a < 3})) ∧
      ¬ (1 ∈ add {a | a < 0} ∧ h 1 ∉ add (h '' {a | a < 0}))) ∧
    -- the explanation
    (h 1 = 1 ∧ h 2 = 2 ∧ h 3 = 3) ∧ (∀ a, 0 < a → a < 1 → h a = 0) ∧
    (∀ a, 1 < a → a < 2 → h a = 1) ∧ 2 ∈ h '' whole ∧
    (∀ a ∈ fractions, a < 3 → h a ≤ 2) ∧ 1 ∉ add {a | a < 0} := by
  have fl (x : ℝ) : h x = ⌊x⌋ := (hh x).unique (largest_whole x)
  have h1 : h 1 = 1 := by rw [fl]; simp
  have h2 : h 2 = 2 := by rw [fl]; simp
  have h3 : h 3 = 3 := by rw [fl]; simp
  have v0 (a : ℝ) (k : 0 < a) (l : a < 1) : h a = 0 := by
    rw [fl, Int.floor_eq_zero_iff.2 ⟨k.le, l⟩, Int.cast_zero]
  have v1 (a : ℝ) (k : 1 < a) (l : a < 2) : h a = 1 := by
    have : ⌊a⌋ = 1 := Int.floor_eq_iff.2 ⟨by exact_mod_cast k.le, by norm_num; exact l⟩
    rw [fl, this, Int.cast_one]
  have v2 (a : ℝ) (l : a < 3) : h a ≤ 2 := by
    rw [fl]
    have : ⌊a⌋ < 3 := Int.floor_lt.2 (by exact_mod_cast l)
    exact_mod_cast Int.lt_add_one_iff.1 this
  have sub (A : Set ℝ) {y : ℝ} (hy : y ∈ A) : y ∈ add A := fun _ _ k => ⟨y, k, hy⟩
  have w2 : 2 ∈ h '' whole := ⟨2, ⟨2, by norm_num⟩, h2⟩
  have far : 1 ∉ add {a : ℝ | a < 0} := fun k => by
    obtain ⟨y, hy, l⟩ := k 0 2 ⟨one_pos, one_lt_two⟩
    exact lt_asymm hy.1 l
  refine ⟨⟨⟨fun a b k => ?_, fun k => ?_⟩, fun k => k.2 ?_, fun k => k.2 (h2.symm ▸ sub _ w2),
    ⟨fun a b k => ?_, fun k => ?_⟩, fun k => far k.1⟩, ⟨h1, h2, h3⟩, v0, v1, w2,
    fun a _ => v2 a, far⟩
  · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt k.1 zero_lt_one)
    rw [max_lt_iff] at hy1
    exact ⟨y, ⟨hy1.1, hy2.trans k.2⟩, hy1.2, hy2⟩
  · rw [h1] at k
    obtain ⟨_, hy, a, ha, rfl⟩ := k 0 2 ⟨one_pos, one_lt_two⟩
    exact hy.1.ne' (v0 a ha.1 ha.2)
  · exact sub _ ⟨3 / 2, ⟨by norm_num, by norm_num⟩,
      (v1 _ (by norm_num) (by norm_num)).trans h1.symm⟩
  · obtain ⟨y, hy, hf⟩ := fraction_between k.1
    exact ⟨y, ⟨hy.1, hy.2.trans k.2⟩, hf, hy.2⟩
  · rw [h3] at k
    obtain ⟨_, hy, a, ha, rfl⟩ := k 2 4 ⟨by norm_num, by norm_num⟩
    exact not_lt.2 (v2 a ha.2) hy.1

/-! ### Play it -/

theorem closure_fractions : closure fractions = univ := (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq

theorem closure_others : closure fractionsᶜ = univ := dense_irrational.closure_eq

/-- The set of the third row. -/
def third : Set ℝ := {x | 0 ≤ x ∧ x < 1} ∪ {2}

theorem third_one : third ∪ {1} = Icc 0 1 ∪ {2} := by
  ext x
  simp only [third, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ((h | h) | h)
    exacts [.inl ⟨h.1, h.2.le⟩, .inr h, .inl (by rw [h]; norm_num)]
  · rintro (h | h)
    · rcases h.2.lt_or_eq with k | k
      exacts [.inl (.inl ⟨h.1, k⟩), .inr k]
    · exact .inl (.inr h)

/-- The four sets of the explanation for the third row. -/
def four : List (Set ℝ) := [third, third ∪ {1}, Ioo 0 1, Icc 0 1]

theorem seven_third (B : Set ℝ) : B ∈ seven third ↔ B ∈ four := by
  have k : closure third = Icc 0 1 ∪ {2} := by
    have h : closure {x : ℝ | 0 ≤ x ∧ x < 1} = Icc 0 1 := closure_Ico (zero_ne_one' ℝ)
    rw [third, closure_union, closure_singleton, h]
  have ik : interior (Icc (0 : ℝ) 1 ∪ {2}) = Ioo 0 1 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨y, hy, hy1, hy2⟩, z, hz, hz1, hz2⟩ :=
        Arche.Lessons.First.W4Topology.Fourteen.near hx
      have hx := interior_subset hx
      simp only [mem_union, mem_Icc, mem_singleton_iff, mem_Ioo] at *
      rcases hx with h | h
      · constructor
        · by_contra h0
          rcases hz with h' | h' <;> linarith [h.1]
        · by_contra h0
          rcases hy with h' | h' <;> linarith [h.2]
      · rcases hz with h' | h' <;> linarith
    · exact interior_maximal (Ioo_subset_Icc_self.trans subset_union_left) isOpen_Ioo
  have i : interior third = Ioo 0 1 := by
    apply Subset.antisymm
    · exact (interior_mono subset_closure).trans (by rw [k, ik])
    · exact interior_maximal (fun x hx => .inl ⟨hx.1.le, hx.2⟩) isOpen_Ioo
  have c : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  simp only [seven, four, i, k, ik, c, interior_Icc, third_one, List.mem_cons, List.not_mem_nil]
  tauto

theorem four_nodup : four.Nodup := by
  have key {S T : Set ℝ} (x : ℝ) (h : ¬ (x ∈ S ↔ x ∈ T)) : S ≠ T := fun e => h (by rw [e])
  simp only [four, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨key 1 ?_, key 2 ?_, key 2 ?_⟩, ⟨key 2 ?_, key 2 ?_⟩, key 0 ?_⟩ <;> norm_num [third]

theorem four_bounded : ∀ B ∈ four, BddAbove B := by
  have h : BddAbove (third ∪ {1}) := by
    rw [third_one]
    exact bddAbove_Icc.union (bddAbove_singleton)
  simp only [four, List.mem_cons, List.not_mem_nil, or_false]
  rintro B (rfl | rfl | rfl | rfl)
  exacts [h.mono subset_union_left, h, bddAbove_Ioo, bddAbove_Icc]

theorem arises_empty : {B | Arises ∅ B} = {∅, univ} := by
  have h (B : Set ℝ) : B ∈ seven (∅ : Set ℝ) ↔ B ∈ [(∅ : Set ℝ)] := by simp [seven]
  ext B
  refine (arises_list h B).trans ?_
  simp

theorem arises_fractions : {B | Arises fractions B} = {fractions, fractionsᶜ, univ, ∅} := by
  have i : interior fractions = ∅ := by
    rw [interior_eq_compl_closure_compl, closure_others, compl_univ]
  have h (B : Set ℝ) : B ∈ seven fractions ↔ B ∈ [fractions, univ, ∅] := by
    simp only [seven, closure_fractions, i, interior_univ, closure_univ, closure_empty,
      interior_empty, List.mem_cons, List.not_mem_nil]
    tauto
  ext B
  refine (arises_list h B).trans ?_
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, compl_univ, compl_empty, mem_insert_iff, mem_singleton_iff,
    eq_comm (b := B)]
  tauto

/-- The drill `count-the-sets`. The numbers are 2, 4 and 8. `Arises A B` says that `B` can be reached
from `A` by the two moves. -/
theorem count_the_sets :
    ({B | Arises ∅ B}.ncard = 2 ∧ {B | Arises fractions B}.ncard = 4 ∧
      {B | Arises ({x | 0 ≤ x ∧ x < 1} ∪ {2}) B}.ncard = 8) ∧
    -- the sets of the explanation
    {B | Arises ∅ B} = {∅, univ} ∧
    add fractions = univ ∧ add fractionsᶜ = univ ∧
    {B | Arises fractions B} = {fractions, fractionsᶜ, univ, ∅} ∧
    ∀ B, Arises third B ↔ B ∈ [third, third ∪ {1}, Ioo 0 1, Icc 0 1] ∨
      Bᶜ ∈ [third, third ∪ {1}, Ioo 0 1, Icc 0 1] := by
  have q0 : (0 : ℝ) ∈ fractions := ⟨0, Rat.cast_zero⟩
  have q2 : √2 ∉ fractions := irrational_sqrt_two
  refine ⟨⟨?_, ?_, (count seven_third four_nodup four_bounded).trans rfl⟩, arises_empty,
    by rw [add_eq, closure_fractions], by rw [add_eq, closure_others], arises_fractions,
    fun B => ?_⟩
  · rw [arises_empty]
    exact ncard_pair empty_ne_univ
  · have n : [fractions, fractionsᶜ, univ, ∅].Nodup := by
      have key {S T : Set ℝ} (x : ℝ) (h : ¬ (x ∈ S ↔ x ∈ T)) : S ≠ T := fun e => h (by rw [e])
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨key 0 ?_, key √2 ?_, key 0 ?_⟩, ⟨key 0 ?_, key √2 ?_⟩, key 0 ?_⟩ <;> simp [q0, q2]
    have e : {B | Arises fractions B} = {B | B ∈ [fractions, fractionsᶜ, univ, ∅]} := by
      rw [arises_fractions]
      ext B
      simp
    rw [e, ncard_list n]
    rfl
  · refine (arises_list seven_third B).trans ?_
    rw [List.mem_append, List.mem_map]
    refine or_congr Iff.rfl ⟨?_, fun h => ⟨Bᶜ, h, compl_compl B⟩⟩
    rintro ⟨C, hC, rfl⟩
    rwa [compl_compl]

end Arche.Drills.Items.FromOutside
