import Arche.Lessons.First.W2Closure.Adjoint
import Mathlib.Data.ENat.Lattice
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! # Coffees, inverse images and implications

Atom: `alg.closure.eg-best-answers`. The natural numbers with a greatest element are `ℕ∞`. -/

namespace Arche.Lessons.First.W2Closure.BestAnswers
open Adjoint
universe u v

/-! ## Coffees -/

/-- The price of `x` coffees at three euros. -/
noncomputable def price (x : ℕ∞) : ℕ∞ := 3 * x

/-- Division by `3` with rounding down, and `∞` for `∞`. -/
def coffees : ℕ∞ → ℕ∞
  | none => ⊤
  | some n => ((n / 3 : ℕ) : ℕ∞)

lemma coffees_top : coffees ⊤ = ⊤ := rfl
lemma coffees_nat (n : ℕ) : coffees n = ((n / 3 : ℕ) : ℕ∞) := rfl

lemma price_top : price ⊤ = ⊤ := ENat.mul_top (by norm_num)
lemma price_nat (n : ℕ) : price n = ((3 * n : ℕ) : ℕ∞) := by simp [price]

/-- `3x ≤ y` if and only if `x ≤ g(y)`. -/
lemma price_le (x y : ℕ∞) : price x ≤ y ↔ x ≤ coffees y := by
  induction y using ENat.recTopCoe with
  | top => simp [coffees_top]
  | coe n =>
    induction x using ENat.recTopCoe with
    | top => simp [price_top, coffees_nat]
    | coe m =>
      rw [price_nat, coffees_nat, Nat.cast_le, Nat.cast_le]
      omega

/-- The price with one euro extra for each order. -/
noncomputable def price' (x : ℕ∞) : ℕ∞ := price x + 1

lemma price'_not_le (x : ℕ∞) : ¬ price' x ≤ 0 := by simp [price']

lemma price'_zero : price' 0 = 1 := by simp [price', price]

/-- The supremum of the empty set is `0`, and it is not preserved. -/
lemma empty_fails : ¬ IsLUB (price' '' ∅) (price' (sSup ∅)) := by
  rw [Set.image_empty, isLUB_empty_iff, sSup_empty]
  exact fun h => price'_not_le ⊥ (h 0)

/-- All other suprema are preserved. -/
lemma nonempty_works {S : Set ℕ∞} (hS : S.Nonempty) : IsLUB (price' '' S) (price' (sSup S)) := by
  have h := preserves price_le S
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_left (h.1 ⟨x, hx, rfl⟩) 1
  · intro y hy
    obtain ⟨x₀, hx₀⟩ := hS
    have h1 : 1 ≤ y := le_trans le_add_self (hy ⟨x₀, hx₀, rfl⟩)
    obtain ⟨z, rfl⟩ := exists_add_of_le h1
    rw [add_comm] at hy ⊢
    refine add_le_add_left (h.2 ?_) 1
    rintro _ ⟨x, hx, rfl⟩
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp (hy ⟨x, hx, rfl⟩)

/-! ## Inverse images -/

section images
variable {X : Type u} {Y : Type v} (h : X → Y)

/-- `h_*(A)`: the `y` all of whose preimages lie in `A`. -/
def lower (A : Set X) : Set Y := {y | ∀ x, h x = y → x ∈ A}

lemma image_le (A : Set X) (B : Set Y) : h '' A ⊆ B ↔ A ⊆ h ⁻¹' B :=
  ⟨fun k x hx => k ⟨x, hx, rfl⟩, by rintro k _ ⟨x, hx, rfl⟩; exact k hx⟩

lemma preimage_le (B : Set Y) (A : Set X) : h ⁻¹' B ⊆ A ↔ B ⊆ lower h A :=
  ⟨by rintro k _ hy x rfl; exact k hy, fun k x hx => k hx x rfl⟩

/-- The inverse image has a best answer, so it preserves unions. -/
lemma preimage_union (𝓑 : Set (Set Y)) : h ⁻¹' ⋃₀ 𝓑 = ⋃₀ ((h ⁻¹' ·) '' 𝓑) :=
  (preserves (f := fun B => h ⁻¹' B) (preimage_le h) 𝓑).unique (isLUB_sSup _)

/-- The inverse image is a best answer, so it preserves intersections: `A` lies in both sides for
the same sets `A`. -/
lemma preimage_inter (𝓑 : Set (Set Y)) : h ⁻¹' ⋂₀ 𝓑 = ⋂₀ ((h ⁻¹' ·) '' 𝓑) := by
  refine eq_of_forall_le_iff fun A => ?_
  calc A ⊆ h ⁻¹' ⋂₀ 𝓑 ↔ h '' A ⊆ ⋂₀ 𝓑 := (image_le h A _).symm
    _ ↔ ∀ B ∈ 𝓑, h '' A ⊆ B := Set.subset_sInter_iff
    _ ↔ ∀ B ∈ 𝓑, A ⊆ h ⁻¹' B := forall₂_congr fun B _ => image_le h A B
    _ ↔ A ⊆ ⋂₀ ((h ⁻¹' ·) '' 𝓑) := by rw [Set.subset_sInter_iff, Set.forall_mem_image]

end images

/-! ## Implications -/

lemma implication {X : Type u} (A B C : Set X) : C ∩ A ⊆ B ↔ C ⊆ Aᶜ ∪ B := by
  constructor
  · intro h x hx
    by_cases hA : x ∈ A
    · exact .inr (h ⟨hx, hA⟩)
    · exact .inl hA
  · rintro h x ⟨hx, hA⟩
    exact (h hx).resolve_left fun k => k hA

lemma implication_set {X : Type u} (A B : Set X) : Aᶜ ∪ B = {x | x ∈ A → x ∈ B} :=
  Set.ext fun _ => imp_iff_not_or.symm

/-! ## Why completeness is needed -/

/-- The inclusion `ℚ → ℝ` preserves all suprema that exist in `ℚ`. -/
lemma cast_isLUB {S : Set ℚ} {s : ℚ} (h : IsLUB S s) :
    IsLUB ((fun x : ℚ => (x : ℝ)) '' S) (s : ℝ) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact Rat.cast_le.mpr (h.1 hx)
  · intro y hy
    by_contra k
    -- a rational number `q` between `y` and `s` would be a smaller upper bound
    obtain ⟨q, hq, hqs⟩ := exists_rat_btwn (not_le.mp k)
    have : q ∈ upperBounds S := fun x hx =>
      Rat.cast_le.mp ((hy ⟨x, hx, rfl⟩ : (x : ℝ) ≤ y).trans hq.le)
    exact absurd (h.2 this) (not_le.mpr (Rat.cast_lt.mp hqs))

/-- The rational numbers up to `√2` have no supremum in `ℚ`. -/
lemma no_supremum (s : ℚ) : ¬ IsLUB {x : ℚ | (x : ℝ) ≤ √2} s := by
  intro h
  rcases lt_trichotomy (s : ℝ) √2 with k | k | k
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn k
    exact absurd (h.1 h2.le) (not_le.mpr (Rat.cast_lt.mp h1))
  · exact irrational_sqrt_two ⟨s, k⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn k
    have : q ∈ upperBounds {x : ℚ | (x : ℝ) ≤ √2} := fun x hx =>
      Rat.cast_le.mp ((show (x : ℝ) ≤ √2 from hx).trans h1.le)
    exact absurd (h.2 this) (not_le.mpr (Rat.cast_lt.mp h2))

/-- `alg.closure.eg-best-answers`, all four parts. -/
theorem eg_best_answers :
    -- coffees
    ((price ⊤ = ⊤ ∧ ∀ n : ℕ, price n = ((3 * n : ℕ) : ℕ∞)) ∧
      (∀ S : Set ℕ∞, IsLUB (price '' S) (price (sSup S))) ∧
      (coffees ⊤ = ⊤ ∧ ∀ n : ℕ, coffees n = ((n / 3 : ℕ) : ℕ∞)) ∧
      (∀ y, IsGreatest {x | price x ≤ y} (coffees y)) ∧
      ∀ x y, price x ≤ y ↔ x ≤ coffees y) ∧
    -- one euro extra
    ((∀ x, price' x = price x + 1) ∧ (∀ x, ¬ price' x ≤ 0) ∧
      (¬ ∃ g : ℕ∞ → ℕ∞, ∀ x y, price' x ≤ y ↔ x ≤ g y) ∧
      sSup (∅ : Set ℕ∞) = 0 ∧ price' 0 = 1 ∧ ¬ IsLUB (price' '' ∅) (price' (sSup ∅)) ∧
      ∀ S : Set ℕ∞, S.Nonempty → IsLUB (price' '' S) (price' (sSup S))) ∧
    -- inverse images
    (∀ (X : Type u) (Y : Type v) (h : X → Y),
      (∀ A B, h '' A ⊆ B ↔ A ⊆ h ⁻¹' B) ∧
      (∀ A B, h ⁻¹' B ⊆ A ↔ B ⊆ {y | ∀ x, h x = y → x ∈ A}) ∧
      (∀ 𝓑 : Set (Set Y), h ⁻¹' ⋃₀ 𝓑 = ⋃₀ ((h ⁻¹' ·) '' 𝓑)) ∧
      ∀ 𝓑 : Set (Set Y), h ⁻¹' ⋂₀ 𝓑 = ⋂₀ ((h ⁻¹' ·) '' 𝓑)) ∧
    -- implications
    (∀ (X : Type u) (A B : Set X), (∀ C, C ∩ A ⊆ B ↔ C ⊆ Aᶜ ∪ B) ∧
      Aᶜ ∪ B = {x | x ∈ A → x ∈ B} ∧ IsGreatest {C | C ∩ A ⊆ B} (Aᶜ ∪ B)) ∧
    -- the rational numbers
    ((∀ (S : Set ℚ) (s : ℚ), IsLUB S s → IsLUB ((fun x : ℚ => (x : ℝ)) '' S) (s : ℝ)) ∧
      (¬ ∃ m, IsGreatest {x : ℚ | (x : ℝ) ≤ √2} m) ∧
      (¬ ∃ s, IsLUB {x : ℚ | (x : ℝ) ≤ √2} s) ∧
      ¬ ∃ g : ℝ → ℚ, ∀ (x : ℚ) (y : ℝ), (x : ℝ) ≤ y ↔ x ≤ g y) := by
  have none : ¬ ∃ m, IsGreatest {x : ℚ | (x : ℝ) ≤ √2} m := fun ⟨m, hm⟩ => no_supremum m hm.isLUB
  refine ⟨⟨⟨price_top, price_nat⟩, preserves price_le, ⟨coffees_top, coffees_nat⟩,
      greatest price_le, price_le⟩,
    ⟨fun _ => rfl, price'_not_le, fun ⟨g, hg⟩ => price'_not_le _ ((hg (g 0) 0).mpr le_rfl),
      sSup_empty, price'_zero, empty_fails, fun _ => nonempty_works⟩,
    fun X Y h => ⟨image_le h, fun A B => preimage_le h B A, preimage_union h, preimage_inter h⟩,
    fun X A B => ⟨implication A B, implication_set A B,
      (implication A B _).mpr subset_rfl, fun C hC => (implication A B C).mp hC⟩,
    fun _ _ => cast_isLUB, none, fun ⟨s, hs⟩ => no_supremum s hs, fun ⟨g, hg⟩ => none ⟨g √2, ?_⟩⟩
  exact ⟨(hg _ _).mpr le_rfl, fun x hx => (hg _ _).mp hx⟩

end Arche.Lessons.First.W2Closure.BestAnswers
