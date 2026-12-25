import Arche.Lessons.First.W1Maps.Composite
import Arche.Lessons.First.W1Maps.Problems
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.set.maps.composite.the-way-back.yaml`.

In `g ∘ f` the map `f` is applied first. "`g` undoes `f` afterwards" is `g ∘ f = id`. For a natural
number and for an integer `n / 2` is half of `n`, rounded down. `Nat.card X` is the number of elements
of a finite set `X`, and `0` for an infinite one.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.TheWayBack

open Function
open Arche.Lessons.First.W1Maps

/-! ### How many arrows arrive? -/

/-- How many of the numbers from `1` to `10` have a square with the last digit `d`. -/
def arrivals (d : ℕ) : ℕ := ((Finset.Icc 1 10).filter fun n : ℕ => n ^ 2 % 10 = d).card

/-- The last digit of the square, as a map from the numbers `1` to `10` to the set of all ten digits. -/
def lastDigit (n : Finset.Icc 1 10) : Fin 10 := ⟨(n : ℕ) ^ 2 % 10, Nat.mod_lt _ (by decide)⟩

/-- Drill `dev.set.maps.composite.the-way-back/last-digits`. The digits `0, 1, 2, 5, 6` are reached from
`1, 2, 0, 1, 2` of the ten numbers. The squares and their last digits are those of the explanation, and
the map to the set of all ten digits is neither injective nor surjective. -/
theorem last_digits :
    (arrivals 0 = 1 ∧ arrivals 1 = 2 ∧ arrivals 2 = 0 ∧ arrivals 5 = 1 ∧ arrivals 6 = 2) ∧
    (List.range' 1 10).map (fun n => n ^ 2) = [1, 4, 9, 16, 25, 36, 49, 64, 81, 100] ∧
    (List.range' 1 10).map (fun n => n ^ 2 % 10) = [1, 4, 9, 6, 5, 6, 9, 4, 1, 0] ∧
    ¬ Injective lastDigit ∧ ¬ Surjective lastDigit := by
  refine ⟨by decide, by decide, by decide, fun h => ?_, fun h => ?_⟩
  · have e := @h ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide)
    exact absurd e (by decide)
  · exact absurd (h 2) (by decide)

/-- Drill `dev.set.maps.composite.the-way-back/which-surjective`. The successor is not surjective on the
natural numbers, because nothing is sent to `0`, and it is surjective on the integers. The absolute
value from the integers to the natural numbers is surjective, since `m` is sent to `m`. The square is
not, because nothing is sent to `2`. (`Int.natAbs n` is `|n|` as a natural number, and
`Int.natAbs (n ^ 2)` is `n ^ 2` as a natural number, as the last part says.) -/
theorem which_surjective :
    (¬ Surjective (fun n : ℕ => n + 1) ∧ ¬ ∃ n : ℕ, n + 1 = 0) ∧
    Surjective (fun n : ℤ => n + 1) ∧
    (Surjective (fun n : ℤ => n.natAbs) ∧ ∀ m : ℕ, (m : ℤ).natAbs = m) ∧
    (¬ Surjective (fun n : ℤ => (n ^ 2).natAbs) ∧ ¬ ∃ n : ℤ, n ^ 2 = 2) ∧
    ∀ n : ℤ, (n.natAbs : ℤ) = |n| ∧ ((n ^ 2).natAbs : ℤ) = n ^ 2 := by
  have sq : ¬ ∃ n : ℤ, n ^ 2 = 2 := by
    rintro ⟨n, hn⟩
    have h1 : n < 2 := by nlinarith
    have h2 : -2 < n := by nlinarith
    interval_cases n <;> omega
  have val : ∀ n : ℤ, ((n ^ 2).natAbs : ℤ) = n ^ 2 := fun n => Int.natAbs_of_nonneg (sq_nonneg n)
  refine ⟨⟨fun h => ?_, by omega⟩, fun m => ⟨m - 1, by simp⟩,
    ⟨fun m => ⟨m, Int.natAbs_natCast m⟩, Int.natAbs_natCast⟩, ⟨fun h => ?_, sq⟩,
    fun n => ⟨Int.natCast_natAbs n, val n⟩⟩
  · obtain ⟨n, hn⟩ := h 0
    exact Nat.succ_ne_zero n hn
  · obtain ⟨n, hn⟩ := h 2
    refine sq ⟨n, ?_⟩
    rw [← val n, show (n ^ 2).natAbs = 2 from hn]
    rfl

/-! ### How many ways back? -/

/-- The ways back along `f`: the maps `g` with `g (f x) = x` for all `x`. -/
abbrev WaysBack {X Y : Type*} (f : X → Y) := {g : Y → X // ∀ x, g (f x) = x}

/-- For an injective map between finite sets with `m` and `n` elements there are `n - m` elements that
are not values, and `m ^ (n - m)` ways back. -/
theorem card_waysBack {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) (hf : Injective f) :
    Nat.card {y : Y // y ∉ Set.range f} = Nat.card Y - Nat.card X ∧
      Nat.card (WaysBack f) = Nat.card X ^ (Nat.card Y - Nat.card X) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  constructor
  · have image : Fintype.card {y : Y // y ∈ Set.range f} = Fintype.card X :=
      (Fintype.card_congr (Equiv.ofInjective f hf)).symm
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl, image]
  · have e : WaysBack f ≃ {r : Y → X // r ∘ f = id} :=
      Equiv.subtypeEquivRight fun _ => funext_iff.symm
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card]
    exact Problems.card_left f hf

/-- Drill `dev.set.maps.composite.the-way-back/count-ways-back`. For every injective map `f : X → Y` the
number of maps `g` with `g (f x) = x` for all `x` is `8`, `3`, `1`, `1` when `X` and `Y` have `2` and
`5`, `3` and `4`, `1` and `7`, `4` and `4` elements. The elements of `Y` that are not values number `3`,
`1`, `6`, `0`. In each case there is such an injective map. -/
theorem count_ways_back :
    (∀ (X Y : Type*) (f : X → Y), Injective f →
      (Nat.card X = 2 → Nat.card Y = 5 →
        Nat.card (WaysBack f) = 8 ∧ Nat.card {y : Y // y ∉ Set.range f} = 3) ∧
      (Nat.card X = 3 → Nat.card Y = 4 →
        Nat.card (WaysBack f) = 3 ∧ Nat.card {y : Y // y ∉ Set.range f} = 1) ∧
      (Nat.card X = 1 → Nat.card Y = 7 →
        Nat.card (WaysBack f) = 1 ∧ Nat.card {y : Y // y ∉ Set.range f} = 6) ∧
      (Nat.card X = 4 → Nat.card Y = 4 →
        Nat.card (WaysBack f) = 1 ∧ Nat.card {y : Y // y ∉ Set.range f} = 0)) ∧
    (∃ f : Fin 2 → Fin 5, Injective f) ∧ (∃ f : Fin 3 → Fin 4, Injective f) ∧
    (∃ f : Fin 1 → Fin 7, Injective f) ∧ ∃ f : Fin 4 → Fin 4, Injective f := by
  refine ⟨fun X Y f hf => ?_, ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩,
    ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩,
    ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩, ⟨id, injective_id⟩⟩
  have key : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.card X = m → Nat.card Y = n →
      Nat.card (WaysBack f) = m ^ (n - m) ∧ Nat.card {y : Y // y ∉ Set.range f} = n - m := by
    rintro m n hm hn rfl rfl
    have := Nat.finite_of_card_ne_zero hm
    have := Nat.finite_of_card_ne_zero hn
    exact (card_waysBack f hf).symm
  exact ⟨key 2 5 (by decide) (by decide), key 3 4 (by decide) (by decide),
    key 1 7 (by decide) (by decide), key 4 4 (by decide) (by decide)⟩

/-- The second map of `which-undo-tripling`: `m - 2` for `m ≥ 2`, and `0` for `0` and `1`. -/
def minusTwo (m : ℕ) : ℕ := if 2 ≤ m then m - 2 else 0

/-- The third map of `which-undo-tripling`: a third of `m` if `3` divides `m`, and `5` if not. -/
def thirdOrFive (m : ℕ) : ℕ := if 3 ∣ m then m / 3 else 5

/-- Drill `dev.set.maps.composite.the-way-back/which-undo-tripling`. A third rounded down, a third
rounded up, and a third or `5` undo `n ↦ 3n`. The map `m ↦ m - 2` does not: it is right for `n = 0` and
`n = 1`, and wrong at `m = 6`, where it gives `4`. The thirds that are rounded are rational numbers. -/
theorem which_undo_tripling :
    (∀ n : ℕ, ⌊((3 * n : ℕ) : ℚ) / 3⌋₊ = n) ∧
    (¬ (∀ n : ℕ, minusTwo (3 * n) = n) ∧
      minusTwo (3 * 0) = 0 ∧ minusTwo (3 * 1) = 1 ∧ minusTwo 6 = 4) ∧
    (∀ n : ℕ, thirdOrFive (3 * n) = n) ∧
    (∀ n : ℕ, ⌈((3 * n : ℕ) : ℚ) / 3⌉₊ = n) := by
  have third (n : ℕ) : ((3 * n : ℕ) : ℚ) / 3 = n := by push_cast; ring
  refine ⟨fun n => ?_, ⟨fun h => absurd (h 2) (by decide), by decide, by decide, by decide⟩,
    fun n => by simp [thirdOrFive], fun n => ?_⟩
  · rw [third, Nat.floor_natCast]
  · rw [third, Nat.ceil_natCast]

/-! ### One side or both? -/

/-- Drill `dev.set.maps.composite.the-way-back/other-side`. The second line follows from the first, by
putting in `x = g y`. The third line does not follow from `g ∘ f = id`. The last line would follow from
the third. The claim itself is false: for doubling `f` and halving `g`, rounded down, on the natural
numbers `g (f x) = x` for all `x`, but `f (g 1) = 0`. -/
theorem other_side :
    (∀ (X Y : Type*) (f : X → Y) (g : Y → X), g ∘ f = id →
      ∀ (y : Y) (x : X), x = g y → f x = f (g y)) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (g : Y → X), g ∘ f = id → ∀ y, f (g y) = y) ∧
    (∀ (X Y : Type*) (f : X → Y) (g : Y → X), (∀ y, f (g y) = y) → f ∘ g = id) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (g : Y → X), g ∘ f = id → f ∘ g = id) ∧
    (∀ x : ℕ, 2 * x / 2 = x) ∧ 2 * (1 / 2) = 0 := by
  have half : (fun n : ℕ => n / 2) ∘ (fun n : ℕ => 2 * n) = id := by
    funext n; simp
  refine ⟨fun X Y f g _ y x h => by rw [h], fun H => ?_, fun X Y f g h => funext h, fun H => ?_,
    fun x => by omega, by decide⟩
  · exact absurd (H ℕ ℕ _ _ half 1) (by decide)
  · exact absurd (congrFun (H ℕ ℕ _ _ half) 1) (by decide)

/-- Drill `dev.set.maps.composite.the-way-back/twice-is-nothing`. For every set `X`, a map `f : X → X`
with `f (f x) = x` for all `x` is injective and surjective. Examples are `n ↦ -n` on the integers, the
reflection of the real line in a point `a`, and the reflection of the plane in the first axis. -/
theorem twice_is_nothing :
    (∀ (X : Type*) (f : X → X), (∀ x, f (f x) = x) → Bijective f ∧ Injective f ∧ Surjective f) ∧
    (∀ n : ℤ, -(-n) = n) ∧ (∀ a x : ℝ, 2 * a - (2 * a - x) = x) ∧
    ∀ p : ℝ × ℝ, (fun q : ℝ × ℝ => (q.1, -q.2)) ((fun q : ℝ × ℝ => (q.1, -q.2)) p) = p := by
  refine ⟨fun X f h => ?_, neg_neg, fun a x => by ring, fun p => by simp⟩
  have hf : Involutive f := h
  exact ⟨hf.bijective, hf.injective, hf.surjective⟩

/-! ### What can one conclude? -/

/-- Drill `dev.set.maps.composite.the-way-back/which-follow`. If `g ∘ f` is injective and `f` is
surjective, then `f` is bijective and `g` is injective, for all sets; with an inverse `k` of `f` one has
`g = (g ∘ f) ∘ k`. That `g` or `g ∘ f` is surjective does not follow: if `X` and `Y` have one element
and `Z` has two, all maps satisfy the assumptions, and neither `g` nor `g ∘ f` is surjective. -/
theorem which_follow :
    (∀ (X Y Z : Type*) (f : X → Y) (g : Y → Z), Injective (g ∘ f) → Surjective f →
      Bijective f ∧ Injective g ∧ ∀ k : Y → X, f ∘ k = id → g = (g ∘ f) ∘ k) ∧
    (¬ ∀ (X Y Z : Type) (f : X → Y) (g : Y → Z), Injective (g ∘ f) → Surjective f →
      Surjective g) ∧
    (¬ ∀ (X Y Z : Type) (f : X → Y) (g : Y → Z), Injective (g ∘ f) → Surjective f →
      Surjective (g ∘ f)) ∧
    ∀ (f : Fin 1 → Fin 1) (g : Fin 1 → Fin 2),
      Injective (g ∘ f) ∧ Surjective f ∧ ¬ Surjective g ∧ ¬ Surjective (g ∘ f) := by
  have ex : ∀ (f : Fin 1 → Fin 1) (g : Fin 1 → Fin 2),
      Injective (g ∘ f) ∧ Surjective f ∧ ¬ Surjective g ∧ ¬ Surjective (g ∘ f) := by decide
  refine ⟨fun X Y Z f g h hf => ⟨⟨Composite.first_injective h, hf⟩, Composite.last_injective h hf,
    fun k hk => by rw [comp_assoc, hk, comp_id]⟩, fun H => ?_, fun H => ?_, ex⟩
  · obtain ⟨h1, h2, h3, -⟩ := ex id fun _ => 0
    exact h3 (H _ _ _ _ _ h1 h2)
  · obtain ⟨h1, h2, -, h4⟩ := ex id fun _ => 0
    exact h4 (H _ _ _ _ _ h1 h2)

/-- Halving with rounding down takes every value exactly twice, at `2k` and at `2k + 1`. -/
theorem halving_twice (k : ℕ) : {n : ℕ | n / 2 = k}.ncard = 2 := by
  have e : {n : ℕ | n / 2 = k} = {2 * k, 2 * k + 1} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [e, Set.ncard_pair (by omega)]

/-- Drill `dev.set.maps.composite.the-way-back/three-steps`. If `h ∘ g ∘ f` is bijective, `f` is
injective, for every set and all maps. Neither `g` nor `h` need be injective, so each of the other three
options is wrong: for `f n = 4n` and halving with rounding down for both `g` and `h`, on the natural
numbers, `h (g (f n)) = n`, and `g` and `h` take every value exactly twice. -/
theorem three_steps :
    (∀ (X : Type*) (f g h : X → X), Bijective (h ∘ g ∘ f) → Injective f) ∧
    (¬ ∀ (X : Type) (f g h : X → X), Bijective (h ∘ g ∘ f) → Injective g) ∧
    (¬ ∀ (X : Type) (f g h : X → X), Bijective (h ∘ g ∘ f) → Injective h) ∧
    (∀ n : ℕ, 4 * n / 2 / 2 = n) ∧ (∀ k : ℕ, {n : ℕ | n / 2 = k}.ncard = 2) := by
  have quarter : ∀ n : ℕ, 4 * n / 2 / 2 = n := fun n => by omega
  have bij : Bijective ((fun n : ℕ => n / 2) ∘ (fun n : ℕ => n / 2) ∘ fun n : ℕ => 4 * n) := by
    rw [show (fun n : ℕ => n / 2) ∘ (fun n : ℕ => n / 2) ∘ (fun n : ℕ => 4 * n) = id from
      funext quarter]
    exact bijective_id
  have half : ¬ Injective fun n : ℕ => n / 2 := fun h => absurd (@h 0 1 rfl) (by decide)
  refine ⟨fun X f g h b => ?_, fun H => half (H ℕ _ _ _ bij), fun H => half (H ℕ _ _ _ bij),
    quarter, halving_twice⟩
  exact Composite.first_injective (g := h ∘ g) b.injective

/-! ### Counting instead of looking -/

/-- Drill `dev.set.maps.composite.the-way-back/how-many-maps`. A set `X` with three elements has `27`
maps to itself, `6` of them injective, `6` of them surjective, and these are the same six. From a set
with two elements to `X` no map is surjective. (The elements `1, 2, 3` are `0, 1, 2` here.) -/
theorem how_many_maps :
    Fintype.card (Fin 3 → Fin 3) = 27 ∧
    Fintype.card {f : Fin 3 → Fin 3 // Injective f} = 6 ∧
    Fintype.card {f : Fin 3 → Fin 3 // Surjective f} = 6 ∧
    Fintype.card {f : Fin 2 → Fin 3 // Surjective f} = 0 ∧
    ∀ f : Fin 3 → Fin 3, Injective f ↔ Surjective f := by
  refine ⟨by simp, by decide, by decide, by decide, fun f => Finite.injective_iff_surjective⟩

/-- On `X` one side suffices: whatever `f` and `g` are, `g ∘ f = id` implies `f ∘ g = id`. -/
def OneSideSuffices (X : Type*) : Prop := ∀ f g : X → X, g ∘ f = id → f ∘ g = id

/-- On a finite set one side suffices. -/
theorem oneSide_of_finite (X : Type*) [Finite X] : OneSideSuffices X := by
  intro f g h
  have hf : Injective f := LeftInverse.injective (congrFun h)
  have hs : Surjective f := Finite.surjective_of_injective hf
  funext y
  obtain ⟨x, rfl⟩ := hs y
  exact congrArg f (congrFun h x)

/-- Drill `dev.set.maps.composite.the-way-back/one-side-suffices`. One side suffices on every finite set,
so on the letters of an alphabet and on every set with a million elements. It does not suffice on the
natural numbers or on the integers. In both, halving with rounding down undoes doubling afterwards, but
halving and then doubling sends `1` to `0`. -/
theorem one_side_suffices :
    (∀ (X : Type*) [Finite X], OneSideSuffices X) ∧
    ¬ OneSideSuffices ℕ ∧
    (∀ X : Type*, Nat.card X = 1000000 → OneSideSuffices X) ∧
    ¬ OneSideSuffices ℤ ∧
    ((∀ n : ℕ, 2 * n / 2 = n) ∧ 2 * ((1 : ℕ) / 2) = 0) ∧
    ((∀ n : ℤ, 2 * n / 2 = n) ∧ 2 * ((1 : ℤ) / 2) = 0) := by
  refine ⟨fun X _ => oneSide_of_finite X, fun H => ?_, fun X hX => ?_, fun H => ?_,
    ⟨fun n => by omega, by decide⟩, ⟨fun n => by omega, by decide⟩⟩
  · have e := H (fun n => 2 * n) (fun n => n / 2) (funext fun n => by simp)
    exact absurd (congrFun e 1) (by decide)
  · have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
    exact oneSide_of_finite X
  · have e := H (fun n => 2 * n) (fun n => n / 2) (funext fun n => by simp)
    exact absurd (congrFun e 1) (by decide)

end Arche.Drills.Items.TheWayBack
