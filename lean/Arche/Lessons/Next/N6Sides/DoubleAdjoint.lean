import Mathlib.Order.Int.LeastGreatest
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
Upper adjoints of monotone maps, and what comes after them: cat.sides.double-adjoint.proof,
cat.sides.false-return.witness and x.cat.sides.strings.solution.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Sides.DoubleAdjoint

universe u v

/-- `g` is the upper adjoint of `f`, and `f` a lower adjoint of `g`: both maps are monotone, and
`f x ≤ y` is equivalent to `x ≤ g y`. -/
def Adj {A : Type u} {B : Type v} [Preorder A] [Preorder B] (f : A → B) (g : B → A) : Prop :=
  Monotone f ∧ Monotone g ∧ ∀ x y, f x ≤ y ↔ x ≤ g y

section General

variable {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B]

/-- `g y` is the greatest `x` with `f x ≤ y`. -/
theorem greatest {f : A → B} {g : B → A} (h : Adj f g) (y : B) :
    IsGreatest {x | f x ≤ y} (g y) :=
  ⟨(h.2.2 _ _).2 le_rfl, fun _ hx => (h.2.2 _ _).1 hx⟩

/-- `f x` is the least `y` with `x ≤ g y`. -/
theorem least {f : A → B} {g : B → A} (h : Adj f g) (x : A) :
    IsLeast {y | x ≤ g y} (f x) :=
  ⟨(h.2.2 _ _).1 le_rfl, fun _ hy => (h.2.2 _ _).2 hy⟩

/-- There is at most one upper adjoint. -/
theorem upper_unique {f : A → B} {g g' : B → A} (h : Adj f g) (h' : Adj f g') : g' = g :=
  funext fun y => (greatest h' y).unique (greatest h y)

/-- There is at most one lower adjoint. -/
theorem lower_unique {f f' : A → B} {g : B → A} (h : Adj f g) (h' : Adj f' g) : f' = f :=
  funext fun x => (least h' x).unique (least h x)

theorem upper_iff {f : A → B} {g : B → A} (h : Adj f g) (g' : B → A) : Adj f g' ↔ g' = g :=
  ⟨upper_unique h, fun e => e ▸ h⟩

theorem lower_iff {f : A → B} {g : B → A} (h : Adj f g) (f' : A → B) : Adj f' g ↔ f' = f :=
  ⟨lower_unique h, fun e => e ▸ h⟩

end General

/-! ### Maps of the integers: cat.sides.double-adjoint -/

/-- The map takes arbitrarily large and arbitrarily small values. -/
def Unbounded (f : ℤ → ℤ) : Prop := (∀ N, ∃ x, N ≤ f x) ∧ ∀ N, ∃ x, f x ≤ N

/-- Step 1. There is an upper adjoint if and only if every set `{x | f x ≤ y}` has a greatest
element. -/
theorem adjoint_iff_greatest {f : ℤ → ℤ} (hf : Monotone f) :
    (∃ g, Adj f g) ↔ ∀ y, ∃ m, IsGreatest {x | f x ≤ y} m := by
  constructor
  · rintro ⟨g, hg⟩ y
    exact ⟨g y, greatest hg y⟩
  · intro h
    choose g hg using h
    refine ⟨g, hf, fun y y' hy => (hg y').2 ((hg y).1.trans hy), fun x y => ?_⟩
    exact ⟨fun hx => (hg y).2 hx, fun hx => (hf hx).trans (hg y).1⟩

/-- Step 1. A set of integers that contains with `x` all smaller integers has a greatest element
if and only if it is neither empty nor everything. -/
theorem greatest_iff {S : Set ℤ} (hS : ∀ x ∈ S, ∀ z ≤ x, z ∈ S) :
    (∃ m, IsGreatest S m) ↔ S.Nonempty ∧ ∃ b, b ∉ S := by
  constructor
  · rintro ⟨m, hm, hm'⟩
    exact ⟨⟨m, hm⟩, m + 1, fun h => by have := hm' h; omega⟩
  · rintro ⟨hne, b, hb⟩
    obtain ⟨m, hm, hm'⟩ := Int.exists_greatest_of_bdd (P := fun x => x ∈ S)
      ⟨b, fun z hz => le_of_not_ge fun h => hb (hS z hz b h)⟩ hne
    exact ⟨m, hm, hm'⟩

/-- Step 1, the criterion. -/
theorem adjoint_iff {f : ℤ → ℤ} (hf : Monotone f) : (∃ g, Adj f g) ↔ Unbounded f := by
  have key : ∀ y, (∃ m, IsGreatest {x | f x ≤ y} m) ↔ (∃ x, f x ≤ y) ∧ ∃ x, ¬ f x ≤ y :=
    fun y => greatest_iff fun x hx z hz => (hf hz).trans hx
  rw [adjoint_iff_greatest hf]
  constructor
  · intro h
    refine ⟨fun N => ?_, fun N => ((key N).1 (h N)).1⟩
    obtain ⟨x, hx⟩ := ((key N).1 (h N)).2
    exact ⟨x, (not_le.1 hx).le⟩
  · intro h y
    refine (key y).2 ⟨h.2 y, ?_⟩
    obtain ⟨x, hx⟩ := h.1 (y + 1)
    exact ⟨x, by omega⟩

/-- Step 1. The upper adjoint takes arbitrarily large and arbitrarily small values:
`g (f x) ≥ x` and `g (f x - 1) < x`. -/
theorem adjoint_unbounded {f g : ℤ → ℤ} (h : Adj f g) : Unbounded g := by
  have h1 : ∀ x, x ≤ g (f x) := fun x => (h.2.2 _ _).1 le_rfl
  have h2 : ∀ x, g (f x - 1) < x := fun x =>
    not_le.1 fun hx => by have := (h.2.2 _ _).2 hx; omega
  exact ⟨fun N => ⟨f N, h1 N⟩, fun N => ⟨f N - 1, (h2 N).le⟩⟩

/-- Step 1. One can go on without end. -/
theorem endless {f : ℤ → ℤ} (hf : Monotone f) (hu : Unbounded f) :
    ∃ s : ℕ → ℤ → ℤ, s 0 = f ∧ ∀ n, Adj (s n) (s (n + 1)) := by
  have next : ∀ a : {a : ℤ → ℤ // Monotone a ∧ Unbounded a},
      ∃ b : {a : ℤ → ℤ // Monotone a ∧ Unbounded a}, Adj a.1 b.1 := by
    rintro ⟨a, ha, ha'⟩
    obtain ⟨g, hg⟩ := (adjoint_iff ha).2 ha'
    exact ⟨⟨g, hg.2.1, adjoint_unbounded hg⟩, hg⟩
  choose F hF using next
  exact ⟨fun n => (F^[n] ⟨f, hf, hu⟩).1, rfl, fun n => by
    show Adj (F^[n] ⟨f, hf, hu⟩).1 (F^[n + 1] ⟨f, hf, hu⟩).1
    rw [Function.iterate_succ_apply']
    exact hF _⟩

/-- Step 2. The upper adjoint of `g` is `x ↦ f (x + 1) - 1`. -/
theorem second {f g : ℤ → ℤ} (h : Adj f g) : Adj g fun x => f (x + 1) - 1 := by
  refine ⟨h.2.1, fun x y hxy => ?_, fun y x => ?_⟩
  · have := h.1 (show x + 1 ≤ y + 1 by omega)
    show f (x + 1) - 1 ≤ f (y + 1) - 1
    omega
  · calc g y ≤ x ↔ ¬ x + 1 ≤ g y := by omega
      _ ↔ ¬ f (x + 1) ≤ y := by rw [h.2.2]
      _ ↔ y ≤ f (x + 1) - 1 := by omega

/-- Step 3. After `2k` steps one has `x ↦ f (x + k) - k`. -/
theorem even_steps {s : ℕ → ℤ → ℤ} (k : ℕ) (hk : 1 ≤ k)
    (hs : ∀ n < 2 * k, Adj (s n) (s (n + 1))) : s (2 * k) = fun x => s 0 (x + k) - k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := upper_unique (second (hs 0 (by omega))) (hs 1 (by omega))
    simpa using this
  | succ k _ ih =>
    have ih := ih fun n hn => hs n (by omega)
    have h2 := upper_unique (second (hs (2 * k) (by omega))) (hs (2 * k + 1) (by omega))
    show s (2 * k + 1 + 1) = _
    rw [h2, ih]
    funext x
    show s 0 (x + 1 + k) - k - 1 = s 0 (x + (k + 1 : ℕ)) - (k + 1 : ℕ)
    rw [show x + 1 + (k : ℤ) = x + (k + 1 : ℕ) by push_cast; ring]
    push_cast
    ring

/-- `⌊y/2⌋` is the greatest integer that is at most `y/2`, and `2x ≤ y` if and only if
`x ≤ ⌊y/2⌋`. -/
theorem double_halve : Adj (fun x : ℤ => 2 * x) fun y => ⌊(y : ℚ) / 2⌋ := by
  have key : ∀ x y : ℤ, 2 * x ≤ y ↔ x ≤ ⌊(y : ℚ) / 2⌋ := fun x y => by
    have h1 : 2 * x ≤ y ↔ (x : ℚ) ≤ y / 2 := by
      rw [le_div_iff₀ two_pos, mul_comm]
      exact_mod_cast Iff.rfl
    rw [h1, Int.le_floor]
  refine ⟨fun x y h => by show 2 * x ≤ 2 * y; omega, fun y y' h => ?_, key⟩
  exact (key _ _).1 (((key _ _).2 le_rfl).trans h)

/-- Remark. The third step from doubling. -/
theorem double_third : Adj (fun x : ℤ => 2 * x + 1) fun y => ⌊((y : ℚ) - 1) / 2⌋ := by
  have key : ∀ x y : ℤ, 2 * x + 1 ≤ y ↔ x ≤ ⌊((y : ℚ) - 1) / 2⌋ := fun x y => by
    have := double_halve.2.2 x (y - 1)
    push_cast at this
    rw [← this]
    omega
  refine ⟨fun x y h => by show 2 * x + 1 ≤ 2 * y + 1; omega, fun y y' h => ?_, key⟩
  exact (key _ _).1 (((key _ _).2 le_rfl).trans h)

/-- Remark. The steps from `x ↦ 2x`, and one never returns. -/
theorem double_steps {s : ℕ → ℤ → ℤ} (h0 : s 0 = fun x : ℤ => 2 * x)
    (hs : ∀ n, Adj (s n) (s (n + 1))) :
    (s 1 = fun y : ℤ => ⌊(y : ℚ) / 2⌋) ∧ (s 2 = fun x : ℤ => 2 * x + 1) ∧
      (s 3 = fun y : ℤ => ⌊((y : ℚ) - 1) / 2⌋) ∧ (s 4 = fun x : ℤ => 2 * x + 2) ∧
      ∀ n, 1 ≤ n → s n ≠ s 0 := by
  have even : ∀ k : ℕ, s (2 * k) = fun x : ℤ => 2 * x + k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h0
    · rw [even_steps k hk fun n _ => hs n, h0]
      funext x
      ring
  have h2 : s 2 = fun x : ℤ => 2 * x + 1 := by simpa using even 1
  refine ⟨upper_unique double_halve (h0 ▸ hs 0), h2, upper_unique double_third (h2 ▸ hs 2),
    by simpa using even 2, fun n hn e => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have := congrFun e 0
    rw [even k, h0] at this
    simp only at this
    omega
  · -- after an odd number of steps the value at `2 + k` is `1`, which is not even
    have hk := (hs (2 * k)).2.2
    rw [e, h0, even k] at hk
    have h1 := (hk 1 (2 + k)).1 (by show 2 * 1 + (k : ℤ) ≤ 2 + k; omega)
    have h3 := hk (2 * (2 + k)) (2 + k)
    have h4 := h3.2 le_rfl
    simp only at h1 h4
    omega

/-- **cat.sides.double-adjoint.proof.** -/
theorem double_adjoint :
    -- the upper adjoint gives greatest elements, and there is at most one
    (∀ f g : ℤ → ℤ, Adj f g →
      (∀ y, IsGreatest {x | f x ≤ y} (g y)) ∧ ∀ g', Adj f g' → g' = g) ∧
    -- (a)
    (∀ f : ℤ → ℤ, Monotone f →
      ((∃ g, Adj f g) ↔ (∀ N, ∃ x, N ≤ f x) ∧ ∀ N, ∃ x, f x ≤ N)) ∧
    (∀ f g : ℤ → ℤ, Adj f g → (∀ N, ∃ y, N ≤ g y) ∧ ∀ N, ∃ y, g y ≤ N) ∧
    (∀ f : ℤ → ℤ, Monotone f → (∀ N, ∃ x, N ≤ f x) → (∀ N, ∃ x, f x ≤ N) →
      ∃ s : ℕ → ℤ → ℤ, s 0 = f ∧ ∀ n, Adj (s n) (s (n + 1))) ∧
    -- (b)
    (∀ f g : ℤ → ℤ, Adj f g → Adj g fun x => f (x + 1) - 1) ∧
    -- (c)
    (∀ (f : ℤ → ℤ) (s : ℕ → ℤ → ℤ) (k : ℕ), 1 ≤ k → s 0 = f →
      (∀ n < 2 * k, Adj (s n) (s (n + 1))) →
      (s (2 * k) = fun x => f (x + k) - k) ∧ (s (2 * k) = f ↔ ∀ x, f (x + k) = f x + k)) ∧
    -- the remarks
    (∀ s : ℕ → ℤ → ℤ, (s 0 = fun x : ℤ => 2 * x) → (∀ n, Adj (s n) (s (n + 1))) →
      (s 1 = fun y : ℤ => ⌊(y : ℚ) / 2⌋) ∧ (s 2 = fun x : ℤ => 2 * x + 1) ∧
      (s 3 = fun y : ℤ => ⌊((y : ℚ) - 1) / 2⌋) ∧ (s 4 = fun x : ℤ => 2 * x + 2) ∧
      ∀ n, 1 ≤ n → s n ≠ s 0) ∧
    (∀ (c : ℤ) (g h : ℤ → ℤ), Adj (fun x => x + c) g → Adj g h → h = fun x => x + c) := by
  refine ⟨fun f g h => ⟨greatest h, fun g' => upper_unique h⟩, fun f hf => adjoint_iff hf,
    fun f g h => adjoint_unbounded h, fun f hf h1 h2 => endless hf ⟨h1, h2⟩,
    fun f g h => second h, ?_, fun s h0 hs => double_steps h0 hs, ?_⟩
  · rintro f s k hk rfl hs
    have e := even_steps k hk hs
    refine ⟨e, ?_⟩
    rw [e, funext_iff]
    exact forall_congr' fun x => sub_eq_iff_eq_add
  · intro c g h hg hh
    rw [upper_unique (second hg) hh]
    funext x
    ring

/-! ### The claim that fails: cat.sides.false-return -/

/-- **cat.sides.false-return.witness.** Doubling, and halving with rounding down. -/
theorem false_return :
    (¬ ∀ f g : ℤ → ℤ, Monotone f → Monotone g → (∀ x y, f x ≤ y ↔ x ≤ g y) →
      ∀ x y, g y ≤ x ↔ y ≤ f x) ∧
    ∃ f g : ℤ → ℤ, (f = fun x : ℤ => 2 * x) ∧ (g = fun y : ℤ => ⌊(y : ℚ) / 2⌋) ∧
      Monotone f ∧ Monotone g ∧ (∀ x y, f x ≤ y ↔ x ≤ g y) ∧
      g 1 = 0 ∧ g 1 ≤ 0 ∧ ¬ 1 ≤ f 0 ∧ IsGreatest {y | g y ≤ 0} 1 ∧ f 0 = 0 := by
  obtain ⟨hf, hg, h⟩ := double_halve
  have g1 : ⌊((1 : ℤ) : ℚ) / 2⌋ = 0 := by norm_num [Int.floor_eq_iff]
  have top : IsGreatest {y : ℤ | ⌊(y : ℚ) / 2⌋ ≤ 0} 1 := by
    refine ⟨g1.le, fun y hy => not_lt.1 fun hlt => ?_⟩
    have := (h 1 y).1 (by show 2 * 1 ≤ y; omega)
    exact absurd (this.trans hy) (by norm_num)
  refine ⟨fun H => ?_, _, _, rfl, rfl, hf, hg, h, g1, g1.le, by norm_num, top, by norm_num⟩
  have := (H _ _ hf hg h 0 1).1 g1.le
  norm_num at this

/-! ### Strings of adjoints: x.cat.sides.strings -/

/-- Step 1. `y ≤ 2x` if and only if `⌈y/2⌉ ≤ x`. -/
theorem ceil_double : Adj (fun y : ℤ => ⌈(y : ℚ) / 2⌉) fun x => 2 * x := by
  have key : ∀ y x : ℤ, ⌈(y : ℚ) / 2⌉ ≤ x ↔ y ≤ 2 * x := fun y x => by
    rw [Int.ceil_le, div_le_iff₀ two_pos, mul_comm]
    exact_mod_cast Iff.rfl
  refine ⟨fun y y' h => ?_, fun x y h => by show 2 * x ≤ 2 * y; omega, key⟩
  exact (key _ _).2 (h.trans ((key _ _).1 le_rfl))

/-- Step 1. `2x - 1 ≤ y` if and only if `x ≤ ⌈y/2⌉`. -/
theorem before_ceil : Adj (fun x : ℤ => 2 * x - 1) fun y => ⌈(y : ℚ) / 2⌉ := by
  refine ⟨fun x y h => by show 2 * x - 1 ≤ 2 * y - 1; omega, ceil_double.1, fun x y => ?_⟩
  symm
  calc x ≤ ⌈(y : ℚ) / 2⌉ ↔ ¬ ⌈(y : ℚ) / 2⌉ ≤ x - 1 := by omega
    _ ↔ ¬ y ≤ 2 * (x - 1) := not_congr (ceil_double.2.2 y (x - 1))
    _ ↔ 2 * x - 1 ≤ y := by omega

/-- Step 2. The greatest integer at most `r` is the value of the upper adjoint. -/
theorem inclusion_floor : Adj (fun n : ℤ => (n : ℝ)) fun r => ⌊r⌋ :=
  ⟨Int.cast_mono, Int.floor_mono, fun _ _ => Int.le_floor.symm⟩

/-- Step 2. The least integer at least `r` is the value of the lower adjoint. -/
theorem ceil_inclusion : Adj (fun r : ℝ => ⌈r⌉) fun n : ℤ => (n : ℝ) :=
  ⟨Int.ceil_mono, Int.cast_mono, fun _ _ => Int.ceil_le⟩

/-- Step 2. The numbers `r` with `⌊r⌋ ≤ 0` are all `r < 1`, and there is no greatest. -/
theorem floor_no_upper : ¬ ∃ h : ℤ → ℝ, Adj (fun r : ℝ => ⌊r⌋) h := by
  rintro ⟨h, hh⟩
  have e : {r : ℝ | ⌊r⌋ ≤ 0} = Set.Iio 1 := by
    ext r
    have : ⌊r⌋ ≤ 0 ↔ ⌊r⌋ < 1 := by omega
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, this, Int.floor_lt, Int.cast_one]
  have hg := greatest hh 0
  rw [e] at hg
  have h1 : h 0 < 1 := hg.1
  have h2 : (h 0 + 1) / 2 ≤ h 0 := hg.2 (show (h 0 + 1) / 2 < 1 by linarith)
  linarith

/-- Step 2. The numbers `r` with `1 ≤ ⌈r⌉` are all `r > 0`, and there is no least. -/
theorem ceil_no_lower : ¬ ∃ h : ℤ → ℝ, Adj h fun r : ℝ => ⌈r⌉ := by
  rintro ⟨h, hh⟩
  have e : {r : ℝ | 1 ≤ ⌈r⌉} = Set.Ioi 0 := by
    ext r
    have : 1 ≤ ⌈r⌉ ↔ 0 < ⌈r⌉ := by omega
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, this, Int.lt_ceil, Int.cast_zero]
  have hg := least hh 1
  rw [e] at hg
  have h1 : 0 < h 1 := hg.1
  have h2 : h 1 ≤ h 1 / 2 := hg.2 (show 0 < h 1 / 2 by linarith)
  linarith

/-- Step 3. The four steps from `(0, 1)`. -/
theorem finite_steps :
    Adj (![0, 1] : Fin 2 → Fin 3) (![0, 1, 1] : Fin 3 → Fin 2) ∧
    Adj (![0, 1, 1] : Fin 3 → Fin 2) (![0, 2] : Fin 2 → Fin 3) ∧
    Adj (![0, 2] : Fin 2 → Fin 3) (![0, 0, 1] : Fin 3 → Fin 2) ∧
    Adj (![0, 0, 1] : Fin 3 → Fin 2) (![1, 2] : Fin 2 → Fin 3) := by
  unfold Adj Monotone
  decide

/-- Step 3. No value of `(1, 2)` is at most `0`, so the string ends. -/
theorem last_no_upper : ¬ ∃ h : Fin 3 → Fin 2, Adj (![1, 2] : Fin 2 → Fin 3) h := by
  rintro ⟨h, hh⟩
  have none : ∀ x : Fin 2, ¬ (![1, 2] : Fin 2 → Fin 3) x ≤ 0 := by decide
  exact none _ (greatest hh 0).1

/-- Step 3. No value of `(0, 1)` is at least `2`, so there is no lower adjoint. -/
theorem first_no_lower : ¬ ∃ h : Fin 3 → Fin 2, Adj h (![0, 1] : Fin 2 → Fin 3) := by
  rintro ⟨h, hh⟩
  have none : ∀ x : Fin 2, ¬ 2 ≤ (![0, 1] : Fin 2 → Fin 3) x := by decide
  exact none _ (least hh 2).1

/-- **x.cat.sides.strings.solution.** Each adjoint is found: it is one, and the only one. -/
theorem strings :
    -- (a)
    ((∀ h : ℤ → ℤ, Adj h (fun x => 2 * x) ↔ h = fun y : ℤ => ⌈(y : ℚ) / 2⌉) ∧
      ∀ h : ℤ → ℤ, Adj h (fun y => ⌈(y : ℚ) / 2⌉) ↔ h = fun x : ℤ => 2 * x - 1) ∧
    -- (b)
    ((∀ h : ℝ → ℤ, Adj (fun n : ℤ => (n : ℝ)) h ↔ h = fun r => ⌊r⌋) ∧
      (∀ h : ℝ → ℤ, Adj h (fun n : ℤ => (n : ℝ)) ↔ h = fun r => ⌈r⌉) ∧
      (¬ ∃ h : ℤ → ℝ, Adj (fun r : ℝ => ⌊r⌋) h) ∧
      ¬ ∃ h : ℤ → ℝ, Adj h fun r : ℝ => ⌈r⌉) ∧
    -- (c)
    ((∀ h : Fin 3 → Fin 2, Adj (![0, 1] : Fin 2 → Fin 3) h ↔ h = ![0, 1, 1]) ∧
      (∀ h : Fin 2 → Fin 3, Adj (![0, 1, 1] : Fin 3 → Fin 2) h ↔ h = ![0, 2]) ∧
      (∀ h : Fin 3 → Fin 2, Adj (![0, 2] : Fin 2 → Fin 3) h ↔ h = ![0, 0, 1]) ∧
      (∀ h : Fin 2 → Fin 3, Adj (![0, 0, 1] : Fin 3 → Fin 2) h ↔ h = ![1, 2]) ∧
      (¬ ∃ h : Fin 3 → Fin 2, Adj (![1, 2] : Fin 2 → Fin 3) h) ∧
      ¬ ∃ h : Fin 3 → Fin 2, Adj h (![0, 1] : Fin 2 → Fin 3)) :=
  ⟨⟨lower_iff ceil_double, lower_iff before_ceil⟩,
    ⟨upper_iff inclusion_floor, lower_iff ceil_inclusion, floor_no_upper, ceil_no_lower⟩,
    upper_iff finite_steps.1, upper_iff finite_steps.2.1, upper_iff finite_steps.2.2.1,
    upper_iff finite_steps.2.2.2, last_no_upper, first_no_lower⟩

end Arche.Lessons.Next.N6Sides.DoubleAdjoint
