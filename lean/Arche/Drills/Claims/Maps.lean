import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/maps.yaml` assert. -/

namespace Arche.Drills.Claims.Maps

open Function

universe u v w

/-! ### Too close to tell apart -/

section Borders

/-- A map on a set without gaps that never separates two numbers closer than `ε` is constant. One
walks from `x` to `y` in steps of `ε / 2`. The numbers may be those of any Archimedean ordered field. -/
theorem constant_of_close {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {D : Set K} (hD : D.OrdConnected) {T : Type v} (f : D → T) {ε : K} (hε : 0 < ε)
    (h : ∀ x y : D, |(x : K) - y| < ε → f x = f y) (x y : D) : f x = f y := by
  have key : ∀ (n : ℕ) (x y : D), (x : K) ≤ y → (y : K) - x < n * (ε / 2) → f x = f y := by
    intro n
    induction n with
    | zero =>
      intro x y hxy hn
      rw [Nat.cast_zero, zero_mul] at hn
      linarith
    | succ n ih =>
      intro x y hxy hn
      push_cast at hn
      rcases lt_or_ge ((y : K) - x) ε with h1 | h1
      · exact h x y (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h1)
      · have hz : (x : K) + ε / 2 ∈ D := hD.out x.2 y.2 ⟨by linarith, by linarith⟩
        have h2 : f x = f ⟨_, hz⟩ := h _ _ (by
          rw [abs_sub_comm, add_sub_cancel_left, abs_of_pos (by linarith)]
          linarith)
        exact h2.trans (ih ⟨_, hz⟩ y (by dsimp only; linarith) (by dsimp only; linarith))
  have far : ∀ x y : D, (x : K) ≤ y → f x = f y := by
    intro x y hxy
    obtain ⟨n, hn⟩ := exists_nat_gt (((y : K) - x) / (ε / 2))
    exact key n x y hxy ((div_lt_iff₀ (by linarith)).1 hn)
  rcases le_total (x : K) y with hxy | hxy
  · exact far x y hxy
  · exact (far y x hxy).symm

/-- The form of `constant_of_close` for maps on all real numbers. -/
theorem constant_of_close_real {T : Type v} (f : ℝ → T) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x y, |x - y| < ε → f x = f y) (x y : ℝ) : f x = f y :=
  constant_of_close Set.ordConnected_univ (fun z : (Set.univ : Set ℝ) => f z) hε
    (fun x y hxy => h x y hxy) ⟨x, trivial⟩ ⟨y, trivial⟩

/-- Assignment `borders`, parts 1 and 2. On the real numbers the relation `|x - y| ≤ 1` is reflexive
and symmetric and not transitive. Each equivalence relation that contains it relates all numbers, so
the smallest one is the relation that always holds. A map to any set that is constant on such pairs
is constant. -/
theorem borders_one_two :
    (∀ x : ℝ, |x - x| ≤ 1) ∧ (∀ x y : ℝ, |x - y| ≤ 1 → |y - x| ≤ 1) ∧
    (¬ ∀ x y z : ℝ, |x - y| ≤ 1 → |y - z| ≤ 1 → |x - z| ≤ 1) ∧
    (∀ r : ℝ → ℝ → Prop, Equivalence r → (∀ x y, |x - y| ≤ 1 → r x y) → ∀ x y, r x y) ∧
    (∀ (T : Type u) (f : ℝ → T), (∀ x y, |x - y| ≤ 1 → f x = f y) → ∀ x y, f x = f y) := by
  refine ⟨fun x => by simp, fun x y h => by rwa [abs_sub_comm], fun h => ?_, fun r hr h x y => ?_,
    fun T f h => constant_of_close_real f one_pos fun x y hxy => h x y hxy.le⟩
  · have := h 0 1 2 (by norm_num) (by norm_num)
    norm_num at this
  · exact Quotient.exact (s := ⟨r, hr⟩) (constant_of_close_real (Quotient.mk ⟨r, hr⟩) one_pos
      (fun x y hxy => Quotient.sound (s := ⟨r, hr⟩) (h x y hxy.le)) x y)

/-- `D` is a set of numbers for which the statement of part 3 is true: every map on `D` that is not
constant separates, for each `ε > 0`, two numbers of `D` that are closer than `ε`. -/
def HasCloseBorders {K : Type u} [Field K] [LinearOrder K] (D : Set K) : Prop :=
  ∀ (T : Type) (f : D → T), (∃ x y, f x ≠ f y) → ∀ ε > 0, ∃ x y : D, |(x : K) - y| < ε ∧ f x ≠ f y

/-- Assignment `borders`, part 3, and the second sentence of `good`. Each map on the real numbers, to
any set, that is not constant separates two numbers that are closer than `ε`, for each `ε > 0`. The
two numbers depend on `ε`: no two different numbers are closer than every `ε`. The same is true of
every set without gaps, in the real or in the rational numbers. For a set `D` of real numbers it is
true exactly if any two points of `D` are joined, for each `ε > 0`, by a finite chain in `D` with
steps smaller than `ε`. It is false for the set with the elements `0` and `1`. -/
theorem borders_three :
    (∀ (T : Type u) (f : ℝ → T), (∃ x y, f x ≠ f y) →
      ∀ ε > 0, ∃ x y, |x - y| < ε ∧ f x ≠ f y) ∧
    (∀ x y : ℝ, x ≠ y → ∃ ε > 0, ¬ |x - y| < ε) ∧
    (∀ D : Set ℝ, D.OrdConnected → HasCloseBorders D) ∧
    (∀ D : Set ℚ, D.OrdConnected → HasCloseBorders D) ∧
    (∀ D : Set ℝ, HasCloseBorders D ↔ ∀ ε > 0, ∀ x y : D,
      Relation.ReflTransGen (fun a b : D => |(a : ℝ) - b| < ε) x y) ∧
    ¬ HasCloseBorders ({0, 1} : Set ℝ) := by
  refine ⟨?_, fun x y h => ⟨_, abs_pos.2 (sub_ne_zero.2 h), lt_irrefl _⟩, ?_, ?_, ?_, ?_⟩
  · rintro T f ⟨x, y, hxy⟩ ε hε
    by_contra! hn
    exact hxy (constant_of_close_real f hε hn x y)
  · rintro D hD T f ⟨x, y, hxy⟩ ε hε
    by_contra! hn
    exact hxy (constant_of_close hD f hε hn x y)
  · rintro D hD T f ⟨x, y, hxy⟩ ε hε
    by_contra! hn
    exact hxy (constant_of_close hD f hε hn x y)
  · refine fun D => ⟨fun h ε hε x y => ?_, ?_⟩
    · -- the map that tells the points that can be reached from `x` from the others
      by_contra hy
      obtain ⟨a, b, hab, hne⟩ := h Prop
        (fun z => Relation.ReflTransGen (fun a b : D => |(a : ℝ) - b| < ε) x z)
        ⟨x, y, fun e => hy (e.mp .refl)⟩ ε hε
      exact hne (propext ⟨fun ha => ha.tail hab,
        fun hb => hb.tail (by rwa [abs_sub_comm] at hab)⟩)
    · rintro h T f ⟨x, y, hxy⟩ ε hε
      by_contra! hn
      refine hxy ?_
      have hc := h ε hε x y
      clear hxy
      induction hc with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hn _ _ hbc)
  · intro h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hlt, hne⟩ := h ℝ Subtype.val
      ⟨⟨0, by simp⟩, ⟨1, by simp⟩, zero_ne_one⟩ 1 one_pos
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact hne rfl | norm_num at hlt

/-- Assignment `borders`, the note. There is a map on the whole numbers that is not constant, and two
different whole numbers are never closer than `1`. So the statement of part 3 is false for them. -/
theorem borders_note :
    (∃ f : ℤ → Bool, ∃ x y, f x ≠ f y) ∧ (∀ x y : ℤ, x ≠ y → 1 ≤ |x - y|) ∧
    ¬ ∀ f : ℤ → Bool, (∃ x y, f x ≠ f y) → ∀ ε > (0 : ℝ), ∃ x y : ℤ,
      |(x : ℝ) - y| < ε ∧ f x ≠ f y := by
  have far : ∀ x y : ℤ, x ≠ y → 1 ≤ |x - y| := fun x y h =>
    Int.one_le_abs (sub_ne_zero.2 h)
  have ex : ∃ x y : ℤ, decide (x = 0) ≠ decide (y = 0) := ⟨0, 1, by decide⟩
  refine ⟨⟨_, ex⟩, far, fun h => ?_⟩
  obtain ⟨x, y, hlt, hne⟩ := h _ ex 1 one_pos
  have h1 := far x y fun e => hne (by rw [e])
  have h2 : |x - y| < 1 := by exact_mod_cast hlt
  omega

end Borders

/-! ### Say it without elements -/

section Arrows

/-- `f` can be cancelled on the left: from `f ∘ a = f ∘ b` follows `a = b`, for maps from all sets. -/
def LeftCancels {X : Type u} {Y : Type v} (f : X → Y) : Prop :=
  ∀ (S : Type w) (a b : S → X), f ∘ a = f ∘ b → a = b

/-- `LeftCancels` with all arrows turned round: from `a ∘ f = b ∘ f` follows `a = b`, for maps to all
sets. -/
def RightCancels {X : Type u} {Y : Type v} (f : X → Y) : Prop :=
  ∀ (S : Type w) (a b : Y → S), a ∘ f = b ∘ f → a = b

theorem injective_of_point {X : Type u} {Y : Type v} {f : X → Y}
    (h : ∀ a b : PUnit.{w + 1} → X, f ∘ a = f ∘ b → a = b) : Injective f := fun x y hxy =>
  congrFun (h (fun _ => x) (fun _ => y) (funext fun _ => hxy)) ⟨⟩

theorem surjective_of_two {X : Type u} {Y : Type v} {f : X → Y}
    (h : ∀ a b : Y → ULift.{w} Bool, a ∘ f = b ∘ f → a = b) : Surjective f := by
  classical
  intro y
  by_contra hy
  -- the map that is `true` everywhere, and the one that is `true` everywhere but in `y`
  have h1 := congrFun (h (fun _ => ⟨true⟩) (fun z => ⟨decide (z ≠ y)⟩) (funext fun x => by
    have : f x ≠ y := fun e => hy ⟨x, e⟩
    simp [this])) y
  simp at h1

theorem injective_iff {X : Type u} {Y : Type v} (f : X → Y) :
    Injective f ↔ LeftCancels.{u, v, w} f :=
  ⟨fun hf _ _ _ h => funext fun s => hf (congrFun h s), fun h => injective_of_point (h _)⟩

theorem surjective_iff {X : Type u} {Y : Type v} (f : X → Y) :
    Surjective f ↔ RightCancels.{u, v, w} f :=
  ⟨fun hf _ _ _ h => hf.injective_comp_right h, fun h => surjective_of_two (h _)⟩

/-- Assignment `without-elements`, part 1, and the first sentence of `good`. A map is injective exactly
if it can be cancelled on the left, and maps from a set with one point are already enough. It is
surjective exactly if it can be cancelled on the right, and maps to a set with two points are already
enough. These sets are as small as possible: maps from the empty set, or to a set with one point, do
not show anything, because they can be cancelled for every `f`. -/
theorem without_elements_one :
    (∀ (X : Type u) (Y : Type v) (f : X → Y),
      (Injective f ↔ LeftCancels.{u, v, w} f) ∧
      (Injective f ↔ ∀ a b : Unit → X, f ∘ a = f ∘ b → a = b) ∧
      (Surjective f ↔ RightCancels.{u, v, w} f) ∧
      (Surjective f ↔ ∀ a b : Y → Bool, a ∘ f = b ∘ f → a = b)) ∧
    (∀ (X : Type u) (Y : Type v) (f : X → Y),
      (∀ a b : Empty → X, f ∘ a = f ∘ b → a = b) ∧
      (∀ a b : Y → Unit, a ∘ f = b ∘ f → a = b)) ∧
    (¬ Injective fun _ : Bool => ()) ∧ ¬ Surjective fun _ : Unit => true := by
  refine ⟨fun X Y f => ⟨injective_iff f, ⟨fun hf => (injective_iff f).1 hf Unit, injective_of_point⟩,
    surjective_iff f, ⟨fun hf => (surjective_iff f).1 hf Bool, fun h => surjective_of_two.{u, v, 0}
      fun a b hab => ?_⟩⟩, fun X Y f => ⟨fun a b _ => funext fun e => e.elim, fun _ _ _ => funext fun _ => rfl⟩,
    fun h => Bool.noConfusion (@h true false rfl), fun h => ?_⟩
  · have h1 := h (ULift.down ∘ a) (ULift.down ∘ b) (congrArg (ULift.down ∘ ·) hab)
    exact funext fun y => ULift.down_injective (congrFun h1 y)
  · obtain ⟨_, hx⟩ := h false
    exact Bool.noConfusion hx

/-- Assignment `without-elements`, part 2 and the note: the table. The map `A ↦ f(A)` is injective
exactly if `f` is injective, and surjective exactly if `f` is surjective. The map `B ↦ f⁻¹(B)` is
injective exactly if `f` is surjective, and surjective exactly if `f` is injective. -/
theorem without_elements_two (X : Type u) (Y : Type v) (f : X → Y) :
    (Injective (fun A : Set X => f '' A) ↔ Injective f) ∧
    (Surjective (fun A : Set X => f '' A) ↔ Surjective f) ∧
    (Injective (fun B : Set Y => f ⁻¹' B) ↔ Surjective f) ∧
    (Surjective (fun B : Set Y => f ⁻¹' B) ↔ Injective f) :=
  ⟨Set.image_injective, Set.image_surjective, Set.preimage_injective, Set.preimage_surjective⟩

/-- From `I` there is exactly one map to each set. -/
def Initial (I : Type u) : Prop := ∀ S : Type u, ∃ a : I → S, ∀ b : I → S, b = a

/-- `Initial` with all arrows turned round: to `T` there is exactly one map from each set. -/
def Terminal (T : Type u) : Prop := ∀ S : Type u, ∃ a : S → T, ∀ b : S → T, b = a

/-- `f` has an inverse on both sides. This sentence is its own reversal. -/
def Invertible {X Y : Type u} (f : X → Y) : Prop := ∃ g : Y → X, g ∘ f = id ∧ f ∘ g = id

/-- Assignment `without-elements`, part 3, and the third sentence of `good`: two sentences about sets
and maps, said without elements, that are true and become false when all arrows are turned round.

First: each map that can be cancelled on the right has an inverse `g` with `f ∘ g = id` (this uses the
axiom of choice). Turned round: each map that can be cancelled on the left has an inverse `g` with
`g ∘ f = id`. This is false for the map from the empty set to a set with one point. It is true for
each `f : X → Y` with `X` not empty.

Second: if from `I` there is exactly one map to each set, then every map to `I` is invertible. Turned
round: if to `T` there is exactly one map from each set, then every map from `T` is invertible. This
is false for a set `T` with one point and a map from it to a set with two. -/
theorem without_elements_three :
    ((∀ (X Y : Type u) (f : X → Y), RightCancels.{u, u, u} f → ∃ g : Y → X, f ∘ g = id) ∧
      (¬ ∀ (X Y : Type u) (f : X → Y), LeftCancels.{u, u, u} f → ∃ g : Y → X, g ∘ f = id) ∧
      ∀ (X Y : Type u) (f : X → Y), Nonempty X → LeftCancels.{u, u, u} f →
        ∃ g : Y → X, g ∘ f = id) ∧
    ((∀ I : Type u, Initial I → ∀ (X : Type u) (f : X → I), Invertible f) ∧
      ¬ ∀ T : Type u, Terminal T → ∀ (X : Type u) (f : T → X), Invertible f) := by
  refine ⟨⟨fun X Y f hf => ?_, fun h => ?_, fun X Y f _ hf => ?_⟩, fun I hI X f => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := ((surjective_iff f).2 hf).hasRightInverse
    exact ⟨g, funext hg⟩
  · obtain ⟨g, -⟩ := h PEmpty PUnit PEmpty.elim fun S a b _ => funext fun s => (a s).elim
    exact (g ⟨⟩).elim
  · obtain ⟨g, hg⟩ := ((injective_iff f).2 hf).hasLeftInverse
    exact ⟨g, funext hg⟩
  · obtain ⟨e, -⟩ := hI PEmpty
    exact ⟨fun i => (e i).elim, funext fun x => (e (f x)).elim, funext fun i => (e i).elim⟩
  · obtain ⟨g, -, hg⟩ := h PUnit (fun S => ⟨fun _ => ⟨⟩, fun _ => rfl⟩) (ULift Bool)
      fun _ => ⟨true⟩
    have := congrFun hg ⟨false⟩
    simp at this

/-- Assignment `without-elements`, part 4 and `why`: the sentence without elements may say something
else when the sets carry something. Allow as maps from the whole numbers to themselves only those that
respect addition. Then `n ↦ 2 n` can be cancelled on the right, and it is not surjective. -/
theorem without_elements_four :
    ∃ f : ℤ →+ ℤ, (∀ n, f n = 2 * n) ∧ (∀ a b : ℤ →+ ℤ, a.comp f = b.comp f → a = b) ∧
      ¬ Surjective f := by
  refine ⟨AddMonoidHom.mulLeft 2, fun n => rfl, fun a b h => AddMonoidHom.ext fun n => ?_, fun h => ?_⟩
  · have h1 : a (2 * n) = b (2 * n) := DFunLike.congr_fun h n
    rw [two_mul, map_add, map_add] at h1
    omega
  · obtain ⟨n, hn⟩ := h 1
    have h1 : 2 * n = 1 := hn
    omega

end Arrows

/-! ### It does not matter which one you take -/

/-- `a` kilometres in `b` hours and `a'` kilometres in `b'` hours are the same speed. -/
def SameSpeed (a b a' b' : ℕ) : Prop := a * b' = a' * b

/-- Assignment `representative`: two rules for two speeds, written as `a` kilometres in `b` hours and
`c` kilometres in `d` hours. The rule `(a + c) / (b + d)` depends on the way of writing: `60` in `1` and
`120` in `2` are the same speed, and together with `20` in `1` they give `40` and `140 / 3`. The rule
`(a / b + c / d) / 2` does not depend on it, for all numbers of hours that are not `0`. -/
theorem representative :
    (SameSpeed 60 1 120 2 ∧ ((60 + 20) / (1 + 1) : ℚ) = 40 ∧ ((120 + 20) / (2 + 1) : ℚ) = 140 / 3 ∧
      (40 : ℚ) ≠ 140 / 3) ∧
    ∀ a b c d a' b' c' d' : ℕ, b ≠ 0 → d ≠ 0 → b' ≠ 0 → d' ≠ 0 →
      SameSpeed a b a' b' → SameSpeed c d c' d' →
      ((a / b + c / d) / 2 : ℚ) = (a' / b' + c' / d') / 2 := by
  refine ⟨⟨rfl, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have key : ∀ a b a' b' : ℕ, b ≠ 0 → b' ≠ 0 → SameSpeed a b a' b' → (a / b : ℚ) = a' / b' := by
    intro a b a' b' hb hb' h
    rw [div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hb')]
    exact_mod_cast h
  intro a b c d a' b' c' d' hb hd hb' hd' h1 h2
  rw [key a b a' b' hb hb' h1, key c d c' d' hd hd' h2]

end Arche.Drills.Claims.Maps
