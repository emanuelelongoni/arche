import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Developments.ProductByArrows.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.products.comparison.known-by-arrows`, stated in the
problems "A factor that asks nothing" and "Turn all the arrows round".

Mathlib writes `u ≫ p` for the arrow `p ∘ u`: first `u`, then `p`. Two sets `X` and `Y` are given as
subsets of one type `M`, so that it makes sense to ask for common elements and for the union.
-/

open CategoryTheory

universe v u t

/-- `T` is terminal: every object has exactly one arrow to `T`. -/
def IsTerminal {C : Type u} [Category.{v} C] (T : C) : Prop :=
  ∀ S : C, ∃ f : S ⟶ T, ∀ g : S ⟶ T, g = f

/-- `P` with `p` and `q` is a product of `X` and `Y`: for every object `S` and all arrows
`a : S ⟶ X`, `b : S ⟶ Y` there is exactly one `u : S ⟶ P` with `p ∘ u = a` and `q ∘ u = b`. -/
def IsProduct {C : Type u} [Category.{v} C] {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y), ∃! u : S ⟶ P, u ≫ p = a ∧ u ≫ q = b

/-- `P` is a sum of the real numbers `x` and `y`, when an arrow from `a` to `b` means `a ≤ b`. There
is at most one arrow from `P` to `S`, so "exactly one" says only that there is one. -/
def IsSumOfReals (x y P : ℝ) : Prop :=
  x ≤ P ∧ y ≤ P ∧ ∀ S, x ≤ S → y ≤ S → P ≤ S

/-- `P` with `i` and `j` is a sum of the sets `X` and `Y`: for every set `S` and all maps
`a : X → S`, `b : Y → S` there is exactly one `u : P → S` with `u ∘ i = a` and `u ∘ j = b`. The test
sets `S` run through all types of the universe `t`. -/
def IsSum {X Y P : Type u} (i : X → P) (j : Y → P) : Prop :=
  ∀ (S : Type t) (a : X → S) (b : Y → S), ∃! u : P → S, u ∘ i = a ∧ u ∘ j = b

/-- The disjoint union of `X` and `Y`: the pairs `(x, 0)` with `x` in `X` and `(y, 1)` with `y` in
`Y`. -/
def disjointUnion {M : Type u} (X Y : Set M) : Set (M × ℕ) :=
  {e | (e.1 ∈ X ∧ e.2 = 0) ∨ (e.1 ∈ Y ∧ e.2 = 1)}

/-- The claim `m6`. -/
theorem certificate :
    -- in any category, if `T` is terminal, then `X` with the identity and the arrow `X ⟶ T` is a
    -- product of `X` and `T`
    (∀ (C : Type u) [Category.{v} C] (T : C), IsTerminal T →
      ∀ (X : C) (k : X ⟶ T), IsProduct (𝟙 X) k) ∧
    -- for `x` dividing 60 the greatest common divisor of `x` and 60 is `x`
    (∀ x : ℕ, x ∣ 60 → IsGreatest {d : ℕ | d ∣ x ∧ d ∣ 60} x) ∧
    -- 60 is terminal among the divisors of 60: it is one of them, and each of them has an arrow to
    -- it, that is, divides it
    (60 ∈ {d : ℕ | d ∣ 60} ∧ ∀ s ∈ {d : ℕ | d ∣ 60}, s ∣ 60) ∧
    -- for real numbers with `≤`, a sum of `x` and `y` is the larger one
    (∀ x y P : ℝ, IsSumOfReals x y P ↔ P = max x y) ∧
    -- for sets, the disjoint union with the two inclusions `x ↦ (x, 0)` and `y ↦ (y, 1)` is a sum
    (∀ (M : Type u) (X Y : Set M),
      IsSum.{u, t} (P := disjointUnion X Y)
        (fun x : X => ⟨(x.1, 0), Or.inl ⟨x.2, rfl⟩⟩) (fun y : Y => ⟨(y.1, 1), Or.inr ⟨y.2, rfl⟩⟩)) ∧
    -- if `X` and `Y` have an element in common, their union with the inclusions is not a sum
    (∀ (M : Type u) (X Y : Set M), (∃ z, z ∈ X ∧ z ∈ Y) →
      ¬ IsSum.{u, t} (P := ↥(X ∪ Y))
        (fun x : X => ⟨x.1, Or.inl x.2⟩) (fun y : Y => ⟨y.1, Or.inr y.2⟩)) := by
  refine ⟨fun C _ T hT X k S a b => ⟨a, ⟨Category.comp_id a, ?_⟩, ?_⟩,
    fun x hx => ⟨⟨dvd_rfl, hx⟩, ?_⟩, ⟨dvd_rfl, fun _ h => h⟩,
    fun x y P => ⟨?_, ?_⟩, fun M X Y S a b => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hT S
    rw [hf (a ≫ k), hf b]
  · rintro u ⟨h, -⟩
    rwa [Category.comp_id] at h
  · exact fun d hd => Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hx (by decide)) hd.1
  · rintro ⟨h1, h2, h3⟩
    exact le_antisymm (h3 _ (le_max_left x y) (le_max_right x y)) (max_le h1 h2)
  · rintro rfl
    exact ⟨le_max_left x y, le_max_right x y, fun S h1 h2 => max_le h1 h2⟩
  · classical
    refine ⟨fun e => if h : e.1.1 ∈ X ∧ e.1.2 = 0 then a ⟨e.1.1, h.1⟩
      else b ⟨e.1.1, (e.2.resolve_left h).1⟩, ⟨?_, ?_⟩, ?_⟩
    · funext x
      simp
    · funext y
      simp
    · rintro u ⟨h1, h2⟩
      funext ⟨⟨m, n⟩, h⟩
      rcases h with ⟨hm, hn⟩ | ⟨hm, hn⟩
      · obtain rfl : n = 0 := hn
        have := congrFun h1 ⟨m, hm⟩
        simpa [hm] using this
      · obtain rfl : n = 1 := hn
        have := congrFun h2 ⟨m, hm⟩
        simpa using this
  · -- the constant maps `a = true` and `b = false` disagree at the common element
    rintro M X Y ⟨z, hX, hY⟩ h
    obtain ⟨u, ⟨h1, h2⟩, -⟩ := h (ULift Bool) (fun _ => ⟨true⟩) (fun _ => ⟨false⟩)
    have e1 : u ⟨z, Or.inl hX⟩ = ⟨true⟩ := congrFun h1 ⟨z, hX⟩
    have e2 : u ⟨z, Or.inr hY⟩ = ⟨false⟩ := congrFun h2 ⟨z, hY⟩
    exact Bool.noConfusion (congrArg ULift.down (e1.symm.trans e2))

end Arche.Developments.ProductByArrows.Claim6
