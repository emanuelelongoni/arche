import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-! Each fits into the other, but they are not alike (`set.match.false-embed-both-ways`).
The direct sum of copies `M₀, M₁, …` of `ℤ/4` is the group `ℕ →₀ ZMod 4` of the sequences with only
finitely many entries different from `0`. -/

namespace Arche.Lessons.Next.N8Sizes.EmbedBothWays

open Function Set

/-- The inclusion of `(0,1)` in `[0,1]`. -/
def incl (x : Ioo (0 : ℝ) 1) : Icc (0 : ℝ) 1 := ⟨x, x.2.1.le, x.2.2.le⟩

/-- The map `x ↦ (1 + x) / 3` from `[0,1]` to `(0,1)`. -/
noncomputable def third (x : Icc (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  ⟨(1 + x) / 3, by have := x.2.1; linarith, by have := x.2.2; linarith⟩

/-- Step 1. Both maps preserve the order, and the values of the second lie between `1/3` and `2/3`. -/
theorem order_maps : StrictMono incl ∧ StrictMono third ∧
    ∀ x, (1 : ℝ) / 3 ≤ third x ∧ (third x : ℝ) ≤ 2 / 3 := by
  refine ⟨fun x y h => h, fun x y h => ?_, fun x => ?_⟩
  · have h' : (x : ℝ) < y := h
    change (1 + (x : ℝ)) / 3 < (1 + (y : ℝ)) / 3
    linarith
  · have h0 := x.2.1
    have h1 := x.2.2
    constructor
    · change (1 : ℝ) / 3 ≤ (1 + (x : ℝ)) / 3
      linarith
    · change (1 + (x : ℝ)) / 3 ≤ 2 / 3
      linarith

/-- A bijection of totally ordered sets that preserves the order matches the least elements. -/
theorem least_iff {P Q : Type*} [LinearOrder P] [LinearOrder Q] {h : P → Q} (hb : Bijective h)
    (hm : Monotone h) (p : P) : IsLeast univ (h p) ↔ IsLeast univ p := by
  constructor
  · intro hl
    refine ⟨mem_univ _, fun x _ => ?_⟩
    by_contra hx
    have h1 : h x ≤ h p := hm (not_le.1 hx).le
    exact hx (hb.1 (le_antisymm h1 (hl.2 (mem_univ _)))).ge
  · intro hl
    refine ⟨mem_univ _, fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := hb.2 y
    exact hm (hl.2 (mem_univ x))

/-- `[0,1]` has a least element and `(0,1)` has none. -/
theorem least_elements : (∃ q : Icc (0 : ℝ) 1, IsLeast univ q) ∧
    ¬ ∃ p : Ioo (0 : ℝ) 1, IsLeast univ p := by
  refine ⟨⟨⟨0, le_refl _, zero_le_one⟩, mem_univ _, fun x _ => x.2.1⟩, ?_⟩
  rintro ⟨p, -, hp⟩
  have h0 := p.2.1
  have h1 := p.2.2
  have h : (p : ℝ) ≤ p / 2 :=
    hp (mem_univ (⟨p / 2, by linarith, by linarith⟩ : Ioo (0 : ℝ) 1))
  linarith

/-- Step 1. No bijection from `(0,1)` to `[0,1]` preserves the order. -/
theorem no_order_bijection : ¬ ∃ h : Ioo (0 : ℝ) 1 → Icc (0 : ℝ) 1, Bijective h ∧ Monotone h := by
  rintro ⟨h, hb, hm⟩
  obtain ⟨⟨q, hq⟩, hno⟩ := least_elements
  obtain ⟨p, rfl⟩ := hb.2 q
  exact hno ⟨p, (least_iff hb hm p).1 hq⟩

/-- The group `X`, the direct sum of the copies `M₀, M₁, …` of `ℤ/4`. -/
abbrev X := ℕ →₀ ZMod 4

/-- The group `Y = ℤ/2 ⊕ X`. -/
abbrev Y := ZMod 2 × X

/-- The homomorphism `ℤ/2 → ℤ/4` that sends `1` to `2`. -/
def double : ZMod 2 →+ ZMod 4 where
  toFun a := 2 * (a.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

/-- The homomorphism `Y → X`: it sends `1 ∈ ℤ/2` to `2 ∈ M₀` and `Mₙ` identically to `Mₙ₊₁`. -/
noncomputable def back : Y →+ X :=
  ((Finsupp.singleAddHom 0).comp double).coprod (Finsupp.mapDomain.addMonoidHom Nat.succ)

theorem back_apply (a : ZMod 2) (x : X) :
    back (a, x) = Finsupp.single 0 (double a) + Finsupp.mapDomain Nat.succ x := rfl

/-- What `back` does with the generators. -/
theorem back_spec : back (1, 0) = Finsupp.single 0 2 ∧
    ∀ n m, back (0, Finsupp.single n m) = Finsupp.single (n + 1) m := by
  constructor
  · rw [back_apply, Finsupp.mapDomain_zero, add_zero]; rfl
  · intro n m
    rw [back_apply, map_zero, Finsupp.single_zero, zero_add, Finsupp.mapDomain_single]

/-- Step 2. The homomorphism `Y → X` is injective. -/
theorem back_injective : Injective back := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, x⟩ h
  rw [back_apply] at h
  have hs : ∀ n, Finsupp.mapDomain Nat.succ x (n + 1) = x n := fun n =>
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective x n
  have h0 : Finsupp.mapDomain Nat.succ x 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range x 0 (by simp)
  have ha : double a = 0 := by
    have := DFunLike.congr_fun h 0
    simpa [h0] using this
  have hx : x = 0 := by
    ext n
    have := DFunLike.congr_fun h (n + 1)
    simpa [hs] using this
  have ha' : a = 0 := by
    clear h h0; revert ha; revert a; decide
  rw [ha', hx]; rfl

/-- Step 2. In `X` every element with `2x = 0` is a double. -/
theorem X_double (x : X) (hx : x + x = 0) : ∃ y : X, y + y = x := by
  refine ⟨x.mapRange (fun a => if a = 2 then 1 else 0) (by decide), ?_⟩
  ext n
  have h : x n + x n = 0 := DFunLike.congr_fun hx n
  have key : ∀ a : ZMod 4, a + a = 0 → (if a = 2 then (1 : ZMod 4) else 0) +
      (if a = 2 then 1 else 0) = a := by decide
  simpa using key _ h

/-- Step 2. In `Y` the element `(1,0)` satisfies `2(1,0) = 0` and is not a double. -/
theorem Y_not_double : ((1, 0) : Y) + (1, 0) = 0 ∧ ¬ ∃ y : Y, y + y = (1, 0) := by
  constructor
  · ext <;> simp
    decide
  · rintro ⟨⟨a, x⟩, h⟩
    have h1 : a + a = 1 := congrArg Prod.fst h
    clear h; revert h1; revert a; decide

/-- Step 2. The groups `X` and `Y` are not isomorphic. -/
theorem no_iso : IsEmpty (X ≃+ Y) := by
  refine ⟨fun e => Y_not_double.2 ?_⟩
  obtain ⟨y, hy⟩ := X_double (e.symm (1, 0)) (by rw [← map_add, Y_not_double.1, map_zero])
  exact ⟨e y, by rw [← map_add, hy, e.apply_symm_apply]⟩

/-- Claim (a): totally ordered sets that embed into each other are isomorphic. -/
def ClaimA : Prop := ∀ (P Q : Type) [LinearOrder P] [LinearOrder Q],
  (∃ f : P → Q, Injective f ∧ Monotone f) → (∃ g : Q → P, Injective g ∧ Monotone g) →
    ∃ h : P → Q, Bijective h ∧ Monotone h

/-- Claim (b): commutative groups that embed into each other are isomorphic. -/
def ClaimB : Prop := ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H],
  (∃ f : G →+ H, Injective f) → (∃ g : H →+ G, Injective g) → Nonempty (G ≃+ H)

/-- `set.match.false-embed-both-ways.witness`. Claim (a) fails for `(0,1)` and `[0,1]`, with the
inclusion and `x ↦ (1+x)/3`. Claim (b) fails for `X = ⨁ ℤ/4` and `Y = ℤ/2 ⊕ X`, with the inclusion and
the map `back`. -/
theorem embed_both_ways :
    (StrictMono incl ∧ StrictMono third ∧
      ¬ ∃ h : Ioo (0 : ℝ) 1 → Icc (0 : ℝ) 1, Bijective h ∧ Monotone h) ∧
    (Injective (AddMonoidHom.inr (ZMod 2) X) ∧ Injective back ∧ IsEmpty (X ≃+ Y)) ∧
    ¬ ClaimA ∧ ¬ ClaimB := by
  have hi : Injective (AddMonoidHom.inr (ZMod 2) X) := fun x y h => congrArg Prod.snd h
  refine ⟨⟨order_maps.1, order_maps.2.1, no_order_bijection⟩, ⟨hi, back_injective, no_iso⟩, ?_, ?_⟩
  · intro h
    exact no_order_bijection (h _ _ ⟨incl, order_maps.1.injective, order_maps.1.monotone⟩
      ⟨third, order_maps.2.1.injective, order_maps.2.1.monotone⟩)
  · intro h
    obtain ⟨e⟩ := h X Y ⟨_, hi⟩ ⟨back, back_injective⟩
    exact no_iso.false e

end Arche.Lessons.Next.N8Sizes.EmbedBothWays
