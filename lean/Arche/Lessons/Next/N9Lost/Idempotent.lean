import Arche.Lessons.Next.N9Lost.ResiduesProjective

/-!
# Lift without a basis

Certificate for `x.mod.lost.idempotent.solution`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.Idempotent

open Injective

universe u v w

/-- The module `P = {0, 5}` in `ℤ/10`. -/
def P : Submodule (ZMod 10) (ZMod 10) := Submodule.span _ {5}

theorem mem_P (x : ZMod 10) : x ∈ P ↔ x = 0 ∨ x = 5 := by
  rw [P, Submodule.mem_span_singleton]
  simp only [smul_eq_mul]
  revert x; decide

def five : P := ⟨5, (mem_P 5).2 (Or.inr rfl)⟩

/-- Step 1. The map `5 ↦ 5 y` is linear on `P` and lifts `u`. -/
theorem lift_five {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] [Module (ZMod 10) M]
    [Module (ZMod 10) N] (μ : M →ₗ[ZMod 10] N) (f : P →ₗ[ZMod 10] N) (y : M) (hy : μ y = f five) :
    ∃ t : P →ₗ[ZMod 10] M, t five = (5 : ZMod 10) • y ∧ μ ∘ₗ t = f := by
  let p : ZMod 10 →ₗ[ZMod 10] P := LinearMap.toSpanSingleton _ _ five
  have hp : Function.Surjective p := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨r, rfl⟩
  obtain ⟨t, ht⟩ := descend p hp (LinearMap.toSpanSingleton _ M ((5 : ZMod 10) • y)) fun r hr => by
    have : r * 5 = 0 := congrArg Subtype.val hr
    rw [LinearMap.toSpanSingleton_apply, smul_smul, this, zero_smul]
  have p1 : p 1 = five := one_smul _ _
  have t5 : t five = (5 : ZMod 10) • y := by rw [← p1, ht]; exact one_smul _ _
  refine ⟨t, t5, LinearMap.ext fun x => ?_⟩
  obtain ⟨r, rfl⟩ := hp x
  have e : (5 : ZMod 10) • five = five := Subtype.ext (by decide : (5 * 5 : ZMod 10) = 5)
  calc μ (t (p r)) = r • μ (t five) := by rw [← map_smul, ← map_smul]; rfl
    _ = r • f ((5 : ZMod 10) • five) := by rw [t5, map_smul, hy, map_smul]
    _ = f (p r) := by rw [e, ← map_smul]; rfl

/-- Step 2. The divisors of `12`. -/
theorem twelve (m : ℕ) (hm : m ∣ 12) [Module (ZMod 12) (ZMod m)] :
    IsProjective.{0, 0, w} (ZMod 12) (ZMod m) ↔ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 12 := by
  rw [ResiduesProjective.cyclic (by norm_num) hm]
  have : ∀ m ∈ Nat.divisors 12, m.Coprime (12 / m) ↔ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 12 := by decide
  exact this m (Nat.mem_divisors.2 ⟨hm, by norm_num⟩)

/-- Step 3. If `e² = e`, then `R` is the direct sum of `R e` and `R (1 - e)`. -/
theorem complement {R : Type u} [Ring R] {e : R} (he : e * e = e) :
    IsCompl (Submodule.span R {e}) (Submodule.span R {1 - e}) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hy
    simp only [smul_eq_mul] at hs ⊢
    calc r * e = r * e * e := by rw [mul_assoc, he]
      _ = 0 := by rw [← hs, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro r _
    exact Submodule.mem_sup.2 ⟨r * e, Submodule.mem_span_singleton.2 ⟨r, rfl⟩, r * (1 - e),
      Submodule.mem_span_singleton.2 ⟨r, rfl⟩, by rw [← mul_add, add_sub_cancel, mul_one]⟩

/-- Step 3. So `R e` is a summand of a free module, and it is projective. -/
theorem projective {R : Type u} [Ring R] {e : R} (he : e * e = e) :
    IsProjective.{u, u, w} R (Submodule.span R {e}) :=
  of_summand (Submodule.span R {e}).subtype (Submodule.projectionOnto _ _ (complement he))
    fun x => Submodule.projectionOnto_apply_left _ x

/-- The module `{0, 2}` in `ℤ/4`. -/
def Q : Submodule (ZMod 4) (ZMod 4) := Submodule.span _ {2}

theorem mem_Q (x : ZMod 4) : x ∈ Q ↔ x = 0 ∨ x = 2 := by
  rw [Q, Submodule.mem_span_singleton]
  simp only [smul_eq_mul]
  revert x; decide

def two : Q := ⟨2, (mem_Q 2).2 (Or.inr rfl)⟩

/-- The map `ℤ/4 → {0, 2}` with `1 ↦ 2`. -/
def ν : ZMod 4 →ₗ[ZMod 4] Q := LinearMap.toSpanSingleton _ _ two

/-- Step 4. The elements that go to `2` are `1` and `3`. -/
theorem over_two (y : ZMod 4) : ν y = two ↔ y = 1 ∨ y = 3 := by
  have : ν y = two ↔ y * 2 = 2 := Subtype.ext_iff
  rw [this]
  revert y; decide

/-- Step 4. A lift of the identity would send `2`, whose double is `0`, to `1` or `3`, whose double is
`2`. -/
theorem no_lift : ¬ ∃ t : Q →ₗ[ZMod 4] ZMod 4, ν ∘ₗ t = LinearMap.id := by
  rintro ⟨t, ht⟩
  have h := (over_two (t two)).1 (LinearMap.congr_fun ht two)
  have z : (2 : ZMod 4) • two = 0 := Subtype.ext (by decide : (2 * 2 : ZMod 4) = 0)
  have h0 : 2 * t two = 0 := by rw [← smul_eq_mul, ← map_smul, z, map_zero]
  rcases h with h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)

/-- `x.mod.lost.idempotent.solution`.  (a) `P = {0, 5}`, and `5 ↦ 5 y` is a linear map that lifts `u`.
(b) The divisors are `1, 3, 4, 12`.  (c) The left ideal `R e` is projective, because `R` is the direct sum
of `R e` and `R (1 - e)`.  (d) The elements over `2` are `1` and `3`, both have a double other than `0`, and
the identity of `{0, 2}` has no lift; only `0` and `1` satisfy `e² = e` in `ℤ/4`. -/
theorem solution :
    ((∀ x : ZMod 10, x ∈ P ↔ x = 0 ∨ x = 5) ∧
      ∀ (M : Type v) (N : Type w) [AddCommGroup M] [AddCommGroup N] [Module (ZMod 10) M]
        [Module (ZMod 10) N] (μ : M →ₗ[ZMod 10] N) (_ : Function.Surjective μ) (f : P →ₗ[ZMod 10] N)
        (y : M), μ y = f five → ∃ t : P →ₗ[ZMod 10] M, t five = (5 : ZMod 10) • y ∧ μ ∘ₗ t = f) ∧
    (∀ m : ℕ, m ∣ 12 → ∀ [Module (ZMod 12) (ZMod m)],
      IsProjective.{0, 0, w} (ZMod 12) (ZMod m) ↔ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 12) ∧
    (∀ (R : Type u) [Ring R] (e : R), e ^ 2 = e →
      IsCompl (Submodule.span R {e}) (Submodule.span R {1 - e}) ∧
        IsProjective.{u, u, w} R (Submodule.span R {e})) ∧
    ((∀ x : ZMod 4, x ∈ Q ↔ x = 0 ∨ x = 2) ∧ ν 1 = two ∧ Function.Surjective ν ∧
      (∀ y : ZMod 4, ν y = two ↔ y = 1 ∨ y = 3) ∧ (∀ y : ZMod 4, ν y = two → 2 * y ≠ 0) ∧
      (¬ ∃ t : Q →ₗ[ZMod 4] ZMod 4, ν ∘ₗ t = LinearMap.id) ∧
      ∀ e : ZMod 4, e ^ 2 = e ↔ e = 0 ∨ e = 1) := by
  refine ⟨⟨mem_P, fun M N _ _ _ _ μ _ f y => lift_five μ f y⟩, twelve,
    fun R _ e he => ⟨complement (by rwa [← pow_two]), projective (by rwa [← pow_two])⟩,
    mem_Q, one_smul _ _, ?_, over_two, fun y hy => ?_, no_lift, by decide⟩
  · rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨r, rfl⟩
  · rcases (over_two y).1 hy with rfl | rfl <;> decide

end Arche.Lessons.Next.N9Lost.Idempotent
