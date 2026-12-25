import Arche.Lessons.First.W6Modules.Numbers
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"In how many ways?".

`Module GaussianInt A` is the type of all structures of a `ℤ[i]`-module on the abelian group `A`, and
`act m z a` is the product `za` for the structure `m`. The Gaussian integer `a + bi` is `⟨a, b⟩`.
-/

open Arche.Lessons.First.W6Modules.Action (act)
open Arche.Lessons.First.W6Modules.Numbers (gaussEquiv act_gauss eq_mul_at_one)

/-- The additive maps `J : A → A` with `J² = -1` in the ring `End(A)`. -/
abbrev Root (A : Type*) [AddCommGroup A] := {J : AddMonoid.End A // J ^ 2 = -1}

theorem sq_iff {A : Type*} [AddCommGroup A] (J : AddMonoid.End A) :
    (∀ a, J (J a) = -a) ↔ J ^ 2 = -1 := by
  rw [pow_two]
  exact ⟨fun h => DFunLike.ext _ _ h, fun h a => DFunLike.congr_fun h a⟩

/-- The structures of a `ℤ[i]`-module on `A` and the square roots of `-1` in `End(A)`. -/
def structures (A : Type*) [AddCommGroup A] : Module GaussianInt A ≃ Root A :=
  (gaussEquiv A).trans (Equiv.subtypeEquivRight sq_iff)

/-- On `ℤ/5`: multiplication by `c`. -/
def times (c : ZMod 5) : AddMonoid.End (ZMod 5) := AddMonoidHom.mulLeft c

theorem times_apply (c a : ZMod 5) : times c a = c * a := rfl

theorem times_injective : Function.Injective times := fun c d h => by
  have h1 : c * 1 = d * 1 := DFunLike.congr_fun h 1
  rwa [mul_one, mul_one] at h1

/-- On `ℤ/5` the roots of `-1` are the multiplications by `2` and by `3`. -/
theorem five_iff (J : AddMonoid.End (ZMod 5)) : J ^ 2 = -1 ↔ J = times 2 ∨ J = times 3 := by
  have hJ : J = times (J 1) :=
    DFunLike.ext _ _ fun a => eq_mul_at_one ZMod.intCast_surjective J a
  have key : ∀ c : ZMod 5, times c ^ 2 = -1 ↔ c = 2 ∨ c = 3 := by
    intro c
    rw [← sq_iff]
    change (∀ a, c * (c * a) = -a) ↔ _
    revert c; decide
  rw [hJ, key, times_injective.eq_iff, times_injective.eq_iff]

/-- The quarter turn of `ℤ²`. -/
def T : AddMonoid.End (ℤ × ℤ) where
  toFun v := (-v.2, v.1)
  map_zero' := rfl
  map_add' v w := by ext <;> simp [add_comm]

/-- For each integer `n` the map `(x, y) ↦ (nx - (n² + 1)y, x - ny)` of `ℤ²`. For `n = 0` it is the
quarter turn. -/
def root (n : ℤ) : AddMonoid.End (ℤ × ℤ) where
  toFun v := (n * v.1 - (n ^ 2 + 1) * v.2, v.1 - n * v.2)
  map_zero' := by simp
  map_add' v w := by ext <;> simp <;> ring

theorem root_sq (n : ℤ) : root n ^ 2 = -1 := by
  rw [← sq_iff]
  rintro ⟨x, y⟩
  change (n * (n * x - (n ^ 2 + 1) * y) - (n ^ 2 + 1) * (x - n * y),
    (n * x - (n ^ 2 + 1) * y) - n * (x - n * y)) = (-x, -y)
  ext <;> ring

theorem root_injective : Function.Injective root := fun m n h => by
  have h1 : m * 1 - (m ^ 2 + 1) * 0 = n * 1 - (n ^ 2 + 1) * 0 :=
    congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  linarith

/-- The claim `m6`. -/
theorem certificate :
    -- the `ℤ[i]`-module structures on `A` correspond one to one to the additive `J` with `J² = -1`
    (∀ (A : Type*) [AddCommGroup A], ∃ e : Module GaussianInt A ≃ Root A,
      -- to a structure belongs the map by which `i` acts
      (∀ m a, (e m).1 a = act m ⟨0, 1⟩ a) ∧
      -- and for the structure that belongs to `J`, the number `a + bi` acts as `a + bJ`
      (∀ J (a b : ℤ) (v : A), act (e.symm J) ⟨a, b⟩ v = a • v + b • J.1 v)) ∧
    -- there is no such `J` on `ℤ`
    (¬ ∃ J : AddMonoid.End ℤ, J ^ 2 = -1) ∧
    -- on `ℤ/5` there are exactly two, multiplication by `2` and by `3`
    ({J : AddMonoid.End (ZMod 5) | J ^ 2 = -1} = {times 2, times 3} ∧
      (∀ c a, times c a = c * a) ∧
      {J : AddMonoid.End (ZMod 5) | J ^ 2 = -1}.ncard = 2 ∧
      Nat.card (Module GaussianInt (ZMod 5)) = 2) ∧
    -- on `ℤ²` there are infinitely many: `root k` is one for each integer `k`, different `k` give
    -- different maps, and `k = 0` gives the quarter turn
    ({J : AddMonoid.End (ℤ × ℤ) | J ^ 2 = -1}.Infinite ∧
      Infinite (Module GaussianInt (ℤ × ℤ)) ∧
      (∀ k x y : ℤ, root k (x, y) = (k * x - (k ^ 2 + 1) * y, x - k * y)) ∧
      (∀ k : ℤ, root k ^ 2 = -1) ∧ Function.Injective root ∧
      (∀ x y : ℤ, T (x, y) = (-y, x)) ∧ T ^ 2 = -1 ∧ root 0 = T) := by
  have h5 : {J : AddMonoid.End (ZMod 5) | J ^ 2 = -1} = {times 2, times 3} :=
    Set.ext five_iff
  have c5 : {J : AddMonoid.End (ZMod 5) | J ^ 2 = -1}.ncard = 2 := by
    rw [h5, Set.ncard_pair (times_injective.ne (by decide))]
  have inf : {J : AddMonoid.End (ℤ × ℤ) | J ^ 2 = -1}.Infinite :=
    Set.infinite_of_injective_forall_mem root_injective root_sq
  refine ⟨fun A _ => ⟨structures A, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_,
    ⟨h5, times_apply, c5, ?_⟩, inf, ?_, fun _ _ _ => rfl,
    root_sq, root_injective, fun _ _ => rfl, (sq_iff T).1 fun v => rfl, ?_⟩
  · rintro ⟨J, hJ⟩
    have h := (sq_iff J).2 hJ 1
    rw [eq_mul_at_one (R := ℤ) (fun k => ⟨k, rfl⟩) J (J 1)] at h
    nlinarith [mul_self_nonneg (J 1)]
  · rw [Nat.card_congr (structures (ZMod 5))]
    exact c5
  · have := inf.to_subtype
    exact (structures (ℤ × ℤ)).symm.infinite_iff.1 this
  · refine DFunLike.ext _ _ ?_
    rintro ⟨x, y⟩
    change (0 * x - (0 ^ 2 + 1) * y, x - 0 * y) = (-y, x)
    ext <;> ring

end Arche.Developments.WhatARingDoes.Claim6
