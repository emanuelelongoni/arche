import Arche.Lessons.First.W2Sequences.Short

set_option autoImplicit false

namespace Arche.Developments.LockAndCounter.Claim1

open Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short

/-!
Certificate for the claim `m1` of `dev.mod.sequences.short.lock-and-counter`, stated in the opening
and in the section "Where the ends are blind".

The counter is `ZMod 100`. The lock is `ZMod 10 × ZMod 10`, with the left digit first. `ShortExact f g`
says that `0 → A → B → C → 0` is exact at `A`, at `B` and at `C`, for commutative groups, that is, for
modules over `ℤ`.
-/

/-- The map `a ↦ 10a` from `ℤ/10` to the counter: left digit `a`, right digit `0`. -/
def tens : ZMod 10 →ₗ[ℤ] ZMod 100 :=
  (AddMonoidHom.mk' (fun a : ZMod 10 => ((10 * a.val : ℕ) : ZMod 100)) (by decide)).toIntLinearMap

/-- The remainder modulo `10` on the counter: the right digit. -/
def right : ZMod 100 →ₗ[ℤ] ZMod 10 :=
  (ZMod.castHom (by norm_num : 10 ∣ 100) (ZMod 10)).toAddMonoidHom.toIntLinearMap

set_option maxRecDepth 4000 in
/-- `right` reads the last digit of the number. -/
theorem right_apply : ∀ x : ZMod 100, right x = ((x.val % 10 : ℕ) : ZMod 10) := by decide

/-- What `right` sends to `0` is what `tens` reaches. -/
theorem tens_right (x : ZMod 100) : (∃ a, tens a = x) ↔ right x = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    revert a
    decide
  · intro h
    refine ⟨((x.val / 10 : ℕ) : ZMod 10), ?_⟩
    revert x
    set_option maxRecDepth 4000 in decide

theorem exact_counter : ShortExact tens right :=
  ⟨(exact_left _).mpr (by decide), Submodule.ext tens_right,
    (exact_right _).mpr (ZMod.castHom_surjective (by norm_num : 10 ∣ 100))⟩

/-- Ten equal steps on the lock add up to nothing. -/
theorem ten_lock (x : ZMod 10 × ZMod 10) : 10 • x = 0 := by
  have h : ∀ d : ZMod 10, 10 • d = 0 := by decide
  exact Prod.ext (h x.1) (h x.2)

theorem not_iso_hundred : IsEmpty (ZMod 100 ≃+ ZMod 10 × ZMod 10) := by
  refine ⟨fun e => ?_⟩
  have h : 10 • (1 : ZMod 100) = 0 := e.injective (by rw [map_nsmul, ten_lock, map_zero])
  exact absurd h (by decide)

/-- The claim `m1`. -/
theorem certificate :
    -- on the counter: `a ↦ 10a` is injective and additive, the remainder modulo `10` is surjective
    -- and additive, and its kernel is the image of the first
    ((∀ a, tens a = ((10 * a.val : ℕ) : ZMod 100)) ∧
      (∀ x, right x = ((x.val % 10 : ℕ) : ZMod 10)) ∧
      Function.Injective tens ∧ (∀ a b, tens (a + b) = tens a + tens b) ∧
      Function.Surjective right ∧ (∀ x y, right (x + y) = right x + right y) ∧
      (∀ x, right x = 0 ↔ ∃ a, tens a = x) ∧ ShortExact tens right) ∧
    -- the same on the lock with `a ↦ (a, 0)` and `(a, x) ↦ x`
    (Function.Injective (fun a : ZMod 10 => (a, (0 : ZMod 10))) ∧
      (∀ a b : ZMod 10, ((a + b, 0) : ZMod 10 × ZMod 10) = (a, 0) + (b, 0)) ∧
      Function.Surjective (Prod.snd : ZMod 10 × ZMod 10 → ZMod 10) ∧
      (∀ x y : ZMod 10 × ZMod 10, (x + y).2 = x.2 + y.2) ∧
      (∀ x : ZMod 10 × ZMod 10, x.2 = 0 ↔ ∃ a : ZMod 10, (a, (0 : ZMod 10)) = x) ∧
      ShortExact (LinearMap.inl ℤ (ZMod 10) (ZMod 10)) (LinearMap.snd ℤ (ZMod 10) (ZMod 10))) ∧
    -- the sums of the positions `07` and `05`
    ((7 + 5 : ZMod 100) = 12 ∧ ((0, 7) + (0, 5) : ZMod 10 × ZMod 10) = (0, 2)) ∧
    -- ten equal steps on the lock lead back to where one began; on the counter ten steps of `1` give
    -- `10`, not `0`, and it takes a hundred of them to come back
    ((∀ x : ZMod 10 × ZMod 10, 10 • x = 0) ∧ (∀ p x : ZMod 10 × ZMod 10, p + 10 • x = p) ∧
      10 • (1 : ZMod 100) = 10 ∧ 10 • (1 : ZMod 100) ≠ 0 ∧ addOrderOf (1 : ZMod 100) = 100) ∧
    -- so the groups are not isomorphic, and neither are `ℤ/4` and `ℤ/2 × ℤ/2`
    IsEmpty (ZMod 100 ≃+ ZMod 10 × ZMod 10) ∧ IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  refine ⟨⟨fun _ => rfl, right_apply, (exact_left _).mp exact_counter.1, map_add _,
    (exact_right _).mp exact_counter.2.2, map_add _, fun x => (tens_right x).symm, exact_counter⟩,
    ⟨fun a b h => congrArg Prod.fst h, fun a b => by simp, fun x => ⟨(0, x), rfl⟩, fun _ _ => rfl,
      fun x => ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨a, rfl⟩; rfl⟩, exact_sum _ _⟩,
    ⟨by decide, by decide⟩, ⟨ten_lock, fun p x => by rw [ten_lock, add_zero], by decide, by decide,
      ZMod.addOrderOf_one 100⟩, not_iso_hundred, not_iso⟩

end Arche.Developments.LockAndCounter.Claim1
