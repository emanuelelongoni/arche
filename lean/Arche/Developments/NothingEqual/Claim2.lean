import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

namespace Arche.Developments.NothingEqual.Claim2

/-!
Certificate for the claim `m2` of `dev.alg.laws.free-unique.nothing-equal-without-reason`, stated
before and in the pause on `Z/2`.

`Z/2` is written with addition and the other group with multiplication, so a homomorphism is a map
`f` with `f (x + y) = f x * f y`; this is Mathlib's `Multiplicative (ZMod 2) →* A`.
-/

/-- A homomorphism from `Z/2` is known from the value of `1`, and this value `g` satisfies
`g * g = e`, because `1 + 1 = 0`. If it does, then `0 ↦ e`, `1 ↦ g` is a homomorphism. -/
theorem existsUnique_iff {A : Type*} [Group A] (g : A) :
    (∃! f : Multiplicative (ZMod 2) →* A, f (.ofAdd 1) = g) ↔ g * g = 1 := by
  constructor
  · rintro ⟨f, rfl, -⟩
    rw [← map_mul, ← map_one f]
    rfl
  · intro h
    let f : Multiplicative (ZMod 2) →* A :=
      { toFun := fun x => if x.toAdd = 0 then 1 else g
        map_one' := by simp
        map_mul' := by
          intro x y
          have key : ∀ s t : ZMod 2, (if s + t = 0 then 1 else g) =
              (if s = 0 then 1 else g) * (if t = 0 then 1 else g) := by
            intro s t
            have c : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
            have h1 : (1 : ZMod 2) ≠ 0 := by decide
            have h2 : (1 + 1 : ZMod 2) = 0 := by decide
            rcases c s with rfl | rfl <;> rcases c t with rfl | rfl <;> simp [h1, h2, h]
          exact key _ _ }
    have f1 : f (.ofAdd 1) = g := ite_eq_right (t := (1 : A)) (by decide : (1 : ZMod 2) ≠ 0)
    refine ⟨f, ?_, fun f' hf' => ?_⟩
    · exact f1
    · refine MonoidHom.ext fun x => ?_
      have c : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have c' : x = 1 ∨ x = .ofAdd 1 := c x.toAdd
      rcases c' with rfl | rfl
      · rw [map_one, map_one]
      · rw [hf']; exact f1.symm

/-- The claim `m2`. -/
theorem certificate :
    -- `Z/2` belongs to the class of the groups with `xx = e`, and in this class it is free on `1`
    (∀ x : Multiplicative (ZMod 2), x * x = 1) ∧
    (∀ (A : Type*) [Group A], (∀ x : A, x * x = 1) →
      ∀ g : A, ∃! f : Multiplicative (ZMod 2) →* A, f (.ofAdd 1) = g) ∧
    -- an element of order 3 is not the value of `1`
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 3 →
      ¬ ∃ f : Multiplicative (ZMod 2) →* G, f (.ofAdd 1) = g) := by
  refine ⟨(by decide : ∀ x : ZMod 2, x + x = 0), fun A _ h g => (existsUnique_iff g).2 (h g), ?_⟩
  rintro G _ g hg ⟨f, rfl⟩
  have h : f (.ofAdd 1) ^ 2 = 1 := by
    rw [← map_pow, ← map_one f]
    rfl
  have := orderOf_dvd_of_pow_eq_one h
  rw [hg] at this
  omega

end Arche.Developments.NothingEqual.Claim2
