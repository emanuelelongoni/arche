import Arche.Developments.WhichKeys.Claim2
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim6
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures Claim2

/-!
Certificate for the claim `m6` of `dev.alg.structures.homomorphisms.which-keys`, stated in the pause
of the subsection "How little one has to know". `addAlg G` is the additive group `G` with the keys
`+`, change of sign and `0`.
-/

/-- `f` is a homomorphism from the group `ℤ/4` to the group `ℤ/6`. -/
def IsHom (f : ZMod 4 → ZMod 6) : Prop :=
  ∃ g : Hom (addAlg (ZMod 4)) (addAlg (ZMod 6)), g.toFun = f

/-- The map `x ↦ 3 x`, computed on the remainders 0, 1, 2, 3. -/
def triple (x : ZMod 4) : ZMod 6 := 3 * (x.val : ZMod 6)

/-- The class of `n` modulo 4 goes to the class of `3 n` modulo 6, whichever `n` one takes. -/
theorem triple_cast (n : ℤ) : triple (n : ZMod 4) = ((3 * n : ℤ) : ZMod 6) := by
  have h4 : ((n : ZMod 4).val : ℤ) = n % 4 := ZMod.val_intCast n
  have : ((3 * ((n : ZMod 4).val : ℤ) : ℤ) : ZMod 6) = ((3 * n : ℤ) : ZMod 6) := by
    rw [ZMod.intCast_eq_intCast_iff]
    change (3 * ((n : ZMod 4).val : ℤ)) % 6 = (3 * n) % 6
    omega
  rw [← this, triple]
  push_cast
  rfl

/-- `f(1)` decides everything: `f(0) = 0`, `f(2) = f(1) + f(1)`, `f(3) = f(1) + f(1) + f(1)`. And
`1 + 1 + 1 + 1 = 0` gives `4 f(1) = 0`. -/
theorem known {f : ZMod 4 → ZMod 6} (hf : IsHom f) :
    4 * f 1 = 0 ∧ ∀ x, f x = (x.val : ZMod 6) * f 1 := by
  obtain ⟨ha, -, h0⟩ := (hom_addAlg f).1 hf
  have h2 : f 2 = f 1 + f 1 := ha 1 1
  have h3 : f 3 = f 2 + f 1 := ha 2 1
  have h4 : f 0 = f 3 + f 1 := ha 3 1
  constructor
  · rw [← h0, h4, h3, h2]; ring
  · intro x
    fin_cases x
    · change f 0 = ((0 : ℕ) : ZMod 6) * f 1
      rw [h0, Nat.cast_zero, zero_mul]
    · change f 1 = ((1 : ℕ) : ZMod 6) * f 1
      rw [Nat.cast_one, one_mul]
    · change f 2 = ((2 : ℕ) : ZMod 6) * f 1
      rw [h2]; push_cast; ring
    · change f 3 = ((3 : ℕ) : ZMod 6) * f 1
      rw [h3, h2]; push_cast; ring

/-- The claim `m6`. The formula `3 x` is read on integers: the class of `n` modulo 4 goes to the
class of `3 n` modulo 6. -/
theorem certificate :
    -- the homomorphisms from `ℤ/4` to `ℤ/6` are exactly `x ↦ 0` and `x ↦ 3 x`
    (∀ f : ZMod 4 → ZMod 6, IsHom f ↔
      (∀ x, f x = 0) ∨ ∀ n : ℤ, f (n : ZMod 4) = ((3 * n : ℤ) : ZMod 6)) ∧
    -- `4 f(1) = 0`, so `f(1)` can only be 0 or 3
    (∀ f, IsHom f → 4 * f 1 = 0 ∧ (f 1 = 0 ∨ f 1 = 3)) ∧
    -- both occur, the second with the value 0 for even and 3 for odd numbers
    (∃ f, IsHom f ∧ f 1 = 0) ∧
    ∃ f, IsHom f ∧ f 1 = 3 ∧
      ∀ n : ℤ, (Even n → f (n : ZMod 4) = 0) ∧ (Odd n → f (n : ZMod 4) = 3) := by
  have two : ∀ y : ZMod 6, 4 * y = 0 → y = 0 ∨ y = 3 := by decide
  have h0 : IsHom fun _ => 0 :=
    (hom_addAlg _).2 ⟨fun _ _ => (add_zero 0).symm, fun _ => neg_zero.symm, rfl⟩
  have h3 : IsHom triple := (hom_addAlg _).2 ⟨by decide, by decide, by decide⟩
  refine ⟨fun f => ⟨fun hf => ?_, ?_⟩, fun f hf => ⟨(known hf).1, two _ (known hf).1⟩,
    ⟨_, h0, rfl⟩, triple, h3, by decide, fun n => ⟨?_, ?_⟩⟩
  · refine (two _ (known hf).1).imp (fun h x => ?_) fun h n => ?_
    · rw [(known hf).2, h, mul_zero]
    · rw [(known hf).2, h, mul_comm]
      exact triple_cast n
  · rintro (h | h)
    · rwa [show f = fun _ => 0 from funext h]
    · have : f = triple := funext fun x => by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
        rw [h, triple_cast]
      rwa [this]
  · rintro ⟨m, rfl⟩
    rw [triple_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).2 ⟨m, by push_cast; ring⟩
  · rintro ⟨m, rfl⟩
    rw [triple_cast]
    refine (ZMod.intCast_eq_intCast_iff _ 3 6).2 ?_
    change _ % _ = _ % _
    push_cast
    omega

end Arche.Developments.WhichKeys.Claim6
