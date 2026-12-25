import Arche.Lessons.First.W2Sequences.Short

set_option autoImplicit false

namespace Arche.Developments.TwiceOnFourHours.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.sequences.ends.twice-on-four-hours`, stated in the section
"What exactness is good for" and in the proof from memory.
-/

open Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short

/-- The additive maps from `ℤ/n` to `M` correspond to the elements `m` of `M` with `nm = 0`: a map
goes to its value at `1`. -/
def mapsEquiv (n : ℕ) (M : Type*) [AddCommGroup M] : (ZMod n →+ M) ≃ {m : M // n • m = 0} where
  toFun φ := ⟨φ 1, by rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]⟩
  invFun m := ZMod.lift n ⟨zmultiplesHom M m.1, by simpa using m.2⟩
  left_inv φ := by
    ext x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe, zmultiplesHom_apply, ← map_zsmul, zsmul_one]
  right_inv m := Subtype.ext <| by
    have h := ZMod.lift_coe n ⟨zmultiplesHom M m.1, by simpa using m.2⟩ 1
    simpa using h

/-- The claim `m4`. -/
theorem certificate (R A B C M : Type*) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    -- `0 → A → B → C` exact: a map into `B` that `g` kills comes from exactly one map into `A`
    (ExactAt (fromZero R A) f → ExactAt f g →
      ∀ h : M →ₗ[R] B, (∀ m, g (h m) = 0) → ∃! k : M →ₗ[R] A, ∀ m, f (k m) = h m) ∧
    -- `A → B → C → 0` exact: a map out of `B` that kills `f(A)` comes from exactly one map out of `C`
    (ExactAt f g → ExactAt g (toZero R C) →
      ∀ h : B →ₗ[R] M, (∀ a, h (f a) = 0) → ∃! k : C →ₗ[R] M, ∀ b, k (g b) = h b) ∧
    -- the example: `ℤ → ℤ → ℤ/4 → 0` is exact, with multiplication by `4` and the remainder
    ((∀ a, times 4 a = 4 * a) ∧ (∀ a : ℤ, residue 4 a = (a : ZMod 4)) ∧
      ExactAt (times 4) (residue 4) ∧ ExactAt (residue 4) (toZero ℤ (ZMod 4))) ∧
    -- and the additive maps from `ℤ/4` to `M` are the elements with `4m = 0`
    ∃ e : (ZMod 4 →+ M) ≃ {m : M // 4 • m = 0}, ∀ φ, (e φ : M) = φ 1 := by
  refine ⟨fun h0 h1 h hh => ?_, fun h1 h2 h hh => ?_,
    ⟨fun a => by simp [times], fun a => by simp [residue], (exact_times 4 (by norm_num)).2⟩,
    mapsEquiv 4 M, fun _ => rfl⟩
  · simpa only [LinearMap.ext_iff, LinearMap.comp_apply] using
      lift_left f g h0 h1 h (LinearMap.ext hh)
  · simpa only [LinearMap.ext_iff, LinearMap.comp_apply] using
      lift_right f g h1 h2 h (LinearMap.ext hh)

end Arche.Developments.TwiceOnFourHours.Claim4
