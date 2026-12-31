import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Multiplier

variable {n m : ℕ}

-- Restrict scalars along the natural reduction from n to m.
def Universal (h : m ∣ n) (e : ℕ) : Prop :=
  letI : Module (ZMod n) (ZMod m) := Module.compHom (ZMod m) (ZMod.castHom h (ZMod m))
  ∀ (M : Type) [AddCommGroup M] [Module (ZMod n) M] (μ : M →ₗ[ZMod n] ZMod m),
    Function.Surjective μ → ∀ y : M, μ y = 1 → μ (e • y) = 1 ∧ m • (e • y) = 0

theorem criterion (h : m ∣ n) (e : ℕ) :
    Universal h e ↔ e ≡ 1 [MOD m] ∧ n ∣ m*e := by
  let φ := ZMod.castHom h (ZMod m)
  let : Module (ZMod n) (ZMod m) := Module.compHom (ZMod m) φ
  constructor
  · intro hu
    let μ : ZMod n →ₗ[ZMod n] ZMod m := {
      toFun := φ
      map_add' := map_add φ
      map_smul' := fun a b => map_mul φ a b }
    obtain ⟨ha,hb⟩ := hu (ZMod n) μ (ZMod.castHom_surjective h) 1 (map_one φ)
    rw [nsmul_eq_mul,mul_one] at ha
    change φ e = 1 at ha
    rw [map_natCast] at ha
    rw [← mul_smul,nsmul_eq_mul,mul_one] at hb
    exact ⟨(ZMod.natCast_eq_natCast_iff e 1 m).mp (by simpa using ha),
      (ZMod.natCast_eq_zero_iff _ _).mp hb⟩
  · rintro ⟨ha,hb⟩ M _ _ μ _ y hy
    constructor
    · rw [map_nsmul,hy,nsmul_eq_mul,mul_one,(ZMod.natCast_eq_natCast_iff e 1 m).mpr ha,
        Nat.cast_one]
    · rw [← mul_smul,← Nat.cast_smul_eq_nsmul (ZMod n),
        (ZMod.natCast_eq_zero_iff _ _).mpr hb,zero_smul]

theorem certificate :
    (∀ e : Fin 15, Universal (by decide : 3 ∣ 15) e.val ↔ e.val = 10) ∧
    (∀ e : Fin 15, Universal (by decide : 5 ∣ 15) e.val ↔ e.val = 6) ∧
    (∀ e : Fin 12, Universal (by decide : 4 ∣ 12) e.val ↔ e.val = 9) := by
  simp only [criterion]
  decide

end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Multiplier
