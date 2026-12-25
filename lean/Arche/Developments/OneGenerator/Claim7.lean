import Arche.Lessons.First.W6Modules.Numbers
import Arche.Lessons.First.W6Modules.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim7

/-!
Certificate for the claim `m7` of `dev.mod.first.cyclic.one-element`, stated in the section
"The answer". The Gaussian integer `a + bi` is `⟨a, b⟩`, and `i` acts on `ℤ/5` as multiplication by `2`.
-/

open Arche.Lessons.First.W6Modules

/-- Multiplication by `2` on `ℤ/5`, whose square is `-1`. -/
def J : Numbers.Turn (ZMod 5) := ⟨AddMonoidHom.mulLeft 2, by decide⟩

/-- `ℤ/5` as a `ℤ[i]`-module. -/
@[reducible] def clock : Module GaussianInt (ZMod 5) := (Numbers.gaussEquiv (ZMod 5)).symm J

theorem act_clock (a b : ℤ) (c : ZMod 5) :
    Action.act clock ⟨a, b⟩ c = ((a + 2 * b : ℤ) : ZMod 5) * c := by
  have h : Action.act clock ⟨a, b⟩ c = a • c + b • (2 * c) := rfl
  rw [h, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

/-- The claim `m7`. -/
theorem certificate : ∃ _ : Module GaussianInt (ZMod 5),
    -- `(a + bi)c = (a + 2b)c`
    (∀ (a b : ℤ) (c : ZMod 5),
      (⟨a, b⟩ : GaussianInt) • c = ((a + 2 * b : ℤ) : ZMod 5) * c) ∧
    ∃ I : Submodule GaussianInt GaussianInt,
      -- `I` is the annihilator of `1`: the `a + bi` for which `5` divides `a + 2b`
      (∀ z : GaussianInt, z ∈ I ↔ z • (1 : ZMod 5) = 0) ∧
      (∀ a b : ℤ, (⟨a, b⟩ : GaussianInt) ∈ I ↔ 5 ∣ a + 2 * b) ∧
      -- these are the multiples of `2 - i`
      (∀ z : GaussianInt, z ∈ I ↔ ∃ w : GaussianInt, z = w * ⟨2, -1⟩) ∧
      -- `1` generates `ℤ/5`, and `ℤ[i]/I` is isomorphic to `ℤ/5`, by `z + I ↦ z1`
      (∀ c : ZMod 5, ∃ z : GaussianInt, c = z • (1 : ZMod 5)) ∧
      ∃ e : (GaussianInt ⧸ I) ≃ₗ[GaussianInt] ZMod 5,
        ∀ z : GaussianInt, e (Submodule.Quotient.mk z) = z • (1 : ZMod 5) := by
  let := clock
  have h : ∀ (a b : ℤ) (c : ZMod 5),
      (⟨a, b⟩ : GaussianInt) • c = ((a + 2 * b : ℤ) : ZMod 5) * c := act_clock
  have k : ∀ a b : ℤ, (⟨a, b⟩ : GaussianInt) ∈ Cyclic.ann (R := GaussianInt) (1 : ZMod 5) ↔
      5 ∣ a + 2 * b := fun a b => by
    rw [Cyclic.mem_ann, h, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  have g : ∀ c : ZMod 5, ∃ z : GaussianInt, c = z • (1 : ZMod 5) := fun c => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨⟨n, 0⟩, by rw [h]; simp⟩
  have gen : Cyclic.Generates GaussianInt (1 : ZMod 5) :=
    Submodule.eq_top_iff'.2 fun c => Submodule.mem_span_singleton.2 ((g c).imp fun _ => Eq.symm)
  refine ⟨clock, h, Cyclic.ann (1 : ZMod 5), fun z => Iff.rfl, k, ?_, g,
    Cyclic.generatorIso 1 gen, fun z => rfl⟩
  rintro ⟨a, b⟩
  rw [k]
  constructor
  · rintro ⟨n, hn⟩
    -- `a = 5n - 2b`, and `(2n - b + n i)(2 - i) = a + bi`
    refine ⟨⟨2 * n - b, n⟩, ?_⟩
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> omega
  · rintro ⟨⟨c, d⟩, hw⟩
    rw [Zsqrtd.ext_iff] at hw
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hw
    omega

end Arche.Developments.OneGenerator.Claim7
