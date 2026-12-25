import Arche.Lessons.First.W6Modules.Numbers
import Arche.Lessons.First.W6Modules.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim7

/-!
Certificate for the claim `m7` of `dev.mod.first.cyclic.one-element`, stated in the section
"The answer". The Gaussian integer `a + bi` is `⟨a, b⟩`, and `i` acts on `ℤ/5` as multiplication by `2`,
and in a second module as multiplication by `3`. As `ℤ/5` carries both structures, the action is written
`act m z c` for the structure `m`.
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

/-- Multiplication by `3` on `ℤ/5`, whose square is `-1`. -/
def J' : Numbers.Turn (ZMod 5) := ⟨AddMonoidHom.mulLeft 3, by decide⟩

/-- `ℤ/5` as a `ℤ[i]`-module in the second way. -/
@[reducible] def clock' : Module GaussianInt (ZMod 5) := (Numbers.gaussEquiv (ZMod 5)).symm J'

theorem act_clock' (a b : ℤ) (c : ZMod 5) :
    Action.act clock' ⟨a, b⟩ c = ((a + 3 * b : ℤ) : ZMod 5) * c := by
  have h : Action.act clock' ⟨a, b⟩ c = a • c + b • (3 * c) := rfl
  rw [h, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

/-- An isomorphism of `ℤ[i]`-modules from `ℤ/5` with the structure `m` to `ℤ/5` with the structure `m'`:
an additive bijection that respects the scalars. -/
def Isomorphic (m m' : Module GaussianInt (ZMod 5)) : Prop :=
  ∃ f : ZMod 5 ≃+ ZMod 5, ∀ z c, f (Action.act m z c) = Action.act m' z (f c)

/-- The first part of the claim, about the action with `2`. -/
theorem first : ∃ m : Module GaussianInt (ZMod 5), m = clock ∧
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
  refine ⟨clock, rfl, h, Cyclic.ann (1 : ZMod 5), fun z => Iff.rfl, k, ?_, g,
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

/-- The two modules are not isomorphic: `2 - i` kills all of the first and not all of the second. -/
theorem not_isomorphic : ¬ Isomorphic clock clock' := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc⟩ := f.surjective 1
  have h := hf ⟨2, -1⟩ c
  rw [act_clock, act_clock', hc, show ((2 + 2 * -1 : ℤ) : ZMod 5) = 0 by decide, zero_mul,
    map_zero] at h
  exact absurd h (by decide)

/-- The claim `m7`. -/
theorem certificate : ∃ m m' : Module GaussianInt (ZMod 5),
    -- in the first module `(a + bi)c = (a + 2b)c`
    (∀ (a b : ℤ) (c : ZMod 5), Action.act m ⟨a, b⟩ c = ((a + 2 * b : ℤ) : ZMod 5) * c) ∧
    (letI := m
      ∃ I : Submodule GaussianInt GaussianInt,
        -- `I` is the annihilator of `1`: the `a + bi` for which `5` divides `a + 2b`
        (∀ z : GaussianInt, z ∈ I ↔ z • (1 : ZMod 5) = 0) ∧
        (∀ a b : ℤ, (⟨a, b⟩ : GaussianInt) ∈ I ↔ 5 ∣ a + 2 * b) ∧
        -- these are the multiples of `2 - i`
        (∀ z : GaussianInt, z ∈ I ↔ ∃ w : GaussianInt, z = w * ⟨2, -1⟩) ∧
        -- `1` generates `ℤ/5`, and `ℤ[i]/I` is isomorphic to `ℤ/5`, by `z + I ↦ z1`
        (∀ c : ZMod 5, ∃ z : GaussianInt, c = z • (1 : ZMod 5)) ∧
        ∃ e : (GaussianInt ⧸ I) ≃ₗ[GaussianInt] ZMod 5,
          ∀ z : GaussianInt, e (Submodule.Quotient.mk z) = z • (1 : ZMod 5)) ∧
    -- in the second module `(a + bi)c = (a + 3b)c`
    (∀ (a b : ℤ) (c : ZMod 5), Action.act m' ⟨a, b⟩ c = ((a + 3 * b : ℤ) : ZMod 5) * c) ∧
    -- there `2 - i` does not kill `1`
    Action.act m' ⟨2, -1⟩ 1 ≠ 0 ∧
    -- the two modules are not isomorphic
    ¬ Isomorphic m m' := by
  obtain ⟨_, rfl, _, h⟩ := first
  exact ⟨clock, clock', act_clock, h, act_clock', by rw [act_clock']; decide, not_isomorphic⟩

end Arche.Developments.OneGenerator.Claim7
