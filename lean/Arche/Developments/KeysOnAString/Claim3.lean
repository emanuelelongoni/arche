import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KeysOnAString.Claim3

/-!
Certificate for the claim `m3` of `dev.phys.observers.one-constant.keys-on-a-string`, stated in the
problem "Waves at sea". Only the values of the functions at positive numbers are used.
-/

/-- `f(λL, λμ⁻²g, νλ⁻³ρ) = λμ⁻¹ f(L, g, ρ)` for all positive numbers: a speed that is determined by a
length, `g` and a density in the same way in all units. -/
def WaveLaw (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ L g ρ lam mu nu : ℝ, 0 < L → 0 < g → 0 < ρ → 0 < lam → 0 < mu → 0 < nu →
    f (lam * L) (lam * mu ^ (-2 : ℤ) * g) (nu * lam ^ (-3 : ℤ) * ρ) = lam * mu⁻¹ * f L g ρ

/-- The same with a second length `h`: `f(λL, λh, λμ⁻²g, νλ⁻³ρ) = λμ⁻¹ f(L, h, g, ρ)`. -/
def DepthLaw (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ L h g ρ lam mu nu : ℝ, 0 < L → 0 < h → 0 < g → 0 < ρ → 0 < lam → 0 < mu → 0 < nu →
    f (lam * L) (lam * h) (lam * mu ^ (-2 : ℤ) * g) (nu * lam ^ (-3 : ℤ) * ρ) =
      lam * mu⁻¹ * f L h g ρ

/-- With the unit of time in which `L` and `g` are `1`. -/
lemma units {L g : ℝ} (hL : 0 < L) (hg : 0 < g) :
    L * √(L / g) ^ (-2 : ℤ) = g ∧ L * (√(L / g))⁻¹ = √(g * L) := by
  have hs : √(L / g) ^ 2 = L / g := Real.sq_sqrt (div_pos hL hg).le
  constructor
  · rw [zpow_neg, zpow_ofNat, hs]; field_simp
  · rw [← Real.sqrt_inv, inv_div, ← Real.sqrt_sq hL.le, ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq hL.le]
    congr 1; field_simp

lemma depth_eq {f : ℝ → ℝ → ℝ → ℝ → ℝ} (H : DepthLaw f) {L h g ρ : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hg : 0 < g) (hρ : 0 < ρ) : f L h g ρ = f 1 (h / L) 1 1 * √(g * L) := by
  obtain ⟨e1, e2⟩ := units hL hg
  have key := H 1 (h / L) 1 1 L √(L / g) (ρ * L ^ 3) one_pos (div_pos hh hL) one_pos one_pos hL
    (Real.sqrt_pos.2 (div_pos hL hg)) (by positivity)
  have e3 : ρ * L ^ 3 * L ^ (-3 : ℤ) = ρ := by rw [zpow_neg, zpow_ofNat]; field_simp
  rw [mul_one, mul_one, mul_one, mul_div_cancel₀ _ hL.ne', e1, e2, e3] at key
  rw [key, mul_comm]

lemma wave_eq {f : ℝ → ℝ → ℝ → ℝ} (H : WaveLaw f) {L g ρ : ℝ} (hL : 0 < L)
    (hg : 0 < g) (hρ : 0 < ρ) : f L g ρ = f 1 1 1 * √(g * L) :=
  depth_eq (f := fun L _ g ρ => f L g ρ)
    (fun L _ g ρ lam mu nu hL _ => H L g ρ lam mu nu hL) hL one_pos hg hρ

/-- Claim `m3`. (1) A positive speed determined by `L`, `g` and `ρ` is `C √(gL)` with
`C = f(1, 1, 1)`, and four times the wavelength gives twice the speed. (2) With a further length `h`
there is a positive function `C` with `f(L, h, g, ρ) = C(h/L) √(gL)`. (3) If the speed with `L` and `h`
does not depend on `L`, it is `C √(gh)` with a constant `C > 0`. -/
theorem certificate :
    (∀ f : ℝ → ℝ → ℝ → ℝ, (∀ L g ρ, 0 < L → 0 < g → 0 < ρ → 0 < f L g ρ) → WaveLaw f →
      0 < f 1 1 1 ∧ ∀ L g ρ : ℝ, 0 < L → 0 < g → 0 < ρ →
        f L g ρ = f 1 1 1 * √(g * L) ∧ f (4 * L) g ρ = 2 * f L g ρ) ∧
    ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ L h g ρ, 0 < L → 0 < h → 0 < g → 0 < ρ → 0 < f L h g ρ) → DepthLaw f →
      (∃ C : ℝ → ℝ, (∀ x, 0 < x → 0 < C x) ∧ ∀ L h g ρ : ℝ, 0 < L → 0 < h → 0 < g → 0 < ρ →
        f L h g ρ = C (h / L) * √(g * L)) ∧
      ((∀ L L' h g ρ : ℝ, 0 < L → 0 < L' → 0 < h → 0 < g → 0 < ρ → f L h g ρ = f L' h g ρ) →
        ∃ C : ℝ, 0 < C ∧ ∀ L h g ρ : ℝ, 0 < L → 0 < h → 0 < g → 0 < ρ →
          f L h g ρ = C * √(g * h)) := by
  refine ⟨fun f hf H => ⟨hf _ _ _ one_pos one_pos one_pos, fun L g ρ hL hg hρ =>
    ⟨wave_eq H hL hg hρ, ?_⟩⟩, fun f hf H => ⟨⟨fun x => f 1 x 1 1,
      fun x hx => hf _ _ _ _ one_pos hx one_pos one_pos,
      fun L h g ρ hL hh hg hρ => depth_eq H hL hh hg hρ⟩, fun hn =>
      ⟨f 1 1 1 1, hf _ _ _ _ one_pos one_pos one_pos one_pos, fun L h g ρ hL hh hg hρ => ?_⟩⟩⟩
  · rw [wave_eq H (by positivity) hg hρ, wave_eq H hL hg hρ,
      show g * (4 * L) = 2 ^ 2 * (g * L) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  · rw [hn L h h g ρ hL hh hh hg hρ, depth_eq H hh hh hg hρ, div_self hh.ne']

end Arche.Developments.KeysOnAString.Claim3
