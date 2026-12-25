import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KeysOnAString.Claim1

/-!
Certificate for the claim `m1` of `dev.phys.observers.one-constant.keys-on-a-string`, stated in the
section "Making everything equal to one". Only the values of `f` at positive numbers are used.
-/

/-- `f(λl, νm, λμ⁻²g) = μ f(l, m, g)` for all positive numbers: a time that is determined by a length,
a mass and `g` in the same way in all units. -/
def TimeLaw (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ l m g lam mu nu : ℝ, 0 < l → 0 < m → 0 < g → 0 < lam → 0 < mu → 0 < nu →
    f (lam * l) (nu * m) (lam * mu ^ (-2 : ℤ) * g) = mu * f l m g

/-- In the units in which the length, the mass and `g` are `1`, the time is `f(1, 1, 1)`. -/
lemma eq_sqrt {f : ℝ → ℝ → ℝ → ℝ} (h : TimeLaw f) {l m g : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hg : 0 < g) : f l m g = f 1 1 1 * √(l / g) := by
  have hq : 0 < √(l / g) := Real.sqrt_pos.2 (div_pos hl hg)
  have hs : √(l / g) ^ 2 = l / g := Real.sq_sqrt (div_pos hl hg).le
  have key := h 1 1 1 l √(l / g) m one_pos one_pos one_pos hl hq hm
  have e : l * √(l / g) ^ (-2 : ℤ) * 1 = g := by
    rw [zpow_neg, zpow_ofNat, hs]; field_simp
  rw [e, mul_one, mul_one] at key
  rw [key, mul_comm]

/-- Claim `m1`. (1) Each such law with positive values is `C √(l/g)` with `C = f(1, 1, 1)`, which is
positive. (2) With a further argument `α` of any kind that no change of units affects it is
`C(α) √(l/g)` with `C(α) = f(1, 1, 1, α)`. (3) Four times the length takes twice the time, in both
cases. -/
theorem certificate :
    (∀ f : ℝ → ℝ → ℝ → ℝ, (∀ l m g, 0 < l → 0 < m → 0 < g → 0 < f l m g) → TimeLaw f →
      0 < f 1 1 1 ∧ ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g →
        f l m g = f 1 1 1 * √(l / g) ∧ f (4 * l) m g = 2 * f l m g) ∧
    ∀ (A : Type*) (f : ℝ → ℝ → ℝ → A → ℝ),
      (∀ l m g α, 0 < l → 0 < m → 0 < g → 0 < f l m g α) →
      (∀ α, TimeLaw fun l m g => f l m g α) →
      ∀ α, 0 < f 1 1 1 α ∧ ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g →
        f l m g α = f 1 1 1 α * √(l / g) ∧ f (4 * l) m g α = 2 * f l m g α := by
  have main (f : ℝ → ℝ → ℝ → ℝ) (h : TimeLaw f) (l m g : ℝ) (hl : 0 < l) (hm : 0 < m)
      (hg : 0 < g) : f l m g = f 1 1 1 * √(l / g) ∧ f (4 * l) m g = 2 * f l m g := by
    refine ⟨eq_sqrt h hl hm hg, ?_⟩
    rw [eq_sqrt h (by positivity) hm hg, eq_sqrt h hl hm hg, mul_div_assoc,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  exact ⟨fun f hf h => ⟨hf _ _ _ one_pos one_pos one_pos, main f h⟩, fun A f hf h α =>
    ⟨hf _ _ _ _ one_pos one_pos one_pos, main (fun l m g => f l m g α) (h α)⟩⟩

end Arche.Developments.KeysOnAString.Claim1
