import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# A common secret from an elliptic curve

The example `nt.elliptic.eg-key-exchange`: the curve `y² = x³ + 2x + 2` over `𝔽₁₇`, the point
`G = (5, 1)` of order `19`, and the exchange with the secret numbers `3` and `10`.

The points are `Option (ZMod 17 × ZMod 17)`, with `none` the point at infinity `O`. The addition
`add` is written with the formulas of `nt.elliptic.curve`: `P + O = O + P = P`, `P + (-P) = O`, and
otherwise `P + Q = -R` with `R = (x₃, λ x₃ + μ)`, `x₃ = λ² - x₁ - x₂`, where `y = λ x + μ` is the line
through `P` and `Q` or the tangent at `P = Q`, with `λ = f'(x₁) / (2 y₁)`. Division is that of the
field `ZMod 17`. For the computation the inverse is replaced by the fifteenth power, which is the
same function (`inv_eq_pow`).
-/

namespace Arche.Lessons.Shor.KeyExchange

/-- The field with seventeen elements. -/
abbrev F := ZMod 17

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The coefficients `a = 2`, `b = 2` and the polynomial `f = x³ + 2x + 2`. -/
def A : F := 2
def B : F := 2
def f (x : F) : F := x ^ 3 + A * x + B

/-- Points: `none` is the point at infinity `O`. -/
abbrev Pt := Option (F × F)

/-- The points of the curve. -/
def OnCurve : Pt → Prop
  | none => True
  | some (x, y) => y ^ 2 = f x

instance : DecidablePred OnCurve := fun P => by
  cases P with
  | none => exact isTrue trivial
  | some p => exact inferInstanceAs (Decidable (p.2 ^ 2 = f p.1))

/-- The negative `-(x, y) = (x, -y)`, `-O = O`. -/
def neg : Pt → Pt
  | none => none
  | some (x, y) => some (x, -y)

/-- The point `-R` for the line `y = λ x + μ` through `(x₁, y₁)` with slope `λ`, where the third
point of the line has `x₃ = λ² - x₁ - x₂`. -/
def third (inv : F → F) (x₁ y₁ x₂ y₂ : F) : Pt :=
  let l : F := if x₁ ≠ x₂ then (y₂ - y₁) * inv (x₂ - x₁) else (3 * x₁ ^ 2 + A) * inv (2 * y₁)
  let μ : F := y₁ - l * x₁
  let x₃ : F := l ^ 2 - x₁ - x₂
  neg (some (x₃, l * x₃ + μ))

/-- The addition of `nt.elliptic.curve`, with a given inverse function. -/
def addWith (inv : F → F) : Pt → Pt → Pt
  | none, Q => Q
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
      if some (x₂, y₂) = neg (some (x₁, y₁)) then none else third inv x₁ y₁ x₂ y₂

/-- The addition with the inverse of the field. -/
noncomputable def add : Pt → Pt → Pt := addWith (fun x => x⁻¹)

/-- The inverse in `𝔽₁₇` is the fifteenth power. -/
lemma inv_eq_pow (x : F) : x⁻¹ = x ^ 15 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h := ZMod.pow_card_sub_one_eq_one hx
    rw [show (17 - 1 : ℕ) = 15 + 1 from rfl, pow_succ] at h
    exact (eq_inv_of_mul_eq_one_left h).symm

lemma add_eq : add = addWith (fun x => x ^ 15) := by
  unfold add; congr 1; funext x; exact inv_eq_pow x

/-- The multiple `k P = P + ⋯ + P` with `k` members, `0 P = O`. -/
def smulWith (inv : F → F) (k : ℕ) (P : Pt) : Pt := (addWith inv P)^[k] none

noncomputable def smul (k : ℕ) (P : Pt) : Pt := smulWith (fun x => x⁻¹) k P

lemma smul_eq : smul = smulWith (fun x => x ^ 15) := by
  funext k P; unfold smul smulWith; rw [← add, add_eq]

/-- The point `G = (5, 1)`. -/
def G : Pt := some (5, 1)

/-- *The curve.* `4 a³ + 27 b² = 140 ≡ 4 ≠ 0`, and `G` lies on the curve, since `125 + 10 + 2 = 137 ≡ 1`. -/
theorem curve : (4 * A ^ 3 + 27 * B ^ 2 : F) = 4 ∧ (4 : F) ≠ 0 ∧ (4 * 2 ^ 3 + 27 * 2 ^ 2 : ℕ) = 140 ∧
    OnCurve G ∧ (5 ^ 3 + 2 * 5 + 2 : ℕ) = 137 ∧ (137 : F) = 1 := by
  decide

/-- The curve has nineteen points: eighteen points `(x, y)` and `O`. -/
theorem card_points : ((Finset.univ : Finset (F × F)).filter (fun p => p.2 ^ 2 = f p.1)).card + 1 = 19 := by
  decide

/-- *The first multiple.* The slope of the tangent at `G` is `77/2 ≡ 9/2 ≡ 13`, and
`2G = (13² - 10, 13 (5 - 6) - 1) = (6, 3)`. -/
theorem first_multiple : (3 * 5 ^ 2 + A) * (2 * 1 : F)⁻¹ = 13 ∧ (77 : F) = 9 ∧ (9 : F) * 2⁻¹ = 13 ∧
    ((13 : F) ^ 2 - 10 = 6) ∧ (13 * (5 - 6) - 1 : F) = 3 ∧ add G G = some (6, 3) := by
  simp only [inv_eq_pow, add_eq]; decide

/-- The table of the multiples `kG` for `k = 1, …, 10`. -/
theorem table : smul 1 G = some (5, 1) ∧ smul 2 G = some (6, 3) ∧ smul 3 G = some (10, 6) ∧
    smul 4 G = some (3, 1) ∧ smul 5 G = some (9, 16) ∧ smul 6 G = some (16, 13) ∧
    smul 7 G = some (0, 6) ∧ smul 8 G = some (13, 7) ∧ smul 9 G = some (7, 6) ∧
    smul 10 G = some (7, 11) ∧ smul 10 G = neg (smul 9 G) := by
  rw [smul_eq]; decide

/-- `19 G = O`; the points `O, G, …, 18 G` are different and lie on the curve, and the sum of
`kG` and `lG` is `((k + l) mod 19) G`. So they form a cyclic group of order nineteen. -/
theorem cyclic : smul 19 G = none ∧
    (∀ k l : Fin 19, smul k G = smul l G → k = l) ∧
    (∀ k : Fin 19, OnCurve (smul k G)) ∧
    (∀ k l : Fin 19, add (smul k G) (smul l G) = smul ((k + l : Fin 19) : ℕ) G) := by
  rw [smul_eq, add_eq]; decide

/-- *The exchange.* Alice sends `3G = (10, 6)`, Bob sends `10G = (7, 11)`; Alice computes
`3 (7, 11)`, Bob `10 (10, 6)`, and both get `30G = 11G = -8G = (13, 10)`. -/
theorem exchange :
    smul 3 G = some (10, 6) ∧ smul 10 G = some (7, 11) ∧
    smul 3 (some (7, 11)) = some (13, 10) ∧ smul 10 (some (10, 6)) = some (13, 10) ∧
    smul 30 G = smul 11 G ∧ smul 11 G = neg (smul 8 G) ∧ smul 11 G = some (13, 10) := by
  rw [smul_eq]; decide

/-- *What is hidden.* Among `k = 0, …, 18` only `k = 3` gives `kG = (10, 6)`, and only `k = 10`
gives `kG = (7, 11)`: someone who listens finds the secret numbers by trying all `k`. -/
theorem search : (∀ k : Fin 19, smul k G = some (10, 6) ↔ k = 3) ∧
    (∀ k : Fin 19, smul k G = some (7, 11) ↔ k = 10) := by
  rw [smul_eq]; decide

/-- `nt.elliptic.eg-key-exchange`: all computations of the example: the curve and `G`, the nineteen
points, the tangent at `G`, the table of multiples, the cyclic group `O, G, …, 18G`, the exchange
with `a = 3`, `b = 10`, and the search over all `k`. -/
theorem certificate :
    ((4 * A ^ 3 + 27 * B ^ 2 : F) = 4 ∧ (4 : F) ≠ 0 ∧ (4 * 2 ^ 3 + 27 * 2 ^ 2 : ℕ) = 140 ∧
      OnCurve G ∧ (5 ^ 3 + 2 * 5 + 2 : ℕ) = 137 ∧ (137 : F) = 1) ∧
    ((Finset.univ : Finset (F × F)).filter (fun p => p.2 ^ 2 = f p.1)).card + 1 = 19 ∧
    ((3 * 5 ^ 2 + A) * (2 * 1 : F)⁻¹ = 13 ∧ (77 : F) = 9 ∧ (9 : F) * 2⁻¹ = 13 ∧
      ((13 : F) ^ 2 - 10 = 6) ∧ (13 * (5 - 6) - 1 : F) = 3 ∧ add G G = some (6, 3)) ∧
    (smul 1 G = some (5, 1) ∧ smul 2 G = some (6, 3) ∧ smul 3 G = some (10, 6) ∧
      smul 4 G = some (3, 1) ∧ smul 5 G = some (9, 16) ∧ smul 6 G = some (16, 13) ∧
      smul 7 G = some (0, 6) ∧ smul 8 G = some (13, 7) ∧ smul 9 G = some (7, 6) ∧
      smul 10 G = some (7, 11) ∧ smul 10 G = neg (smul 9 G)) ∧
    (smul 19 G = none ∧ (∀ k l : Fin 19, smul k G = smul l G → k = l) ∧
      (∀ k : Fin 19, OnCurve (smul k G)) ∧
      (∀ k l : Fin 19, add (smul k G) (smul l G) = smul ((k + l : Fin 19) : ℕ) G)) ∧
    (smul 3 G = some (10, 6) ∧ smul 10 G = some (7, 11) ∧
      smul 3 (some (7, 11)) = some (13, 10) ∧ smul 10 (some (10, 6)) = some (13, 10) ∧
      smul 30 G = smul 11 G ∧ smul 11 G = neg (smul 8 G) ∧ smul 11 G = some (13, 10)) ∧
    ((∀ k : Fin 19, smul k G = some (10, 6) ↔ k = 3) ∧
      (∀ k : Fin 19, smul k G = some (7, 11) ↔ k = 10)) :=
  ⟨curve, card_points, first_multiple, table, cyclic, exchange, search⟩


end Arche.Lessons.Shor.KeyExchange
