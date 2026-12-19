import Mathlib

set_option autoImplicit false

namespace Arche.CubicShift
open Polynomial

variable {K : Type*} [Field K]

/-- fld.cubic.shift: the monic cubic before translation. -/
noncomputable def cubic (b c d : K) : K[X] :=
  X ^ 3 + C b * X ^ 2 + C c * X + C d

/-- fld.cubic.shift.proof: expand and collect in the polynomial ring. -/
theorem translate (b c d h : K) :
    (cubic b c d).comp (X + C h) =
      X ^ 3 + C (b + 3 * h) * X ^ 2 + C (c + 2 * b * h + 3 * h ^ 2) * X +
        C ((cubic b c d).eval h) := by
  have powers :
      (X + C h) ^ 2 = X ^ 2 + 2 * C h * X + C h ^ 2 ∧
      (X + C h) ^ 3 = X ^ 3 + 3 * C h * X ^ 2 + 3 * C h ^ 2 * X + C h ^ 3 := by
    constructor <;> ring
  have collect : (cubic b c d).comp (X + C h) =
      X ^ 3 + C (b + 3 * h) * X ^ 2 + C (c + 2 * b * h + 3 * h ^ 2) * X +
        C (h ^ 3 + b * h ^ 2 + c * h + d) := by
    simp only [cubic, add_comp, mul_comp, pow_comp, X_comp, C_comp, powers.1, powers.2]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have constant : h ^ 3 + b * h ^ 2 + c * h + d = (cubic b c d).eval h := by
    simp [cubic]
  rw [collect, constant]

/-- fld.cubic.depress: the polynomial with the prescribed linear and constant terms. -/
noncomputable def depressed (b c d : K) : K[X] :=
  X ^ 3 + C (c - b ^ 2 / 3) * X + C (2 * b ^ 3 / 27 - b * c / 3 + d)

/-- fld.cubic.depress.proof: choose the shift, then simplify the surviving terms. -/
theorem depress (three : (3 : K) ≠ 0) (b c d : K) :
    (cubic b c d).comp (X - C (b / 3)) = depressed b c d := by
  let h := -(b / 3)
  have choose : 3 * h = -b ∧ b + 3 * h = 0 := by
    have eq : 3 * h = -b := by rw [show h = -(b / 3) from rfl, mul_neg, mul_div_cancel₀ _ three]
    exact ⟨eq, by rw [eq, add_neg_cancel]⟩
  have shifted := translate b c d h
  rw [choose.2, map_zero, zero_mul, add_zero] at shifted
  have linear : c + 2 * b * h + 3 * h ^ 2 = c - b ^ 2 / 3 := by
    calc
      _ = c + 2 * b * h + (3 * h) * h := by ring
      _ = c + b * h := by rw [choose.1]; ring
      _ = _ := by dsimp [h]; ring
  have constant : (cubic b c d).eval h = 2 * b ^ 3 / 27 - b * c / 3 + d := by
    have high : h ^ 3 + b * h ^ 2 = 2 * b ^ 3 / 27 := by
      calc
        _ = h ^ 2 * (h + b) := by ring
        _ = (b ^ 2 / 3 ^ 2) * (2 * b / 3) := by
          congr 1
          · simp [h, div_pow]
          · dsimp [h]; field_simp; ring
        _ = _ := by rw [div_mul_div_comm]; congr 1 <;> ring
    simp only [cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C, high]
    dsimp [h]
    ring
  rw [linear, constant] at shifted
  simpa only [h, map_neg, sub_eq_add_neg, depressed] using shifted

/-- fld.cubic.depress-roots: send the new variable to the old one. -/
def down (b y : K) : K := y - b / 3

/-- fld.cubic.depress-roots: recover the new variable. -/
def up (b x : K) : K := x + b / 3

/-- fld.cubic.depress-roots.proof: reverse the substitution and restrict to the roots. -/
theorem inverse_substitution (three : (3 : K) ≠ 0) (b c d : K) :
    ((∀ x, down b (up b x) = x) ∧ (∀ y, up b (down b y) = y)) ∧
    (depressed b c d).comp (X + C (b / 3)) = cubic b c d ∧
    (∀ y, (depressed b c d).eval y = 0 ↔ (cubic b c d).eval (down b y) = 0) ∧
    (∀ x, (cubic b c d).eval x = 0 ↔ (depressed b c d).eval (up b x) = 0) ∧
    ∃ e : {y : K // (depressed b c d).eval y = 0} ≃ {x : K // (cubic b c d).eval x = 0},
      (∀ y, (e y : K) = down b y) ∧ (∀ x, (e.symm x : K) = up b x) := by
  have inverse : (∀ x, down b (up b x) = x) ∧ (∀ y, up b (down b y) = y) := by
    simp [down, up]
  have backwards : (depressed b c d).comp (X + C (b / 3)) = cubic b c d := by
    rw [← depress three, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  have values :
      (∀ y, (depressed b c d).eval y = 0 ↔ (cubic b c d).eval (down b y) = 0) ∧
      (∀ x, (cubic b c d).eval x = 0 ↔ (depressed b c d).eval (up b x) = 0) := by
    have forward (y : K) : (cubic b c d).eval (down b y) = (depressed b c d).eval y := by
      simpa only [eval_comp, eval_sub, eval_X, eval_C, down] using
        congrArg (fun P : K[X] => P.eval y) (depress three b c d)
    have reverse (x : K) : (depressed b c d).eval (up b x) = (cubic b c d).eval x := by
      simpa only [eval_comp, eval_add, eval_X, eval_C, up] using
        congrArg (fun P : K[X] => P.eval x) backwards
    exact ⟨fun y => by rw [forward], fun x => by rw [reverse]⟩
  have roots : ∃ e : {y : K // (depressed b c d).eval y = 0} ≃ {x : K // (cubic b c d).eval x = 0},
      (∀ y, (e y : K) = down b y) ∧ (∀ x, (e.symm x : K) = up b x) := by
    exact ⟨{
      toFun := fun y => ⟨down b y, (values.1 y).mp y.property⟩
      invFun := fun x => ⟨up b x, (values.2 x).mp x.property⟩
      left_inv := fun y => Subtype.ext (inverse.2 y)
      right_inv := fun x => Subtype.ext (inverse.1 x)
    }, fun _ => rfl, fun _ => rfl⟩
  exact ⟨inverse, backwards, values.1, values.2, roots⟩

/-- fld.cubic.false-depress-always.witness: the general obstruction in characteristic three. -/
theorem char_three_unchanged (three : (3 : K) = 0) (b c d h : K) :
    ((cubic b c d).comp (X + C h)).coeff 2 = b := by
  have coefficient : ((cubic b c d).comp (X + C h)).coeff 2 = b + 3 * h := by
    rw [translate]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  rw [coefficient, three, zero_mul, add_zero]

/-- fld.cubic.false-depress-always.witness: a cubic with roots but no depressing translation. -/
theorem char_three_witness :
    (∀ h : ZMod 3, ((cubic (1 : ZMod 3) 0 0).comp (X + C h)).coeff 2 = 1) ∧
    (cubic (1 : ZMod 3) 0 0).eval 0 = 0 ∧ (cubic (1 : ZMod 3) 0 0).eval (-1) = 0 ∧
    ¬ ∀ (K : Type) [Field K] (b c d : K), ∃ h : K, ((cubic b c d).comp (X + C h)).coeff 2 = 0 := by
  have unchanged := char_three_unchanged (K := ZMod 3) (by exact_mod_cast (CharP.cast_eq_zero (ZMod 3) 3)) 1 0 0
  have example_fails : ¬ ∀ (L : Type) [Field L] (b c d : L),
      ∃ h : L, ((cubic b c d).comp (X + C h)).coeff 2 = 0 := by
    intro all
    obtain ⟨h, hx⟩ := all (ZMod 3) 1 0 0
    exact one_ne_zero ((unchanged h).symm.trans hx)
  exact ⟨unchanged, by simp [cubic], by norm_num [cubic], example_fails⟩

end Arche.CubicShift
