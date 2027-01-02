import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.free.values.do-values-decide`, stated in the problem "How many functions have a polynomial?".
The coefficients `c₂, c₃` run through `Fin 2`, that is, through `0` and `1`.
-/

open Polynomial

/-- The polynomial `e₂ = X(X - 1)`. -/
noncomputable def e2 : (ZMod 4)[X] := X * (X - 1)

/-- The polynomial `e₃ = X(X - 1)(X - 2)`. -/
noncomputable def e3 : (ZMod 4)[X] := X * (X - 1) * (X - 2)

/-- The rows `(c₀, c₁, c₂, c₃)` with `c₀, c₁` among `0, 1, 2, 3` and `c₂, c₃` among `0, 1`. -/
abbrev Row : Type := ZMod 4 × ZMod 4 × Fin 2 × Fin 2

/-- The polynomial `c₀ + c₁X + c₂e₂ + c₃e₃`. -/
noncomputable def poly (c : Row) : (ZMod 4)[X] :=
  C c.1 + C c.2.1 * X + C (c.2.2.1.val : ZMod 4) * e2 + C (c.2.2.2.val : ZMod 4) * e3

/-- The function of `poly c`. -/
def value (c : Row) (a : ZMod 4) : ZMod 4 :=
  c.1 + c.2.1 * a + (c.2.2.1.val : ZMod 4) * (a * (a - 1)) +
    (c.2.2.2.val : ZMod 4) * (a * (a - 1) * (a - 2))

theorem poly_eval (c : Row) (a : ZMod 4) : (poly c).eval a = value c a := by
  simp [poly, value, e2, e3]

/-- Different rows give different functions. -/
theorem value_injective : Function.Injective value := by
  have key : ∀ c d : Row, (∀ a, value c a = value d a) → c = d := by decide +kernel
  exact fun c d h => key c d (congrFun h)

theorem last_vanishes (a : ZMod 4) : (e3 * (X - 3)).eval a = 0 := by
  simp only [e3, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
  revert a
  decide

theorem last_monic : (e3 * (X - 3)).Monic ∧ (e3 * (X - 3)).natDegree = 4 := by
  have n : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have e : e3 * (X - 3) = ((X - C 0) * (X - C 1)) * ((X - C 2) * (X - C 3)) := by
    rw [e3, C_0, C_1, map_ofNat, map_ofNat]; ring
  have m := fun a b : ZMod 4 => (monic_X_sub_C a).mul (monic_X_sub_C b)
  have d : ∀ a b : ZMod 4, ((X - C a) * (X - C b)).natDegree = 2 := fun a b => by
    rw [(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b), natDegree_X_sub_C, natDegree_X_sub_C]
  rw [e]
  exact ⟨(m _ _).mul (m _ _), by rw [(m _ _).natDegree_mul (m _ _), d, d]⟩

/-- Every polynomial has the function of some `poly c`. -/
theorem exists_row (p : (ZMod 4)[X]) : ∃ c : Row, ∀ a, value c a = p.eval a := by
  have n : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  obtain ⟨hm, hd⟩ := last_monic
  set r := p %ₘ (e3 * (X - 3)) with hr
  have hv : ∀ a, p.eval a = r.eval a := fun a => by
    conv_lhs => rw [← modByMonic_add_div p (e3 * (X - 3))]
    rw [eval_add, eval_mul, last_vanishes, zero_mul, add_zero]
  have hdeg : r.natDegree < 4 := by
    have := natDegree_modByMonic_lt p hm fun h => by rw [h, natDegree_one] at hd; omega
    rwa [hd] at this
  have hs : ∀ a, r.eval a = r.coeff 0 + r.coeff 1 * a + r.coeff 2 * a ^ 2 + r.coeff 3 * a ^ 3 := fun a => by
    rw [eval_eq_sum_range' hdeg]
    simp [Finset.sum_range_succ]
  have key : ∀ r₀ r₁ r₂ r₃ a : ZMod 4,
      value (r₀, r₁ + r₂ + r₃, Fin.ofNat 2 (r₂ + 3 * r₃).val, Fin.ofNat 2 r₃.val) a =
        r₀ + r₁ * a + r₂ * a ^ 2 + r₃ * a ^ 3 := by decide +kernel
  exact ⟨_, fun a => (key _ _ _ _ a).trans ((hv a).trans (hs a)).symm⟩

/-- The claim `m7`. -/
theorem certificate :
    (∀ a : ZMod 4, (2 * e2).eval a = 0 ∧ (2 * e3).eval a = 0 ∧ (e3 * (X - 3)).eval a = 0) ∧
    -- exactly one polynomial of this form, and also exactly one row of coefficients
    (∀ h : ZMod 4 → ZMod 4, (∃ p : (ZMod 4)[X], ∀ a, p.eval a = h a) →
      (∃! p : (ZMod 4)[X], (∃ c : Row, p = poly c) ∧ ∀ a, p.eval a = h a) ∧
      ∃! c : Row, ∀ a, (poly c).eval a = h a) ∧
    {h : ZMod 4 → ZMod 4 | ∃ p : (ZMod 4)[X], ∀ a, p.eval a = h a}.ncard = 64 ∧
    Nat.card (ZMod 4 → ZMod 4) = 256 := by
  refine ⟨fun a => ⟨?_, ?_, last_vanishes a⟩, ?_, ?_, ?_⟩
  · simp only [e2, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
    revert a
    decide
  · simp only [e3, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
    revert a
    decide
  · rintro h ⟨p, hp⟩
    obtain ⟨c, hc⟩ := exists_row p
    have hc' : ∀ a, (poly c).eval a = h a := fun a => (poly_eval c a).trans ((hc a).trans (hp a))
    have un : ∀ d : Row, (∀ a, (poly d).eval a = h a) → d = c := fun d hd =>
      value_injective (funext fun a => by rw [← poly_eval, ← poly_eval, hd, hc'])
    refine ⟨⟨poly c, ⟨⟨c, rfl⟩, hc'⟩, ?_⟩, c, hc', un⟩
    rintro _ ⟨⟨d, rfl⟩, hd⟩
    rw [un d hd]
  · have e : {h : ZMod 4 → ZMod 4 | ∃ p : (ZMod 4)[X], ∀ a, p.eval a = h a} = Set.range value := by
      ext h
      constructor
      · rintro ⟨p, hp⟩
        obtain ⟨c, hc⟩ := exists_row p
        exact ⟨c, funext fun a => (hc a).trans (hp a)⟩
      · rintro ⟨c, rfl⟩
        exact ⟨poly c, poly_eval c⟩
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ value_injective, Set.ncard_univ]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · simp [Nat.card_eq_fintype_card, ZMod.card]

end Arche.Developments.DoValuesDecide.Claim7
