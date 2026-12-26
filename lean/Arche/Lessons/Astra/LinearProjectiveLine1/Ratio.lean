import Arche.Lessons.CertFour.LinIwasawa.Line

namespace Arche.Lessons.Astra.LinearProjectiveLine1.Ratio

open Arche.Lessons.CertFour.LinIwasawa.Line Matrix OnePoint
open Matrix.ProjGenLinGroup (mk)
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- The difference factor, deleted when exactly one argument is infinity. -/
def gap (x y : OnePoint F) : F :=
  OnePoint.rec (OnePoint.rec 0 (fun _ => (1 : F)) y)
    (fun u => OnePoint.rec 1 (fun v => u - v) y) x
@[simp] theorem gap_coe (x y : F) : gap (↑x) (↑y) = x-y := rfl
@[simp] theorem gap_inf (x : F) : gap (↑x : OnePoint F) ∞ = 1 := rfl
@[simp] theorem inf_gap (x : F) : gap ∞ (↑x : OnePoint F) = 1 := rfl
@[simp] theorem both_inf : gap (∞ : OnePoint F) ∞ = 0 := rfl

private def slope (y : OnePoint F) : F := gap ∞ y
private def offs (y : OnePoint F) : F := gap (↑(0 : F)) y

private theorem gap_lin (u : F) (x : OnePoint F) : gap (↑u) x = slope x * u + offs x := by
  induction x using OnePoint.rec <;> simp [slope, offs, sub_eq_add_neg]

private theorem gap_zero {x y : OnePoint F} : gap x y = 0 ↔ x = y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;> simp [sub_eq_zero]

private theorem det (x y : OnePoint F) (h : x ≠ y) :
    slope y * offs x - offs y * slope x ≠ 0 := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp_all [slope, offs, neg_add_eq_zero]

variable [DecidableEq F]

/-- Evaluation includes the pole, and also covers evaluation at infinity. -/
noncomputable def formula (T : Triple F) (z : OnePoint F) : OnePoint F :=
  open Classical in if z = T 0 then ∞ else
    ↑(gap z (T 1) * gap (T 2) (T 0) / (gap z (T 0) * gap (T 2) (T 1)))

private theorem explicit (T : Triple F) :
    ∃ g : PGL(2, F), g • T = std F ∧ ∀ z, g • z = formula T z := by
  let A := gap (T 2) (T 0)
  let B := gap (T 2) (T 1)
  have ha : A ≠ 0 := mt gap_zero.mp (T.injective.ne (by decide))
  have hb : B ≠ 0 := mt gap_zero.mp (T.injective.ne (by decide))
  have hd : slope (T 1) * A * (offs (T 0) * B) - offs (T 1) * A * (slope (T 0) * B) ≠ 0 := by
    convert mul_ne_zero (det (T 0) (T 1) (T.injective.ne (by decide))) (mul_ne_zero ha hb) using 1
    ring
  let g := mk (mat _ _ _ _ hd)
  have eval (z : OnePoint F) : g • z = formula T z := by
    unfold g formula
    rw [mk_smul]
    induction z using OnePoint.rec with
    | infty =>
      rw [smul_infty_eq_ite]
      change (if slope (T 0) * B = 0 then (∞ : OnePoint F) else ↑(slope (T 1) * A / (slope (T 0) * B))) = _
      split_ifs with h j
      · rfl
      · exact (j (gap_zero.mp ((mul_eq_zero.mp h).resolve_right hb))).elim
      · exact (h (mul_eq_zero.mpr (.inl (gap_zero.mpr (by assumption))))).elim
      · rfl
    | coe z =>
      rw [smul_some_eq_ite]
      change (if slope (T 0) * B * z + offs (T 0) * B = 0 then (∞ : OnePoint F)
        else ↑((slope (T 1) * A * z + offs (T 1) * A) / (slope (T 0) * B * z + offs (T 0) * B))) = _
      have lin (x : OnePoint F) (c : F) :
          slope x * c * z + offs x * c = gap (↑z) x * c := by rw [gap_lin]; ring
      split_ifs with h j
      · rfl
      · rw [lin] at h
        exact (j (gap_zero.mp ((mul_eq_zero.mp h).resolve_right hb))).elim
      · rw [lin] at h
        exact (h (mul_eq_zero.mpr (.inl (gap_zero.mpr (by assumption))))).elim
      · rw [lin, lin]
  refine ⟨g, eq_std ?_ ?_ ?_, eval⟩
  · change g • T 0 = _
    simp [eval, formula]
  · change g • T 1 = _
    simp [eval, formula, T.injective.ne (by decide : (1 : Fin 3) ≠ 0), gap_zero.mpr (rfl : T 1 = T 1)]
  · change g • T 2 = _
    rw [eval, formula, ite_eq_right (T.injective.ne (by decide : (2 : Fin 3) ≠ 0))]
    change (↑(B * A / (A * B)) : OnePoint F) = _
    rw [mul_comm B, div_self (mul_ne_zero ha hb)]

theorem triples (F : Type*) [Field F] [DecidableEq F] :
    (∀ T U : Triple F, ∃! g : PGL(2, F), g • T = U) ∧
    (∀ T : Triple F, ∀ g : PGL(2, F), g • T = std F → ∀ z, g • z = formula T z) ∧
    (∀ a b c d : OnePoint F, a ≠ b → c ≠ d → ∃ g : PGL(2, F), g • a = c ∧ g • b = d) ∧
    (∀ a b : OnePoint F, ∃ g : PGL(2, F), g • a = b) ∧
    (∀ [Finite F], Nat.card PGL(2, F) = Nat.card (Triple F) ∧ Nat.card (Triple F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T U
    obtain ⟨u, hu, _⟩ := explicit T
    obtain ⟨v, hv, _⟩ := explicit U
    refine ⟨v⁻¹ * u, by change (v⁻¹ * u) • T = U; rw [mul_smul, hu, ← hv, inv_smul_smul], ?_⟩
    intro g hg
    have fix : (v * g * u⁻¹) • std F = std F := by
      rw [mul_smul, mul_smul, ← hu, inv_smul_smul, hg, hv, hu]
    have eq : v * g * u⁻¹ = 1 := eq_one_of_fix (DFunLike.congr_fun fix 0)
      (DFunLike.congr_fun fix 1) (DFunLike.congr_fun fix 2)
    exact (eq_inv_mul_iff_mul_eq).mpr (mul_inv_eq_one.mp eq)
  · intro T g hg
    obtain ⟨u, hu, f⟩ := explicit T
    rwa [smul_left_cancel (hg.trans hu.symm)]
  · intro a b c d ab cd
    obtain ⟨T, rfl, rfl⟩ := exists_triple ab
    obtain ⟨U, rfl, rfl⟩ := exists_triple cd
    obtain ⟨g,hg⟩ := (sharp T U).exists
    exact ⟨g, DFunLike.congr_fun hg 0, DFunLike.congr_fun hg 1⟩
  · intro a b
    obtain ⟨g, _, rfl⟩ := from_infty a
    obtain ⟨h, _, rfl⟩ := from_infty b
    exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

  · intro inst
    exact ⟨card_pgl.trans card_triple.symm, card_triple⟩
end Arche.Lessons.Astra.LinearProjectiveLine1.Ratio
