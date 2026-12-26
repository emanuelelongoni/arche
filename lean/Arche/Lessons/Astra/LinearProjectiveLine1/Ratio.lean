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

abbrev Quad (F : Type*) := Fin 4 ↪ OnePoint F
abbrev Param (F : Type*) [Field F] := {x : F // x ≠ 0 ∧ x ≠ 1}
abbrev Orbits (F : Type*) [Field F] [DecidableEq F] :=
  Quotient (MulAction.orbitRel PGL(2, F) (Quad F))

def head (Q : Quad F) : Triple F :=
  (⟨Fin.castSucc, Fin.castSucc_injective _⟩ : Fin 3 ↪ Fin 4).trans Q

def canonical (x : Param F) : Quad F :=
  ⟨![∞, ((0 : F) : OnePoint F), ((1 : F) : OnePoint F), (x.1 : OnePoint F)], by
    have a := x.2.1
    have b := x.2.2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

noncomputable def normTo (Q : Quad F) : PGL(2, F) := (explicit (head Q)).choose

private theorem norm_head (Q : Quad F) : normTo Q • head Q = std F :=
  (explicit (head Q)).choose_spec.1

private theorem maps (Q : Quad F) :
    ∃ x : Param F, normTo Q • Q = canonical x := by
  let R := normTo Q • Q
  have h0 : R 0 = ∞ := DFunLike.congr_fun (norm_head Q) 0
  have h1 : R 1 = ((0 : F) : OnePoint F) := DFunLike.congr_fun (norm_head Q) 1
  have h2 : R 2 = ((1 : F) : OnePoint F) := DFunLike.congr_fun (norm_head Q) 2
  obtain ⟨x, hx⟩ := ne_infty_iff_exists.mp (show R 3 ≠ ∞ by
    rw [← h0]; exact R.injective.ne (by decide))
  have x0 : x ≠ 0 := fun e => R.injective.ne (by decide : (3 : Fin 4) ≠ 1)
    (hx.symm.trans ((congrArg (fun t : F => (t : OnePoint F)) e).trans h1.symm))
  have x1 : x ≠ 1 := fun e => R.injective.ne (by decide : (3 : Fin 4) ≠ 2)
    (hx.symm.trans ((congrArg (fun t : F => (t : OnePoint F)) e).trans h2.symm))
  refine ⟨⟨x, x0, x1⟩, ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact hx.symm

noncomputable def cr (Q : Quad F) : Param F := (maps Q).choose

private theorem normalized (Q : Quad F) : normTo Q • Q = canonical (cr Q) :=
  (maps Q).choose_spec

private theorem cr_value (Q : Quad F) : ((cr Q).1 : OnePoint F) = normTo Q • Q 3 :=
  (DFunLike.congr_fun (normalized Q) 3).symm

private theorem inv (g : PGL(2, F)) (Q : Quad F) : cr (g • Q) = cr Q := by
  have key : normTo (g • Q) * g = normTo Q := by
    apply smul_left_cancel (T := head Q)
    rw [mul_smul, norm_head Q]
    exact norm_head (g • Q)
  apply Subtype.ext
  apply coe_eq_coe.mp
  rw [cr_value, cr_value]
  change normTo (g • Q) • g • Q 3 = _
  rw [← mul_smul, key]

private theorem unique (Q R : Quad F) (h : cr Q = cr R) :
    ∃! g : PGL(2, F), g • Q = R := by
  have hs : ((normTo R)⁻¹ * normTo Q) • Q = R := by
    rw [mul_smul, normalized, h, ← normalized R, inv_smul_smul]
  refine ⟨_, hs, ?_⟩
  intro g hg
  exact smul_left_cancel (T := head Q) (congrArg head (hg.trans hs.symm))

private theorem rep (x : Param F) : cr (canonical x) = x := by
  have h : normTo (canonical x) = 1 := by
    apply smul_left_cancel (T := head (canonical x))
    rw [norm_head, one_smul]
    ext i
    fin_cases i <;> rfl
  apply Subtype.ext
  apply coe_eq_coe.mp
  rw [cr_value, h, one_smul]
  rfl

noncomputable def classify (F : Type*) [Field F] [DecidableEq F] : Orbits F ≃ Param F where
  toFun := Quotient.lift cr (by
    intro Q R h
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply.mp h)
    rw [← hg, inv])
  invFun := fun x => Quotient.mk _ (canonical x)
  left_inv := by
    refine Quotient.ind ?_
    intro Q
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨_, normalized Q⟩)
  right_inv := rep

private theorem card [Finite F] : Nat.card (Orbits F) = Nat.card F - 2 := by
  let := Fintype.ofFinite F
  let e : Param F ≃ {x : F // ¬(x = 0 ∨ x = 1)} := Equiv.subtypeEquivRight (fun _ => not_or.symm)
  rw [Nat.card_congr ((classify F).trans e), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne zero_ne_one]

private theorem four [Finite F] :
    (Nonempty (Quad F) ∧ ∀ Q R : Quad F, ∃ g : PGL(2, F), g • Q = R) ↔ Nat.card F = 3 := by
  have count := card (F := F)
  have one : Nat.card (Orbits F) = 1 ↔ Nat.card F = 3 := by omega
  rw [← one, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨⟨Q⟩, h⟩
    refine ⟨⟨?_⟩, ⟨Quotient.mk _ Q⟩⟩
    exact Quotient.ind₂ (fun R S => Quotient.sound (MulAction.orbitRel_apply.mpr (h S R)))
  · rintro ⟨sub, ⟨o⟩⟩
    refine ⟨⟨o.out⟩, fun Q R => ?_⟩
    have eq : Quotient.mk (MulAction.orbitRel PGL(2, F) (Quad F)) R = Quotient.mk _ Q :=
      sub.elim _ _
    exact MulAction.orbitRel_apply.mp (Quotient.exact eq)

/-- The cross-ratio lies in the punctured field. The gap formula omits
both factors containing infinity. Orbits are classified even in size two,
when the orbit space and the parameter space are both empty. -/
theorem crossRatio (F : Type*) [Field F] [DecidableEq F] :
    (∀ Q : Quad F, ∀ g : PGL(2, F), g • head Q = std F →
      ((cr Q).1 : OnePoint F) = g • Q 3) ∧
    (∀ Q : Quad F, (cr Q).1 =
      gap (Q 3) (Q 1) * gap (Q 2) (Q 0) / (gap (Q 3) (Q 0) * gap (Q 2) (Q 1))) ∧
    (∀ (g : PGL(2, F)) (Q : Quad F), cr (g • Q) = cr Q) ∧
    (∀ Q R : Quad F, ((∃ g : PGL(2, F), g • Q = R) ↔ cr Q = cr R) ∧
      (cr Q = cr R → ∃! g : PGL(2, F), g • Q = R)) ∧
    (∀ x : Param F, cr (canonical x) = x) ∧
    (∃ E : Orbits F ≃ Param F, ∀ Q, E (Quotient.mk _ Q) = cr Q) ∧
    (∀ [Finite F], Nat.card (Orbits F) = Nat.card F - 2 ∧
      ((Nonempty (Quad F) ∧ ∀ Q R : Quad F, ∃ g : PGL(2, F), g • Q = R) ↔ Nat.card F = 3)) := by
  refine ⟨?_, ?_, inv, ?_, rep, ⟨classify F, fun _ => rfl⟩, ⟨card, four⟩⟩
  · intro Q g hg
    rw [cr_value, smul_left_cancel (hg.trans (norm_head Q).symm)]
  · intro Q
    apply coe_eq_coe.mp
    have h : Q 3 ≠ head Q 0 := Q.injective.ne (by decide : (3 : Fin 4) ≠ 0)
    rw [cr_value, (triples F).2.1 _ _ (norm_head Q), formula, ite_eq_right h]
    rfl
  · intro Q R
    refine ⟨⟨?_, fun h => (unique Q R h).exists⟩, unique Q R⟩
    rintro ⟨g, rfl⟩
    exact (inv g Q).symm

end Arche.Lessons.Astra.LinearProjectiveLine1.Ratio
