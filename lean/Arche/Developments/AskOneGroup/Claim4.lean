import Arche.Developments.AskOneGroup.Claim2
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.AskOneGroup.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.universal.represented.ask-one-group`, stated in the problem "Which
rules can be undone?". `pairs` is the functor `F` of the commuting pairs. In Lean `α ≫ β` means: first `α`
and then `β`. A matrix `M` has the rows `M 0 0, M 0 1` (in the text `p, q`) and `M 1 0, M 1 1` (`r, s`).
-/

open CategoryTheory
open Arche.Lessons.First.W3Natural.PowerMaps
open Arche.Lessons.First.W3Universal.Questions
open Arche.Developments.AskOneGroup.Claim2 (rules_bijective)

universe u

/-- The integer matrices with two rows and two columns. -/
abbrev Mat : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- The rule `(b, c) ↦ (b ^ p c ^ q, b ^ r c ^ s)`. -/
def rule (M : Mat) : pairs.{u} ⟶ pairs.{u} where
  app B := TypeCat.ofHom fun x =>
    ⟨(x.1.1 ^ M 0 0 * x.1.2 ^ M 0 1, x.1.1 ^ M 1 0 * x.1.2 ^ M 1 1), by
      have h : Commute x.1.1 x.1.2 := x.2
      exact (((Commute.refl _).zpow_zpow _ _).mul_right (h.zpow_zpow _ _)).mul_left
        ((h.symm.zpow_zpow _ _).mul_right ((Commute.refl _).zpow_zpow _ _))⟩
  naturality B C f := by
    ext x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change f.hom x.1.1 ^ M 0 0 * f.hom x.1.2 ^ M 0 1 = f.hom (x.1.1 ^ M 0 0 * x.1.2 ^ M 0 1)
      rw [map_mul, map_zpow, map_zpow]
    · change f.hom x.1.1 ^ M 1 0 * f.hom x.1.2 ^ M 1 1 = f.hom (x.1.1 ^ M 1 0 * x.1.2 ^ M 1 1)
      rw [map_mul, map_zpow, map_zpow]

/-- The four integers of a pair of elements of `Z × Z`. -/
def table (x : pairs.{u}.obj (GrpCat.of (Z.{u} × Z.{u}))) : Mat :=
  !![value x.1.1.1, value x.1.1.2; value x.1.2.1, value x.1.2.2]

theorem table_injective : Function.Injective table.{u} := by
  intro x y h
  have e (i j : Fin 2) : table x i j = table y i j := by rw [h]
  exact Subtype.ext (Prod.ext (Prod.ext (ULift.ext (e 0 0)) (ULift.ext (e 0 1)))
    (Prod.ext (ULift.ext (e 1 0)) (ULift.ext (e 1 1))))

/-- The four integers of a rule: its answer for the pair `((1, 0), (0, 1))`. -/
def numbers (α : pairs.{u} ⟶ pairs.{u}) : Mat := table (α.app (GrpCat.of (Z.{u} × Z.{u})) basis)

/-- A rule is known by its four integers. -/
theorem numbers_injective : Function.Injective numbers.{u} := fun _ _ h =>
  (rules_bijective pairs pairs_universal).1 (table_injective h)

/-- The four integers of the rule `M` followed by the rule `N`. -/
theorem numbers_comp (M N : Mat) : numbers (rule.{u} M ≫ rule N) = N * M := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change N 0 0 * (M 0 0 * 1 + M 0 1 * 0) + N 0 1 * (M 1 0 * 1 + M 1 1 * 0) = N 0 0 * M 0 0 + N 0 1 * M 1 0
    ring
  · change N 0 0 * (M 0 0 * 0 + M 0 1 * 1) + N 0 1 * (M 1 0 * 0 + M 1 1 * 1) = N 0 0 * M 0 1 + N 0 1 * M 1 1
    ring
  · change N 1 0 * (M 0 0 * 1 + M 0 1 * 0) + N 1 1 * (M 1 0 * 1 + M 1 1 * 0) = N 1 0 * M 0 0 + N 1 1 * M 1 0
    ring
  · change N 1 0 * (M 0 0 * 0 + M 0 1 * 1) + N 1 1 * (M 1 0 * 0 + M 1 1 * 1) = N 1 0 * M 0 1 + N 1 1 * M 1 1
    ring

theorem rule_one : rule.{u} 1 = 𝟙 pairs := by
  ext B x
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change x.1.1 ^ (1 : ℤ) * x.1.2 ^ (0 : ℤ) = x.1.1
    rw [zpow_one, zpow_zero, mul_one]
  · change x.1.1 ^ (0 : ℤ) * x.1.2 ^ (1 : ℤ) = x.1.2
    rw [zpow_one, zpow_zero, one_mul]

theorem numbers_rule (M : Mat) : numbers (rule.{u} M) = M := by
  have h := numbers_comp.{u} M 1
  rwa [rule_one, Category.comp_id, Matrix.one_mul] at h

theorem rule_comp (M N : Mat) : rule.{u} M ≫ rule N = rule (N * M) :=
  numbers_injective ((numbers_comp M N).trans (numbers_rule _).symm)

theorem rule_numbers (α : pairs.{u} ⟶ pairs.{u}) : rule (numbers α) = α :=
  numbers_injective (numbers_rule _)

/-- The matrix with the rows `s, -q` and `-r, p`, multiplied by `ps - qr`. -/
def undo (M : Mat) : Mat := (M 0 0 * M 1 1 - M 0 1 * M 1 0) • !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- If `ps - qr` is `1` or `-1`, this matrix is an inverse. -/
theorem undo_mul (M : Mat) (h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1) :
    undo M * M = 1 ∧ M * undo M = 1 := by
  have sq : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 1 := by
    rcases h with h | h <;> rw [h] <;> rfl
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [undo, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Claim `m4`. For each integer matrix the maps `(b, c) ↦ (b ^ p c ^ q, b ^ r c ^ s)` are a natural
transformation from the commuting pairs to the commuting pairs, and every one is of this form for exactly
one matrix. The rule of `M` followed by the rule of `N` is the rule of the product `N M`, and the rule that
changes nothing belongs to the identity matrix. There is a rule that undoes the rule of `M`, before it and
after it, exactly if `ps - qr` is `1` or `-1`, and then it is the rule of `undo M`. -/
theorem certificate :
    (∀ (M : Mat) (B : GrpCat.{u}) (x : pairs.obj B),
      ((rule M).app B x).1 = (x.1.1 ^ M 0 0 * x.1.2 ^ M 0 1, x.1.1 ^ M 1 0 * x.1.2 ^ M 1 1)) ∧
    (∀ α : pairs.{u} ⟶ pairs.{u}, ∃! M : Mat, α = rule M) ∧
    (∀ M N : Mat, rule.{u} M ≫ rule N = rule (N * M)) ∧
    rule.{u} 1 = 𝟙 pairs ∧
    (∀ M : Mat, (∃ β : pairs.{u} ⟶ pairs.{u}, rule M ≫ β = 𝟙 pairs ∧ β ≫ rule M = 𝟙 pairs) ↔
      M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1) ∧
    ∀ M : Mat, (M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1) →
      rule.{u} M ≫ rule (undo M) = 𝟙 pairs ∧ rule.{u} (undo M) ≫ rule M = 𝟙 pairs := by
  have back : ∀ M : Mat, (M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1) →
      rule.{u} M ≫ rule (undo M) = 𝟙 pairs ∧ rule.{u} (undo M) ≫ rule M = 𝟙 pairs := fun M h => by
    rw [rule_comp, rule_comp, (undo_mul M h).1, (undo_mul M h).2, rule_one]
    exact ⟨rfl, rfl⟩
  refine ⟨fun _ _ _ => rfl, fun α => ⟨numbers α, (rule_numbers α).symm, fun M hM => ?_⟩, rule_comp,
    rule_one, fun M => ⟨?_, fun h => ⟨_, back M h⟩⟩, back⟩
  · rw [hM, numbers_rule]
  · rintro ⟨β, h, -⟩
    rw [← rule_numbers β, rule_comp, ← rule_one] at h
    have e : numbers β * M = 1 := by
      rw [← numbers_rule.{u} (numbers β * M), h, numbers_rule]
    have d := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two M] at d
    exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans d)

end Arche.Developments.AskOneGroup.Claim4
