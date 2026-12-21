import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check08
open Matrix
/-- The line spanned by the first basis vector. -/
def line (F : Type) [Field F] : Submodule F (Fin 2 → F) := Submodule.span F {![1, 0]}
/-- The matrices that carry this line to itself. -/
abbrev Stab (F : Type) [Field F] :=
  {A : GeneralLinearGroup (Fin 2) F // (line F).map (toLin' A.val) = line F}
abbrev B (F : Type) [Field F] := {A : GeneralLinearGroup (Fin 2) F // A.val 1 0 = 0}
lemma fixes_iff (F : Type) [Field F] (A : GeneralLinearGroup (Fin 2) F) :
    (line F).map (toLin' A.val) = line F ↔ A.val 1 0 = 0 := by
  have image : toLin' A.val ![1, 0] = ![A.val 0 0, A.val 1 0] := by
    ext i
    fin_cases i <;> simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_two]
  unfold line
  rw [Submodule.map_span, Set.image_singleton, image]
  constructor
  · intro h
    have m : ![A.val 0 0, A.val 1 0] ∈ Submodule.span F {![(1 : F), 0]} :=
      h ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.mp m
    simpa using (congrFun e 1).symm
  · intro h
    have d : A.val.det ≠ 0 := (GeneralLinearGroup.det A).ne_zero
    rw [det_fin_two, h, mul_zero, sub_zero] at d
    have e : ![A.val 0 0, A.val 1 0] = A.val 0 0 • ![(1 : F), 0] := by
      ext i
      fin_cases i <;> simp [h]
    rw [e, Submodule.span_singleton_smul_eq (mul_ne_zero_iff.mp d).1.isUnit]
noncomputable def upper (F : Type) [Field F] (z : Fˣ × F × Fˣ) : B F :=
  ⟨GeneralLinearGroup.mkOfDetNeZero !![↑z.1,z.2.1;0,↑z.2.2]
    (by simp [det_fin_two]), rfl⟩
lemma parametrise (F : Type) [Field F] : Function.Bijective (upper F) := by
  constructor
  · intro a b h
    have e := congrArg (fun A : B F => A.val.val) h
    exact Prod.ext (Units.ext (congrFun (congrFun e 0) 0))
      (Prod.ext (congrFun (congrFun e 0) 1) (Units.ext (congrFun (congrFun e 1) 1)))
  · rintro ⟨A,h⟩
    have d : A.val.det ≠ 0 := (GeneralLinearGroup.det A).ne_zero
    rw [det_fin_two,h,mul_zero,sub_zero] at d
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp d
    refine ⟨(Units.mk0 _ a,A.val 0 1,Units.mk0 _ b),Subtype.ext (Units.ext ?_)⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h.symm
noncomputable def row (F : Type) [Field F] :=
  (Nat.card (Projectivization F (Fin 2 → F)),
   Nat.card (Matrix.GeneralLinearGroup (Fin 2) F), Nat.card (Stab F))
lemma counts (F : Type) [Field F] [Fintype F] :
    row F = (Fintype.card F + 1,
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F),
      (Fintype.card F - 1) * (Fintype.card F * (Fintype.card F - 1))) := by
  unfold row
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fixes_iff F))]
  rw [← Nat.card_congr (Equiv.ofBijective _ (parametrise F))]
  rw [Projectivization.card_of_finrank_two F _ (by simp), Matrix.card_GL_field,
    Fin.prod_univ_two, Nat.card_prod, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Nat.card_units]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem certificate : row (ZMod 3) = (4,48,12) ∧ row (ZMod 5) = (6,480,80) := by
  rw [counts, counts, ZMod.card, ZMod.card]
  decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check08
