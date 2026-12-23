import Mathlib

namespace Arche.Lessons.TruthInStructures.FalseSize

open FirstOrder FirstOrder.Language Cardinal

/-- logic.models.false-size.witness for every countable signature on the reals. -/
theorem smaller {L : FirstOrder.Language.{0,0}} [L.Structure ℝ]
    (hL : L.card ≤ ℵ₀) (T : L.Theory) [h : ℝ ⊨ T] :
    ∃ S : L.ElementarySubstructure ℝ, #S = ℵ₀ ∧ S ⊨ T ∧ IsEmpty (S ≃[L] ℝ) := by
  obtain ⟨N, _, size⟩ := exists_elementarySubstructure_card_eq L (∅ : Set ℝ)
    (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simpa) (by simp)
  simp only [lift_id] at size
  have models := (N.theory_model_iff T).mpr h
  refine ⟨N, size, models, ⟨fun e => ?_⟩⟩
  have impossible := (mk_congr e.toEquiv).symm.trans size
  exact (not_le_of_gt (aleph0_lt_mk : ℵ₀ < #ℝ)) impossible.le

-- The two constants are 0 and 1, the unary operation is negation,
-- and the two binary operations are addition and multiplication.
abbrev orderedRings : FirstOrder.Language.{0,0} :=
  ⟨fun n => Fin (if n = 0 ∨ n = 2 then 2 else if n = 1 then 1 else 0),
    fun n => Fin (if n = 2 then 1 else 0)⟩

noncomputable instance : orderedRings.Structure ℝ where
  funMap := fun {n} f x =>
    if h : 2 ≤ n then
      if f.val = 0 then x ⟨0,by omega⟩ + x ⟨1,h⟩ else x ⟨0,by omega⟩ * x ⟨1,h⟩
    else if h : 0 < n then -x ⟨0,h⟩
    else if f.val = 0 then 0 else 1
  RelMap := fun {n} _ x => if h : 2 ≤ n then x ⟨0,by omega⟩ < x ⟨1,h⟩ else False

/-- logic.models.false-size.witness specialized to the ordered real field. -/
theorem countermodel (T : orderedRings.Theory) [ℝ ⊨ T] :
    ∃ S : orderedRings.ElementarySubstructure ℝ, #S = ℵ₀ ∧ S ⊨ T ∧
      IsEmpty (S ≃[orderedRings] ℝ) := by
  apply smaller _ T
  unfold FirstOrder.Language.card Symbols orderedRings
  exact mk_le_aleph0

end Arche.Lessons.TruthInStructures.FalseSize
