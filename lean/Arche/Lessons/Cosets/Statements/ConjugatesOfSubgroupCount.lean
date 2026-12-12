import Mathlib

namespace Arche.Lessons.Cosets.Statements.ConjugatesOfSubgroupCount

open Subgroup
open scoped Cardinal

variable {G : Type*} [Group G]

private def conjugate (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

private theorem conjugate_mul (H : Subgroup G) (a b : G) :
    conjugate H (a * b) = conjugate (conjugate H b) a := by
  simp [conjugate, map_map, map_mul, MulAut.mul_def]

private theorem sameConjugate (H : Subgroup G) (a b : G) :
    conjugate H a = conjugate H b ↔ a⁻¹ * b ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq]
  change _ ↔ conjugate H (a⁻¹ * b) = H
  have undo : conjugate H 1 = H := by simp [conjugate, MulAut.one_def]
  constructor
  · intro h
    rw [conjugate_mul, ← h, ← conjugate_mul, inv_mul_cancel, undo]
  · intro h
    calc
      conjugate H a = conjugate (conjugate H (a⁻¹ * b)) a := by rw [h]
      _ = conjugate H b := by rw [← conjugate_mul, mul_inv_cancel_left]

/-- Source: grp.cosets.conjugates-of-subgroup-count. -/
theorem conjugatesOfSubgroupCount (H : Subgroup G) :
    let N := normalizer (H : Set G)
    let C := Set.range (fun g : G => H.map (MulAut.conj g).toMonoidHom)
    (∃ e : (G ⧸ N) ≃ C, ∀ g : G, (e (QuotientGroup.mk g)).1 = H.map (MulAut.conj g).toMonoidHom) ∧
      #C = #(G ⧸ N) ∧ (H.FiniteIndex → N.index ∣ H.index) := by
  dsimp only
  let N := normalizer (H : Set G)
  let C := Set.range (conjugate H)
  let f : (G ⧸ N) → C :=
    Quotient.lift (fun g => ⟨conjugate H g, g, rfl⟩) (fun a b h =>
      Subtype.ext ((sameConjugate H a b).mpr (QuotientGroup.leftRel_apply.mp h)))
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y h => QuotientGroup.eq.mpr ?_)
      exact (sameConjugate H x y).mp (congrArg Subtype.val h)
    · rintro ⟨_, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  let e := Equiv.ofBijective f bij
  exact ⟨⟨e, fun _ => rfl⟩, Cardinal.mk_congr e.symm, fun _ => index_dvd_of_le H.le_normalizer⟩

end Arche.Lessons.Cosets.Statements.ConjugatesOfSubgroupCount
