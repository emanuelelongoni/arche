import Arche.Lessons.IntegerMatrices.EvenSubsets
import Arche.Lessons.IntegerMatrices.Bivectors
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! `GL_4` over the field with two elements is isomorphic to `A_8`
(`grp.linear.gl4-f2-is-a8`). -/

namespace Arche.Lessons.IntegerMatrices.GL4IsA8

open HyperbolicBases Equiv Equiv.Perm Matrix

/-- The order of `GL_4` is `15 · 14 · 12 · 8 = 20160`. -/
lemma card_GL4 : Nat.card (GL (Fin 4) F2) = 20160 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_four, ZMod.card]

/-- A subgroup of index `2` in a symmetric group is the alternating group: all transpositions are
conjugate, so none of them is in the subgroup, because they generate the group. -/
lemma index_two {α : Type*} [Fintype α] [DecidableEq α] {H : Subgroup (Perm α)} (h : H.index = 2) :
    H = alternatingGroup α := by
  have hn : H.Normal := Subgroup.normal_of_index_eq_two h
  have hs : ∀ x y : α, x ≠ y → swap x y ∉ H := by
    intro x y hxy hin
    have all : ∀ a b : α, a ≠ b → swap a b ∈ H := fun a b hab => by
      obtain ⟨g, hg⟩ := isConj_iff.mp (Perm.isConj_swap hxy hab)
      rw [← hg]; exact hn.conj_mem _ hin g
    have htop : H = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
      rintro _ ⟨a, b, hab, rfl⟩; exact all a b hab
    rw [htop, Subgroup.index_top] at h; omega
  -- so the homomorphism with the kernel `H` is the sign
  have key : ∀ σ : Perm α, σ ∈ H ↔ sign σ = 1 := by
    intro σ
    induction σ using Perm.swap_induction_on with
    | one => simp [one_mem]
    | swap_mul f x y hxy ih =>
      rw [Subgroup.mul_mem_iff_of_index_two h, ih, map_mul, sign_swap hxy]
      have h1 := hs x y hxy
      rcases Int.units_eq_one_or (sign f) with e | e <;> simp [h1, e]
  ext σ; rw [key, mem_alternatingGroup]

/-- The comparison of the two quadratic forms: an isomorphism of the two groups `O`. -/
lemma compare : ∃ j : O Bivectors.q' →* O EvenSubsets.q, Function.Injective j := by
  obtain ⟨φ, hφ⟩ := transport Bivectors.isQ' EvenSubsets.isQ Bivectors.hb' EvenSubsets.hb
    Bivectors.card_W EvenSubsets.card_V
  let c : (Module.End F2 Bivectors.W)ˣ →* (Module.End F2 EvenSubsets.V)ˣ :=
    Units.map (φ.conjRingEquiv : _ ≃+* _).toMonoidHom
  have hc : ∀ g x, (c g).1 (φ x) = φ (g.1 x) := fun g x => by
    change φ (g.1 (φ.symm (φ x))) = _; rw [φ.symm_apply_apply]
  let j : O Bivectors.q' →* O EvenSubsets.q :=
    (c.comp (O Bivectors.q').subtype).codRestrict _ fun g v => by
      obtain ⟨x, rfl⟩ := φ.surjective v
      change EvenSubsets.q ((c g.1).1 (φ x)) = _
      rw [hc, hφ, hφ]; exact g.2 x
  refine ⟨j, fun g g' h => ?_⟩
  apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro x
  apply φ.injective
  rw [← hc, ← hc]
  exact congrArg (fun a : O EvenSubsets.q => a.1.1 (φ x)) h

/-- **`grp.linear.gl4-f2-is-a8.proof`.** `GL_4` over the field with two elements is isomorphic to
`A_8`, and both groups have the order `20160 = 8! / 2`. -/
theorem gl4IsA8 : Nonempty (GL (Fin 4) (ZMod 2) ≃* alternatingGroup (Fin 8)) ∧
    Nat.card (GL (Fin 4) (ZMod 2)) = 20160 ∧ Nat.card (alternatingGroup (Fin 8)) = 20160 ∧
    20160 = Nat.factorial 8 / 2 := by
  obtain ⟨j, hj⟩ := compare
  let e := (MulEquiv.ofBijective EvenSubsets.toO EvenSubsets.toO_bijective).symm
  -- `GL_4 → O(q') → O(q) ≅ S_8`
  let i : GL (Fin 4) F2 →* Perm (Fin 8) := (e.toMonoidHom.comp j).comp Bivectors.toO'
  have hi : Function.Injective i := e.injective.comp (hj.comp Bivectors.toO'_injective)
  have hcard : Nat.card i.range = 20160 := by
    rw [← card_GL4]; exact (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm
  have hidx : i.range.index = 2 := by
    have h := i.range.card_mul_index
    rw [hcard, Nat.card_perm, Nat.card_fin, show Nat.factorial 8 = 40320 by decide] at h
    omega
  have hA := index_two hidx
  refine ⟨⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hA)⟩, card_GL4, ?_, by decide⟩
  rw [← hA, hcard]

end Arche.Lessons.IntegerMatrices.GL4IsA8
