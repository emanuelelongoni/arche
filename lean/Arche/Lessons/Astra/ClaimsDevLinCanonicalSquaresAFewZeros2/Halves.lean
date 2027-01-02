import Arche.Lessons.Operator.Chains

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Halves
open Arche.Lessons.Operator.Chains
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The nonzero condition on every term follows because these terms form a basis. -/
def ChainBasis {I : Type*} (S : End K V) (m : I → ℕ) (v : I → V) :=
  (∀ i, 0 < m i) ∧ (∀ i, (S ^ m i) (v i) = 0) ∧
  ∃ b : Basis (Idx m) K V, ∀ i j, b ⟨i,j⟩ = (S ^ j.val) (v i)

private abbrev old : Fin 2 → ℕ := ![7,4]
private abbrev new : Fin 4 → ℕ := ![4,3,2,2]
private abbrev parent : Fin 4 → Fin 2 := ![0,0,1,1]
private abbrev offset : Fin 4 → ℕ := ![0,1,0,1]

/-- Even and odd powers in each old chain enumerate its terms exactly once. -/
private def interleave : Idx new ≃ Idx old where
  toFun := fun ⟨i,j⟩ => ⟨parent i, ⟨2 * j.val + offset i, by
    have := j.isLt
    fin_cases i <;> simp [parent, old, new, offset] at * <;> omega⟩⟩
  invFun := fun ⟨i,j⟩ => ⟨⟨2 * i.val + j.val % 2, by omega⟩, ⟨j.val / 2, by
    have h : ∀ i : Fin 2, ∀ j : Fin (old i),
        j.val / 2 < new ⟨2 * i.val + j.val % 2, by omega⟩ := by decide
    exact h i j⟩⟩
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

private lemma unique {I J : Type*} [Fintype I] [Fintype J] {T : End K V}
    {m : I → ℕ} {l : J → ℕ} {v : I → V} {w : J → V}
    (h : ChainBasis T m v) (g : ChainBasis T l w) :
    ∃ e : I ≃ J, ∀ i, l (e i) = m i := by
  obtain ⟨hp, hv, b, hb⟩ := h
  obtain ⟨hq, hw, d, hd⟩ := g
  have eq (k : ℕ) : Fintype.card {i // m i = k} = Fintype.card {j // l j = k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    cases k with
    | zero =>
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hp i).ne',
        Finset.sum_eq_zero fun j _ => ite_eq_right (hq j).ne']
    | succ k =>
      simpa only [eq_comm] using ((lengths T m v hv b hb k).2.trans
        (lengths T l w hw d hd k).2.symm)
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (eq c),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem halves (S : End K V) (v : Fin 2 → V) (h : ChainBasis S ![7,4] v) :
    ChainBasis (S ^ 2) ![4,3,2,2] ![v 0, S (v 0), v 1, S (v 1)] ∧
    ∀ {I : Type*} [Fintype I] (m : I → ℕ) (w : I → V), ChainBasis (S ^ 2) m w →
      ∃ e : Fin 4 ≃ I, ∀ i, m (e i) = ![4,3,2,2] i := by
  obtain ⟨_, ends, b, hb⟩ := h
  let u := ![v 0, S (v 0), v 1, S (v 1)]
  have start (i : Fin 4) : u i = (S ^ offset i) (v (parent i)) := by
    fin_cases i <;> simp [u,offset,parent]
  have result : ChainBasis (S ^ 2) new u := by
    refine ⟨by decide, fun i => ?_, b.reindex interleave.symm, fun i j => ?_⟩
    · have le : old (parent i) ≤ 2 * new i + offset i := by revert i; decide
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' le
      rw [start, ← pow_mul, ← mul_apply_eq_comp, ← pow_add, hk, pow_add, mul_apply_eq_comp,
        ends, map_zero]
    · rw [Basis.reindex_apply, Equiv.symm_symm, start, ← pow_mul, ← mul_apply_eq_comp, ← pow_add]
      exact hb (parent i) ⟨2 * j.val + offset i, (interleave ⟨i,j⟩).2.isLt⟩
  exact ⟨result, fun _ _ g => unique result g⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Halves
