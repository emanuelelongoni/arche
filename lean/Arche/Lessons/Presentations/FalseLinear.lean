import Arche.Lessons.Presentations.Golod
import Arche.Lessons.Presentations.Maltsev

namespace Arche.Lessons.Presentations.FalseLinear
open Matrix

/-- grp.presentations.false-linear.witness. Golod's group with two generators, for any prime `p`, is
residually finite, and it is not isomorphic to a group of matrices over a field of characteristic
`0`. -/
theorem witness (p : ℕ) (pp : p.Prime) :
    ∃ (G : Type) (_ : Group G), (∃ g : Fin 2 → G, Subgroup.closure (Set.range g) = ⊤) ∧
      (∀ x : G, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (r : G →* Q), r x ≠ 1) ∧
      ∀ (n : ℕ) (K : Type*) [Field K] [CharZero K] (H : Subgroup (GL (Fin n) K)),
        IsEmpty (G ≃* H) := by
  obtain ⟨G, _, inf, ⟨g, hg⟩, tors, sep⟩ := Golod.golod p pp 2 le_rfl
  refine ⟨G, inferInstance, ⟨g, hg⟩, sep, fun n K _ _ H => ⟨fun e => ?_⟩⟩
  have fg : Group.FG G := Group.isMulFG_iff_finite.mpr ⟨_, Set.finite_range g, hg⟩
  have fgH : H.FG := IsMulFG.of_surjective e e.surjective
  -- each element has finite order, so the group would be finite
  have : Finite H := Maltsev.schur H fgH fun h => by
    obtain ⟨k, hk⟩ := tors (e.symm h)
    have : IsOfFinOrder (e.symm h) :=
      orderOf_pos_iff.mp (hk ▸ Nat.pow_pos pp.pos)
    simpa using e.toMonoidHom.isOfFinOrder this
  exact not_finite_iff_infinite.mpr inf (Finite.of_equiv H e.symm.toEquiv)

/-- The false statement, for every field of characteristic `0` in the universe `u`. -/
theorem refuted : ¬ ∀ (G : Type) [Group G], Group.FG G → Group.ResiduallyFinite G →
    ∃ (n : ℕ) (K : Type u) (_ : Field K) (_ : CharZero K) (H : Subgroup (GL (Fin n) K)),
      Nonempty (G ≃* H) := by
  intro h
  obtain ⟨G, _, ⟨g, hg⟩, sep, no⟩ := witness 2 Nat.prime_two
  obtain ⟨n, K, _, _, H, ⟨e⟩⟩ := h G (Group.isMulFG_iff_finite.mpr ⟨_, Set.finite_range g, hg⟩)
    (Group.residuallyFinite_of_forall_exists_finite_monoidHom sep)
  exact (no n K H).false e

end Arche.Lessons.Presentations.FalseLinear
