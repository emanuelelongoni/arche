import Arche.Lessons.CertFour.AbDual.CharacterBasics
import Arche.Lessons.CertFour.AbDual.ExtensionCount
import Arche.Lessons.CertFour.AbDual.ExtensionOneElement
import Arche.Lessons.CertFour.AbDual.Types

namespace Arche.Lessons.CertFour.AbDual.DualGroup
open Shared

/-- `G^[n] = (G ^ n)^⊥`: part 3 of `grp.abelian.character`. -/
theorem tors_dual (G : Type*) [CommGroup G] (n : ℕ) (hn : 0 < n) :
    tors (Dual G) n = perp (pows G n) := by
  ext χ
  exact CharacterBasics.pow_eq_one_iff_perp G n hn χ

/-- An isomorphism carries `n`-torsion to `n`-torsion and preserves orders. -/
theorem counts_of_equiv {G K : Type*} [CommGroup G] [CommGroup K] (φ : G ≃* K) :
    (∀ n : ℕ, Nat.card (tors K n) = Nat.card (tors G n)) ∧
      ∀ d : ℕ, Nat.card {χ : K // orderOf χ = d} = Nat.card {g : G // orderOf g = d} := by
  refine ⟨fun n => (Nat.card_congr (φ.toEquiv.subtypeEquiv fun g => ?_)).symm,
    fun d => (Nat.card_congr (φ.toEquiv.subtypeEquiv fun g => ?_)).symm⟩
  · change g ^ n = 1 ↔ φ g ^ n = 1
    rw [← map_pow, map_eq_one_iff φ φ.injective]
  · change orderOf g = d ↔ orderOf (φ g) = d
    rw [MulEquiv.orderOf_eq]

/-- Two isomorphisms differ by exactly one automorphism. -/
theorem torsor {G K : Type*} [Mul G] [Mul K] (φ ψ : G ≃* K) :
    ∃! α : MulAut G, ψ = α.trans φ := by
  refine ⟨ψ.trans φ.symm, ?_, fun α h => ?_⟩
  · ext g
    change ψ g = φ (φ.symm (ψ g))
    rw [φ.apply_symm_apply]
  · subst h
    ext g
    change α g = φ.symm (φ (α g))
    rw [φ.symm_apply_apply]

/-- Everything after the existence of an isomorphism. -/
theorem of_equiv {G : Type*} [CommGroup G] (φ : G ≃* Dual G) : DualGroupStatement G :=
  ⟨⟨φ.symm⟩, fun n hn => ⟨tors_dual G n hn, (counts_of_equiv φ).1 n⟩, (counts_of_equiv φ).2, torsor⟩

/-- Source: `grp.abelian.dual-group.proof-cyclic-factors`. -/
theorem byFactors (G : Type*) [CommGroup G] [Finite G] : DualGroupStatement G := by
  obtain ⟨s, Z, hZ, hc⟩ := exists_primary G
  obtain ⟨Φ, -, -⟩ := DualOfProduct.many Z hZ
  -- each factor is isomorphic to its dual, both being cyclic of the same order
  have hfac : ∀ i, Nonempty (Z i ≃* Dual (Z i)) := fun i => by
    have := (hc i).1
    obtain ⟨h1, h2⟩ := DualOfCyclic.card_dual (G := Z i)
    exact ⟨mulEquivOfCyclicCardEq h1.symm⟩
  let e := fun i => (hfac i).some
  exact of_equiv (hZ.equiv.symm.trans ((MulEquiv.piCongrRight fun i => e i).trans Φ.symm))

/-- Source: `grp.abelian.dual-group.proof-count-killed-characters`. -/
theorem byCounting (G : Type*) [CommGroup G] [Finite G] : DualGroupStatement G := by
  obtain ⟨-, h2, h3, -, -⟩ := ExtensionOneElement.characterExtension G
  have : Finite (Dual G) := Nat.finite_of_card_ne_zero (by rw [h3]; exact Nat.card_pos.ne')
  -- `|G^[n]| = [G : G ^ n] = |G[n]|`
  have counts : ∀ n : ℕ, 0 < n → Nat.card (tors (Dual G) n) = Nat.card (tors G n) := by
    intro n hn
    rw [tors_dual G n hn, (h2 (pows G n)).2.2]
    have h4 := card_tors_mul_card_pows G n
    rw [← (pows G n).index_mul_card] at h4
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h4).symm
  obtain ⟨φ⟩ := Types.nonempty_mulEquiv G (Dual G) counts
  exact of_equiv φ.symm

end Arche.Lessons.CertFour.AbDual.DualGroup
