import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.IntervalCases

namespace Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check02
open MulAction
open scoped Classical

abbrev P := Equiv.Perm (Fin 7)
def g : P := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4

private theorem two {G X : Type*} [Group G] [MulAction G X] {x : X} {a : G}
    (hn : a ≠ 1) (hf : a • x = x) : Nontrivial (stabilizer G x) :=
  ⟨⟨⟨a,hf⟩, 1, fun h => hn (congrArg (fun y : stabilizer G x => y.val) h)⟩⟩

theorem certificate :
    (∀ (G X : Type*) [Group G] [MulAction G X] (x : X),
      (x ∈ fixedPoints G X ↔ stabilizer G x = ⊤) ∧
      (x ∈ fixedPoints G X ↔ orbit G x = {x}) ∧
      (x ∈ fixedPoints G X ↔ (stabilizer G x).index = 1) ∧
      (x ∈ fixedPoints G X ↔ ∀ a : G, x ∈ fixedBy X a)) ∧
    (let H := Subgroup.zpowers g
     ∃ a : H, a ≠ 1 ∧ a • (2 : Fin 7) = 2 ∧
       Nontrivial (stabilizer H (2 : Fin 7)) ∧ (2 : Fin 7) ∉ fixedPoints H (Fin 7)) ∧
    (let T := (⊥ : Subgroup P)
     (0 : Fin 7) ∈ fixedPoints T (Fin 7) ∧ (∀ a : T, a = 1) ∧
       Subsingleton (stabilizer T (0 : Fin 7))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ x
    have top : x ∈ fixedPoints G X ↔ stabilizer G x = ⊤ := by
      rw [mem_fixedPoints, eq_top_iff]
      exact ⟨fun h a _ => h a, fun h a => h (Subgroup.mem_top a)⟩
    refine ⟨top, ?_, top.trans Subgroup.index_eq_one.symm, Iff.rfl⟩
    constructor
    · intro h
      ext y
      exact ⟨by rintro ⟨a,rfl⟩; exact h a, by rintro rfl; exact mem_orbit_self _⟩
    · intro h a
      exact Set.mem_singleton_iff.mp (h ▸ mem_orbit x a : a • x ∈ ({x} : Set X))
  · let b : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
    have hn : b^3 ≠ 1 := fun h => (by decide : g^3 ≠ 1) (congrArg Subtype.val h)
    have hf : b^3 • (2 : Fin 7) = 2 := by change (g^3) 2 = 2; decide
    exact ⟨b^3, hn, hf, two hn hf,
      fun h => (by decide : g 2 ≠ 2) (h b)⟩
  · exact ⟨fun a => by rw [Subsingleton.elim a 1, one_smul], fun _ => Subsingleton.elim _ _, inferInstance⟩

#print axioms certificate
end Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check02
