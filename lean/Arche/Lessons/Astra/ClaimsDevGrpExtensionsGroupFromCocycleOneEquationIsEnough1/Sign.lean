import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Sign

/-- False denotes e, true denotes t. Only the product of two t's contributes k. -/
def table {n : ℕ} (k : ZMod n) (p q : ZMod n × Bool) : ZMod n × Bool :=
  (if p.2 then p.1 - q.1 + (if q.2 then k else 0) else p.1 + q.1, xor p.2 q.2)

theorem opening :
    (∀ p : ZMod 3 × Bool, table 1 (0, false) p = p ∧ table 1 p (0, false) = p) ∧
    (∀ p : ZMod 3 × Bool, Function.Bijective (table 1 p) ∧
      Function.Bijective (fun q => table 1 q p)) ∧
    (let u : ZMod 3 × Bool := (0, true)
     table 1 (table 1 u u) u = (1, true) ∧ table 1 u (table 1 u u) = (2, true)) := by
  refine ⟨by decide, ?_, by decide⟩
  have h : ∀ p q r : ZMod 3 × Bool,
      (table 1 p q = table 1 p r → q = r) ∧
      (table 1 q p = table 1 r p → q = r) := by decide
  intro p
  exact ⟨Finite.injective_iff_bijective.mp (fun {q r} => (h p q r).1),
    Finite.injective_iff_bijective.mp (fun {q r} => (h p q r).2)⟩

abbrev Pairs := ZMod 4 × Bool

def toQuaternion : Pairs ≃ QuaternionGroup 2 where
  toFun p := if p.2 then .xa (-p.1) else .a p.1
  invFun
    | .a i => (i, false)
    | .xa i => (-i, true)
  left_inv := by decide
  right_inv := by rintro (i | i) <;> simp

def toDihedral : Pairs ≃ DihedralGroup 4 where
  toFun p := if p.2 then .sr (-p.1) else .r p.1
  invFun
    | .r i => (i, false)
    | .sr i => (-i, true)
  left_inv := by decide
  right_inv := by rintro (i | i) <;> simp

/-- Identify the actual table with the multiplication transported from the indicated group. -/
def presents (k : ZMod 4) (G : Type) [Group G] : Prop :=
  ∃ g : Group Pairs, letI := g
                     (∀ p q : Pairs, p * q = table k p q) ∧ Nonempty (Pairs ≃* G)

theorem orderEight :
    presents 2 (QuaternionGroup 2) ∧
    (∀ a : ZMod 4, table 2 (a, true) (a, true) = (2, false)) ∧
    presents 0 (DihedralGroup 4) ∧
    Fintype.card (QuaternionGroup 2) = 8 ∧ Fintype.card (DihedralGroup 4) = 8 := by
  refine ⟨⟨toQuaternion.group, ?_, ⟨toQuaternion.mulEquiv⟩⟩, by decide,
    ⟨toDihedral.group, ?_, ⟨toDihedral.mulEquiv⟩⟩, QuaternionGroup.card, DihedralGroup.card⟩
  · change ∀ p q : Pairs, toQuaternion.symm (toQuaternion p * toQuaternion q) = table 2 p q
    decide
  · change ∀ p q : Pairs, toDihedral.symm (toDihedral p * toDihedral q) = table 0 p q
    decide

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Sign
