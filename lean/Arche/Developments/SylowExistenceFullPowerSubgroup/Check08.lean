import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check08
def counts {G : Type} [Fintype G] [DecidableEq G] (mul : G → G → G) (k d : ℕ) :=
  let orbits := (Finset.univ.powersetCard k).image fun S =>
    Finset.univ.image fun g => S.image (mul g)
  (orbits.filter fun o => o.card = d).card
abbrev P := Equiv.Perm (Fin 3)
set_option maxHeartbeats 1500000 in
theorem certificate : counts ((· * ·) : P → P → P) 3 2 = 1 ∧
    counts ((· * ·) : P → P → P) 3 6 = 3 ∧
    counts ((· + ·) : ZMod 6 → ZMod 6 → ZMod 6) 2 3 = 1 ∧
    counts ((· + ·) : ZMod 6 → ZMod 6 → ZMod 6) 2 6 = 2 := by decide
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check08
