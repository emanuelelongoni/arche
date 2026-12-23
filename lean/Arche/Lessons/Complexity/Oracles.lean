import Arche.Lessons.Complexity.MachineHidden
import Arche.Lessons.Complexity.MachineCollapse

/-!
# The question P = NP with an oracle

The two parts of the atom logic.complexity.oracles. The machines with an oracle and the classes
`P A` and `NP A` are defined in `MachineOracle`. Part (a) is proved in `MachineCollapse`, with the
constructions of `MachineUniversal`, `MachineDescribe`, `MachineTiles`, `MachineCall` and
`MachineClock`; part (b) is proved in `MachineHidden`.
-/

namespace Arche.Lessons.Complexity.Oracles

open Machine

/-- logic.complexity.oracles.proof. (a) There is an oracle `A` with `P A = NP A`. (b) There is an
oracle `B` with `P B ≠ NP B`. -/
theorem oracles : (∃ A : Set (List Bool), P A = NP A) ∧ ∃ B : Set (List Bool), P B ≠ NP B :=
  ⟨⟨Collapse.strong, Collapse.collapse⟩, Machine.hidden⟩

end Arche.Lessons.Complexity.Oracles
