import Arche.Developments.OneProof.Pictures

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in
the section "A picture is a point": the sheets inside each other.
-/

open Set Metric Pictures

/-- The corners at which the three copies are put. -/
noncomputable def corner : Fin 3 → Plane := ![!₂[0, 0], !₂[1 / 2, 0], !₂[1 / 4, 1 / 2]]

/-- One copy: half as large, and moved to its place. -/
noncomputable def copier (i : Fin 3) (x : Plane) : Plane := (1 / 2 : ℝ) • x + corner i

/-- The claim `m3`, with `T(A)` the union of the three copies of `A`. -/
theorem certificate :
    copies copier sheet ⊆ sheet ∧ Antitone (fun n => (copies copier)^[n] sheet) ∧
    (⋂ n, (copies copier)^[n] sheet).Nonempty ∧ IsCompact (⋂ n, (copies copier)^[n] sheet) ∧
    copies copier (⋂ n, (copies copier)^[n] sheet) = ⋂ n, (copies copier)^[n] sheet := by
  have hin : copies copier sheet ⊆ sheet := by
    intro x hx
    obtain ⟨i, a, ha, rfl⟩ := mem_copies.1 hx
    have h0 := ha 0
    have h1 := ha 1
    simp only [mem_Icc] at h0 h1
    intro j
    fin_cases i <;> fin_cases j <;> simp [copier, corner] <;> constructor <;> linarith
  exact ⟨hin, nested (fun i => by unfold copier; fun_prop) isCompact_sheet nonempty_sheet hin⟩

end Arche.Developments.OneProof.Claim3
