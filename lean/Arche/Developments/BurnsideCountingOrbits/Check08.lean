import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check08

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-08`.

In S3, for three pairs of subgroups (H, K), H acts on the left cosets gK by left
multiplication. The claim counts the cosets fixed by e, the cosets fixed by each h ≠ e in H,
and the double cosets HgK:

* H = A3, K = {e, (1 2)}: 3, 0, 1.
* H = {e, (1 2)}, K = {e, (1 3)}: 3, 1, 2.
* H = K = A3: 2, 2, 2.

It also certifies that the sets are the named subgroups, that in each row the average of the
fixed-coset counts over H equals the number of double cosets, and the facts used in the
explanation (the conjugators in row 2 and the sizes of the double cosets in rows 2 and 3).
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup A3 = {e, (1 2 3), (1 3 2)}. -/
def A₃ : Finset S3 := {1, finRotate 3, (finRotate 3)⁻¹}

/-- The subgroup {e, (1 2)}. -/
def T12 : Finset S3 := {1, Equiv.swap 0 1}

/-- The subgroup {e, (1 3)}. -/
def T13 : Finset S3 := {1, Equiv.swap 0 2}

/-- The left coset gK. -/
def coset (K : Finset S3) (g : S3) : Finset S3 :=
  K.image (fun k => g * k)

/-- The set of left cosets of K. -/
def cosets (K : Finset S3) : Finset (Finset S3) :=
  Finset.univ.image (coset K)

/-- The left cosets of K fixed by h acting by left multiplication. -/
def fixedCosets (K : Finset S3) (h : S3) : Finset (Finset S3) :=
  (cosets K).filter (fun c => c.image (fun x => h * x) = c)

/-- The double coset HgK. -/
def dcoset (H K : Finset S3) (g : S3) : Finset S3 :=
  (H ×ˢ K).image (fun p => p.1 * g * p.2)

/-- The set of double cosets HgK. -/
def dcosets (H K : Finset S3) : Finset (Finset S3) :=
  Finset.univ.image (dcoset H K)

/-- The sets are the named subgroups. -/
theorem the_sets_are_the_named_subgroups :
    (∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
    ((1 : S3) ∈ A₃ ∧ ∀ a ∈ A₃, ∀ b ∈ A₃, a * b ∈ A₃ ∧ a⁻¹ ∈ A₃) ∧
    ((1 : S3) ∈ T12 ∧ ∀ a ∈ T12, ∀ b ∈ T12, a * b ∈ T12 ∧ a⁻¹ ∈ T12) ∧
    ((1 : S3) ∈ T13 ∧ ∀ a ∈ T13, ∀ b ∈ T13, a * b ∈ T13 ∧ a⁻¹ ∈ T13) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    simp only [Equiv.Perm.mem_alternatingGroup]
    revert σ
    decide
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- Row 1: H = A3, K = {e, (1 2)}. -/
theorem row1 :
    (fixedCosets T12 1).card = 3 ∧
    (∀ h ∈ A₃, h ≠ 1 → (fixedCosets T12 h).card = 0) ∧
    (dcosets A₃ T12).card = 1 := by
  decide

/-- Row 2: H = {e, (1 2)}, K = {e, (1 3)}. -/
theorem row2 :
    (fixedCosets T13 1).card = 3 ∧
    (∀ h ∈ T12, h ≠ 1 → (fixedCosets T13 h).card = 1) ∧
    (dcosets T12 T13).card = 2 := by
  decide

/-- Row 3: H = K = A3. -/
theorem row3 :
    (fixedCosets A₃ 1).card = 2 ∧
    (∀ h ∈ A₃, h ≠ 1 → (fixedCosets A₃ h).card = 2) ∧
    (dcosets A₃ A₃).card = 2 := by
  decide

/-- The average of the fixed-coset counts over H is the number of double cosets. -/
theorem averages :
    (∑ h ∈ A₃, (fixedCosets T12 h).card = A₃.card * (dcosets A₃ T12).card) ∧
    (∑ h ∈ T12, (fixedCosets T13 h).card = T12.card * (dcosets T12 T13).card) ∧
    (∑ h ∈ A₃, (fixedCosets A₃ h).card = A₃.card * (dcosets A₃ A₃).card) := by
  decide

/-- Facts used in the explanation. -/
theorem explanation_facts :
    ((∀ g : S3, g⁻¹ * Equiv.swap 0 1 * g = Equiv.swap 0 2 ↔
        (g = Equiv.swap 1 2 ∨ g = finRotate 3)) ∧
      ({Equiv.swap 1 2, finRotate 3} : Finset S3) = coset T13 (Equiv.swap 1 2)) ∧
    ((dcosets T12 T13).image Finset.card = {4, 2} ∧ (dcoset T12 T13 1).card = 4) ∧
    (dcosets A₃ A₃ = {A₃, Finset.univ \ A₃}) := by
  decide

/-- The whole check. -/
theorem certificate :
    ((∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
      ((1 : S3) ∈ A₃ ∧ ∀ a ∈ A₃, ∀ b ∈ A₃, a * b ∈ A₃ ∧ a⁻¹ ∈ A₃) ∧
      ((1 : S3) ∈ T12 ∧ ∀ a ∈ T12, ∀ b ∈ T12, a * b ∈ T12 ∧ a⁻¹ ∈ T12) ∧
      ((1 : S3) ∈ T13 ∧ ∀ a ∈ T13, ∀ b ∈ T13, a * b ∈ T13 ∧ a⁻¹ ∈ T13)) ∧
    ((fixedCosets T12 1).card = 3 ∧
      (∀ h ∈ A₃, h ≠ 1 → (fixedCosets T12 h).card = 0) ∧
      (dcosets A₃ T12).card = 1) ∧
    ((fixedCosets T13 1).card = 3 ∧
      (∀ h ∈ T12, h ≠ 1 → (fixedCosets T13 h).card = 1) ∧
      (dcosets T12 T13).card = 2) ∧
    ((fixedCosets A₃ 1).card = 2 ∧
      (∀ h ∈ A₃, h ≠ 1 → (fixedCosets A₃ h).card = 2) ∧
      (dcosets A₃ A₃).card = 2) ∧
    ((∑ h ∈ A₃, (fixedCosets T12 h).card = A₃.card * (dcosets A₃ T12).card) ∧
      (∑ h ∈ T12, (fixedCosets T13 h).card = T12.card * (dcosets T12 T13).card) ∧
      (∑ h ∈ A₃, (fixedCosets A₃ h).card = A₃.card * (dcosets A₃ A₃).card)) ∧
    (((∀ g : S3, g⁻¹ * Equiv.swap 0 1 * g = Equiv.swap 0 2 ↔
        (g = Equiv.swap 1 2 ∨ g = finRotate 3)) ∧
      ({Equiv.swap 1 2, finRotate 3} : Finset S3) = coset T13 (Equiv.swap 1 2)) ∧
    ((dcosets T12 T13).image Finset.card = {4, 2} ∧ (dcoset T12 T13 1).card = 4) ∧
    (dcosets A₃ A₃ = {A₃, Finset.univ \ A₃})) :=
  ⟨the_sets_are_the_named_subgroups, row1, row2, row3, averages, explanation_facts⟩

end Arche.Developments.BurnsideCountingOrbits.Check08
