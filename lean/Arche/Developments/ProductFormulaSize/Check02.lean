import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaSize.Check02

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-02`.

For four pairs of subgroups, the number of elements of H ∩ K and of HK:
* S3, H = {e, (1 2)}, K = {e, (2 3)}: 1 and 4.
* S3, H = {e, (1 2 3), (1 3 2)} (the alternating group), K = {e, (1 2)}: 1 and 6,
  and HK is all of S3.
* D4, H = {e, s}, K = {e, r², s, s r²}: 2 and 4, and HK = K.
* D4, H = {e, r², s, s r²}, K = {e, r, r², r³}: 2 and 8, and HK is all of D4.
All six sets are closed under multiplication and inverses, and the three-element set
of row 2 is exactly `alternatingGroup (Fin 3)`.
-/

abbrev S3 := Equiv.Perm (Fin 3)
abbrev D4 := DihedralGroup 4

def products {G : Type} [Group G] [DecidableEq G] (S T : Finset G) : Finset G :=
  (S ×ˢ T).image (fun p => p.1 * p.2)

/-- Row 1: {e, (1 2)}. -/
def H₁ : Finset S3 := {1, Equiv.swap 0 1}
/-- Row 1: {e, (2 3)}. -/
def K₁ : Finset S3 := {1, Equiv.swap 1 2}
/-- Row 2: A3. -/
def A₃ : Finset S3 := {1, finRotate 3, (finRotate 3)⁻¹}
/-- Row 2: {e, (1 2)}. -/
def K₂ : Finset S3 := {1, Equiv.swap 0 1}
/-- Row 3: {e, s}. -/
def H₃ : Finset D4 := {1, DihedralGroup.sr 0}
/-- Row 3 and 4: {e, r², s, s r²}. -/
def V : Finset D4 :=
  {1, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}
/-- Row 4: {e, r, r², r³}. -/
def C₄ : Finset D4 :=
  {1, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3}

theorem closed_S3 :
    (∀ a ∈ H₁, ∀ b ∈ H₁, a * b ∈ H₁ ∧ a⁻¹ ∈ H₁) ∧
    (∀ a ∈ K₁, ∀ b ∈ K₁, a * b ∈ K₁ ∧ a⁻¹ ∈ K₁) ∧
    (∀ a ∈ A₃, ∀ b ∈ A₃, a * b ∈ A₃ ∧ a⁻¹ ∈ A₃) ∧
    (∀ a ∈ K₂, ∀ b ∈ K₂, a * b ∈ K₂ ∧ a⁻¹ ∈ K₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem closed_D4 :
    (∀ a ∈ H₃, ∀ b ∈ H₃, a * b ∈ H₃ ∧ a⁻¹ ∈ H₃) ∧
    (∀ a ∈ V, ∀ b ∈ V, a * b ∈ V ∧ a⁻¹ ∈ V) ∧
    (∀ a ∈ C₄, ∀ b ∈ C₄, a * b ∈ C₄ ∧ a⁻¹ ∈ C₄) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem A3_is_alternating : ∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3) := by
  intro σ
  simp only [Equiv.Perm.mem_alternatingGroup]
  revert σ
  decide

theorem row1 : (H₁ ∩ K₁).card = 1 ∧ (products H₁ K₁).card = 4 := by decide
theorem row2 : (A₃ ∩ K₂).card = 1 ∧ (products A₃ K₂).card = 6 ∧
    products A₃ K₂ = Finset.univ := by decide
theorem row3 : (H₃ ∩ V).card = 2 ∧ (products H₃ V).card = 4 ∧ products H₃ V = V := by
  decide
theorem row4 : (V ∩ C₄).card = 2 ∧ (products V C₄).card = 8 ∧
    products V C₄ = Finset.univ := by decide

theorem certificate :
    (((∀ a ∈ H₁, ∀ b ∈ H₁, a * b ∈ H₁ ∧ a⁻¹ ∈ H₁) ∧
      (∀ a ∈ K₁, ∀ b ∈ K₁, a * b ∈ K₁ ∧ a⁻¹ ∈ K₁) ∧
      (∀ a ∈ A₃, ∀ b ∈ A₃, a * b ∈ A₃ ∧ a⁻¹ ∈ A₃) ∧
      (∀ a ∈ K₂, ∀ b ∈ K₂, a * b ∈ K₂ ∧ a⁻¹ ∈ K₂)) ∧
     ((∀ a ∈ H₃, ∀ b ∈ H₃, a * b ∈ H₃ ∧ a⁻¹ ∈ H₃) ∧
      (∀ a ∈ V, ∀ b ∈ V, a * b ∈ V ∧ a⁻¹ ∈ V) ∧
      (∀ a ∈ C₄, ∀ b ∈ C₄, a * b ∈ C₄ ∧ a⁻¹ ∈ C₄)) ∧
     (∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3))) ∧
    ((H₁ ∩ K₁).card = 1 ∧ (products H₁ K₁).card = 4) ∧
    ((A₃ ∩ K₂).card = 1 ∧ (products A₃ K₂).card = 6) ∧
    ((H₃ ∩ V).card = 2 ∧ (products H₃ V).card = 4) ∧
    ((V ∩ C₄).card = 2 ∧ (products V C₄).card = 8) ∧
    (products H₃ V = V) ∧
    (products A₃ K₂ = Finset.univ) ∧ (products V C₄ = Finset.univ) :=
  ⟨⟨closed_S3, closed_D4, A3_is_alternating⟩, ⟨row1.1, row1.2⟩, ⟨row2.1, row2.2.1⟩,
    ⟨row3.1, row3.2.1⟩, ⟨row4.1, row4.2.1⟩, row3.2.2, row2.2.2, row4.2.2⟩

end Arche.Developments.ProductFormulaSize.Check02
