import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Fixed

open Matrix
open scoped ComplexOrder

abbrev V := Fin 2 → ℂ
abbrev SU := specialUnitaryGroup (Fin 2) ℂ
abbrev Line := {L : Submodule ℂ V // Module.finrank ℂ L = 1}

/-- Nonidentity rotations are represented by matrices other than the two lifts of identity. -/
def nontrivial (g : SU) : Prop := g.val ≠ 1 ∧ g.val ≠ -1

/-- In dimension two the adjugate is linear. For a special unitary matrix
it agrees with the adjoint, and it still does so after subtracting either sign
of the identity. Thus a singular difference must be zero. -/
private theorem rigid (g : SU) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A = 1 ∨ A = -1) (v : V) (hv : v ≠ 0)
    (fix : g.val *ᵥ v = A *ᵥ v) : g.val = A := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp g.property
  have adj : star g.val = g.val.adjugate := by
    calc
      _ = star g.val * (g.val * g.val.adjugate) := by
        rw [mul_adjugate, hd, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, mem_unitaryGroup_iff'.mp hu, one_mul]
  have equal : (g.val - A)ᴴ = (g.val - A).adjugate := by
    rw [conjTranspose_sub, ← star_eq_conjTranspose, adj, adjugate_fin_two, adjugate_fin_two]
    rcases hA with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have singular : (g.val - A).det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨v, hv, by rw [sub_mulVec, fix, sub_self]⟩
  apply sub_eq_zero.mp
  apply conjTranspose_mul_self_eq_zero.mp
  rw [equal, adjugate_mul, singular, zero_smul]

def poles (G : Subgroup SU) : Set Line :=
  {L | ∃ g ∈ G, nontrivial g ∧ g.val.mulVec '' (L.val : Set V) = (L.val : Set V)}

/-- Represent ±v by the set {v,−v}, so opposite choices give the same point.
The matrix acts by direct image on both the set of vectors and the line. -/
def fixedPairs (G : Subgroup SU) : Set (Set V × Line) :=
  {p | (∃ v ∈ p.2.val, p.1 = {v, -v}) ∧
    ∃ g ∈ G, nontrivial g ∧ g.val.mulVec '' p.1 = p.1 ∧
      g.val.mulVec '' (p.2.val : Set V) = (p.2.val : Set V)}

def zeroPair (L : Line) : Set V × Line := ({0}, L)

theorem left_alone (G : Subgroup SU) (count : (poles G).ncard = 26) :
    fixedPairs G = zeroPair '' poles G ∧ (fixedPairs G).ncard = 26 := by
  have eq : fixedPairs G = zeroPair '' poles G := by
    ext ⟨S, L⟩
    constructor
    · rintro ⟨⟨v, _, rfl⟩, g, hg, h, hS, hL⟩
      have hv : v = 0 := by
        by_contra hv
        have hin : g.val *ᵥ v ∈ ({v, -v} : Set V) := by
          change g.val.mulVec '' ({v, -v} : Set V) = {v, -v} at hS
          rw [← hS]
          exact Set.mem_image_of_mem g.val.mulVec
            (show v ∈ ({v, -v} : Set V) by simp)
        rcases Set.mem_insert_iff.mp hin with e | e
        · exact h.1 (rigid g 1 (.inl rfl) v hv (by rw [one_mulVec]; exact e))
        · exact h.2 (rigid g (-1) (.inr rfl) v hv (by rw [neg_mulVec, one_mulVec]; exact e))
      exact ⟨L, ⟨g, hg, h, hL⟩, by simp [zeroPair, hv]⟩
    · rintro ⟨K, ⟨g, hg, h, hK⟩, e⟩
      rw [← e]
      exact ⟨⟨0, K.val.zero_mem, by simp [zeroPair]⟩, g, hg, h, by simp [zeroPair], hK⟩
  have inj : Function.Injective zeroPair := fun _ _ h => congrArg Prod.snd h
  exact ⟨eq, by rw [eq, Set.ncard_image_of_injective _ inj, count]⟩

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Fixed
