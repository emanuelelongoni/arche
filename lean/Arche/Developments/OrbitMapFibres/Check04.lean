import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check04

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-04`.

S3 acts on itself by conjugation; the point is a = (1 2) = `swap 0 1` and the orbit map is
ω g = g a g⁻¹. Claimed: (a) ω is not a homomorphism; (b) its image is the three
transpositions; (c) C = {e, (1 2)} is the stabiliser of a; (d) every fibre is the left coset
g C, the fibres over the values (1 3) and (2 3) are as listed, and there are three left cosets of C;
(e) every fibre has two elements; (f) A3 is the alternating group, ω is not constant on A3,
and no fibre of ω equals A3.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The point a = (1 2). -/
def a : S3 := Equiv.swap 0 1

/-- The orbit map ω g = g a g⁻¹. -/
def ω (g : S3) : S3 := g * a * g⁻¹

/-- The fibre of ω through g. -/
def fibre (g : S3) : Finset S3 := Finset.univ.filter (fun g' => ω g' = ω g)

/-- The stabiliser C = {e, (1 2)}. -/
def C : Finset S3 := {1, Equiv.swap 0 1}

/-- The subgroup A3 = {e, (1 2 3), (1 3 2)}. -/
def A₃ : Finset S3 := {1, finRotate 3, (finRotate 3)⁻¹}

/-- (a) ω is not a homomorphism: ω e ≠ e, so no homomorphism agrees with ω. -/
theorem not_hom : ω 1 ≠ 1 ∧ ¬ ∃ f : S3 →* S3, ∀ g, f g = ω g := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : ω 1 = 1 := by rw [← hf 1, map_one]
  exact absurd h1 (by decide)

/-- (b) The image of ω is the three transpositions. -/
theorem image_eq :
    Finset.univ.image ω = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  decide

/-- (c) C is the stabiliser of a. -/
theorem stabiliser : ∀ g : S3, g ∈ C ↔ ω g = a := by
  decide

/-- (d) The fibres are the left cosets of C. -/
theorem fibres_are_cosets : ∀ g : S3, fibre g = C.image (fun k => g * k) := by
  decide

theorem fibres_listed :
    Finset.univ.filter (fun g' : S3 => ω g' = Equiv.swap 0 2) =
        {Equiv.swap 1 2, (finRotate 3)⁻¹} ∧
    Finset.univ.filter (fun g' : S3 => ω g' = Equiv.swap 1 2) =
        {Equiv.swap 0 2, finRotate 3} := by
  refine ⟨?_, ?_⟩ <;> decide

theorem three_cosets :
    (Finset.univ.image (fun g : S3 => C.image (fun k => g * k))).card = 3 := by
  decide

/-- (e) Every fibre has two elements. -/
theorem fibre_card : ∀ g : S3, (fibre g).card = 2 := by
  decide

/-- (f) A3 is the alternating group, ω is not constant on A3, and no fibre is A3. -/
theorem A3_facts :
    (∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
    (ω 1 = Equiv.swap 0 1 ∧ ω (finRotate 3) = Equiv.swap 1 2) ∧
    (∀ g : S3, fibre g ≠ A₃) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    simp only [Equiv.Perm.mem_alternatingGroup]
    revert σ
    decide
  · decide
  · decide

/-- The whole check. -/
theorem certificate :
    (ω 1 ≠ 1 ∧ ¬ ∃ f : S3 →* S3, ∀ g, f g = ω g) ∧
    Finset.univ.image ω = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} ∧
    (∀ g : S3, g ∈ C ↔ ω g = a) ∧
    (∀ g : S3, fibre g = C.image (fun k => g * k)) ∧
    (Finset.univ.filter (fun g' : S3 => ω g' = Equiv.swap 0 2) =
        {Equiv.swap 1 2, (finRotate 3)⁻¹} ∧
      Finset.univ.filter (fun g' : S3 => ω g' = Equiv.swap 1 2) =
        {Equiv.swap 0 2, finRotate 3}) ∧
    (Finset.univ.image (fun g : S3 => C.image (fun k => g * k))).card = 3 ∧
    (∀ g : S3, (fibre g).card = 2) ∧
    ((∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
      (ω 1 = Equiv.swap 0 1 ∧ ω (finRotate 3) = Equiv.swap 1 2) ∧
      (∀ g : S3, fibre g ≠ A₃)) :=
  ⟨not_hom, image_eq, stabiliser, fibres_are_cosets, fibres_listed, three_cosets,
    fibre_card, A3_facts⟩

end Arche.Developments.OrbitMapFibres.Check04
