import Arche.Lessons.Linear.SolidModels

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Octahedron
open Arche.Lessons.Linear.RotationGroupsOfSolids Matrix
noncomputable section
local notation "V" => Fin 3 → ℝ
local notation "G" => ↥(Rot oct)
local notation "X" => e 0
local notation "Y" => e 1
local notation "Z" => e 2

abbrev Arrangement := Set (Fin 3 → ℝ) × Set (Set (Fin 3 → ℝ))

def place (a b p q r s : V) : Arrangement :=
  ( {a,b}, {{p,q},{r,s}} )

-- Each unordered pair in the second set is a clamp. The six entries
-- cover the six vertices, hence there can be no repeated entries.
def Valid (opposite : Bool) (A : Arrangement) : Prop :=
  ∃ a b p q r s : V, A = place a b p q r s ∧
    oct = {a,b,p,q,r,s} ∧ p ⬝ᵥ q = 0 ∧ r ⬝ᵥ s = 0 ∧
    (if opposite then b = -a else a ⬝ᵥ b = 0)

def turnBy (g : G) (A : Arrangement) : Arrangement :=
  (g.val.val.mulVec '' A.1, Set.image g.val.val.mulVec '' A.2)

def orbitOf (A : Arrangement) := Set.range (fun g : G => turnBy g A)
def forms (opposite : Bool) := orbitOf '' {A | Valid opposite A}

lemma turnPlace (g : G) (a b p q r s : V) :
    turnBy g (place a b p q r s) =
    place (g.val.val *ᵥ a) (g.val.val *ᵥ b) (g.val.val *ᵥ p) (g.val.val *ᵥ q)
      (g.val.val *ᵥ r) (g.val.val *ᵥ s) := by simp [turnBy, place]

lemma turnEq (g : G) (A : Arrangement) : orbitOf A = orbitOf (turnBy g A) := by
  have h (k : G) : turnBy k (turnBy g A) = turnBy (k*g) A := by
    have e1 : k.val.val.mulVec ∘ g.val.val.mulVec = (k*g).val.val.mulVec :=
      funext fun v => mulVec_mulVec v _ _
    have e2 : Set.image k.val.val.mulVec ∘ Set.image g.val.val.mulVec =
        Set.image (k*g).val.val.mulVec := by
      funext t
      simp only [Function.comp_apply, Set.image_image]
      exact congrArg (fun f => f '' t) e1
    simp only [turnBy, ← Set.image_comp, e1, e2]
  exact Set.ext fun B => ⟨fun ⟨k,hk⟩ => ⟨k*g⁻¹, by simp [h,hk]⟩,
    fun ⟨k,hk⟩ => ⟨k*g, (h k).symm.trans hk⟩⟩

lemma turnCover (g : G) {a b p q r s : V} (h : oct = {a,b,p,q,r,s}) :
    oct = {g.val.val *ᵥ a, g.val.val *ᵥ b, g.val.val *ᵥ p, g.val.val *ᵥ q,
      g.val.val *ᵥ r, g.val.val *ᵥ s} := by
  have k := ((memRot _ _).mp g.property).symm
  rwa [h, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, ← h] at k

lemma corners : oct = {X,-X,Y,-Y,Z,-Z} := by
  ext v
  simp only [oct, Set.mem_setOf_eq, Fin.exists_fin_succ, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  simp [or_assoc]

lemma distinct : X ≠ -X ∧ X ≠ Y ∧ X ≠ -Y ∧ X ≠ Z ∧ X ≠ -Z ∧
    -X ≠ Y ∧ -X ≠ -Y ∧ -X ≠ Z ∧ -X ≠ -Z ∧ Y ≠ -Y ∧ Y ≠ Z ∧ Y ≠ -Z ∧
    -Y ≠ Z ∧ -Y ≠ -Z ∧ Z ≠ -Z := by
  norm_num [funext_iff, Fin.forall_fin_succ, e, Pi.single_apply]

def transForm := place Z (-Z) X Y (-X) (-Y)
def leftForm := place X Y (-X) Z (-Y) (-Z)
def rightForm := place X Y (-X) (-Z) (-Y) Z

lemma validForms : Valid true transForm ∧ Valid false leftForm ∧ Valid false rightForm := by
  refine ⟨⟨Z,-Z,X,Y,-X,-Y,rfl,?_,?_,?_,rfl⟩,⟨X,Y,-X,Z,-Y,-Z,rfl,?_,?_,?_,?_⟩,
    ⟨X,Y,-X,-Z,-Y,Z,rfl,?_,?_,?_,?_⟩⟩
  all_goals first | (rw [corners]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
                  | norm_num [e, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
