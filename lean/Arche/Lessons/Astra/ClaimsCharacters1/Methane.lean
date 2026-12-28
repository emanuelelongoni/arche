import Arche.Lessons.Induction.Support

noncomputable section
open Representation Module Finset
open Arche.Lessons.Induction.Support
namespace Arche.Lessons.Astra.ClaimsCharacters1.Methane

abbrev G := Equiv.Perm (Fin 4)
def fixed (g : G) := (univ.filter fun i => g i = i).card
def std (g : G) : ℤ := fixed g - (1 : ℤ)
def parity (g : G) : ℤ := Equiv.Perm.sign g
def vib (g : G) : ℤ := (fixed g + (1:ℤ)) * std g - std g - parity g * std g
def two (g : G) : ℤ := vib g - 1 - std g - std g

set_option maxHeartbeats 1000000 in
lemma tally : (∑ g : G, std g * std g⁻¹) = 24 ∧ (∑ g : G, two g * two g⁻¹) = 24 := by
  decide +kernel


/-- Act on a function on the four vertices by permuting coordinates.
The sum-zero part gives ordinary space for the centred tetrahedron. -/
def vertices : Representation ℂ G (Fin 4 → ℂ) where
  toFun g := { toFun := fun x i => x (g⁻¹ i)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by ext; simp

lemma vertices_trace : vertices.character = fun g => (fixed g : ℂ) := by
  funext g
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 4)), Matrix.trace]
  simp [vertices, Pi.single_apply, fixed, Equiv.symm_apply_eq, eq_comm]

def total : (Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' k x := by simp [mul_sum]

def space : Subrepresentation vertices where
  toSubmodule := LinearMap.ker total
  apply_mem_toSubmodule g v hv := by
    change ∑ i, v (g⁻¹ i) = 0
    rw [Equiv.sum_comp]
    exact hv

def center : (Fin 4 → ℂ) →ₗ[ℂ] space.toSubmodule where
  toFun v := ⟨fun i => v i - (∑ j, v j) / 4, by
    change ∑ i, (v i - (∑ j, v j) / 4) = 0
    simp [sum_sub_distrib]; ring⟩
  map_add' x y := by ext; simp [sum_add_distrib]; ring
  map_smul' k x := by ext; simp [← mul_sum]; ring

lemma space_trace : space.toRepresentation.character = fun g => (std g : ℂ) := by
  funext g
  let av : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := (4 : ℂ)⁻¹ • total
  let j : ℂ →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.pi fun _ => LinearMap.id
  let i := space.toSubmodule.subtype
  let r := space.toRepresentation g
  have e : vertices g = (i.comp r).comp center + j.comp av := by
    apply LinearMap.ext; intro v; funext t
    change v (g⁻¹ t) = (v (g⁻¹ t) - (∑ k, v k)/4) + 4⁻¹ * (∑ k, v k)
    ring
  have h : center.comp (i.comp r) = r := by
    ext x t
    change (r x).val t - (∑ k, (r x).val k) / 4 = (r x).val t
    rw [show ∑ k, (r x).val k = 0 from (r x).property]
    ring
  have c : av.comp j = 1 := by
    apply LinearMap.ext; intro x
    change 4⁻¹ * (∑ _ : Fin 4, x) = x
    simp
    ring
  have q := congrFun vertices_trace g
  change LinearMap.trace ℂ _ (vertices g) = _ at q
  rw [e, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' av, h, c, LinearMap.trace_one] at q
  change LinearMap.trace ℂ _ r = _
  simp only [finrank_self, Nat.cast_one] at q
  simp [std, ← q]

