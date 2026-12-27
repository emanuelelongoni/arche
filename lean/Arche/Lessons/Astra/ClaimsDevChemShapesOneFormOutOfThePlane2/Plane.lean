import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Plane
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev L := E ≃ₗᵢ[ℝ] E

-- Index by the five distinct atom labels. A rigid motion is an
-- orthogonal linear map followed by a translation.
def Handed (p : Fin 5 → E) :=
  ¬ ∃ (F : L) (b : E), LinearMap.det F.toLinearMap = -1 ∧ ∀ i, F (p i) + b = p i

def Planar (p : Fin 5 → E) :=
  ∃ (o : E) (U : Submodule ℝ E), Module.finrank ℝ U = 2 ∧ ∀ i, p i - o ∈ U

def pyramid (r h : ℝ) : Fin 5 → E :=
  ![!₂[r,0,0],!₂[0,r,0],!₂[-r,0,0],!₂[0,-r,0],!₂[0,0,h]]

theorem certificate :
    (∀ p, Planar p → ¬ Handed p) ∧
    ∀ r h : ℝ, 0 < r → 0 < h → Function.Injective (pyramid r h) ∧
      dist (pyramid r h 0) (pyramid r h 1) ≠ dist (pyramid r h 0) (pyramid r h 2) ∧
      Handed (pyramid r h) := by
  constructor
  · rintro p ⟨o,U,dim,mem⟩ handed
    apply handed
    refine ⟨U.reflection,o - U.reflection o,?_,?_⟩
    · have e := U.finrank_add_finrank_orthogonal
      have c : Module.finrank ℝ Uᗮ = 1 := by
        rw [dim,show Module.finrank ℝ E = 3 by simp [E]] at e
        omega
      rw [Submodule.det_reflection,c,pow_one]
    intro i
    have eq := Submodule.reflection_mem_subspace_eq_self (mem i)
    rw [map_sub] at eq
    exact (show U.reflection (p i) + (o - U.reflection o) =
      (U.reflection (p i) - U.reflection o) + o by abel).trans (by rw [eq,sub_add_cancel])
  intro r h hr hh
  refine ⟨?_,?_,?_⟩
  · intro i j e
    have x := congrArg (fun z : E => z 0) e
    have y := congrArg (fun z : E => z 1) e
    have z := congrArg (fun z : E => z 2) e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [pyramid] at x y z; exfalso; linarith)
  · intro e
    have a := congrArg (fun x : ℝ => x^2) e
    simp [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,pyramid] at a
    nlinarith [sq_pos_of_pos hr]
  rintro ⟨F,b,sign,fixed⟩
  let p := pyramid r h
  have opposite : p 2 = -p 0 := by ext i; fin_cases i <;> simp [p,pyramid]
  have hb : b = 0 := by
    have a := fixed 0
    have c : F (p 2) + b = p 2 := fixed 2
    rw [opposite,map_neg] at c
    change F (p 0) + b = p 0 at a
    have e : (2:ℝ) • b = 0 := by
      rw [two_smul]
      calc
        _ = (F (p 0) + b) + (-F (p 0) + b) := by abel
        _ = 0 := by rw [a,c,add_neg_cancel]
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  have fp (i) : F (p i) = p i := by simpa [hb,p] using fixed i
  have id : F.toLinearMap = LinearMap.id := by
    ext x : 1
    have e : x = (x 0 / r) • p 0 + (x 1 / r) • p 1 + (x 2 / h) • p 4 := by
      ext i; fin_cases i <;> simp [p,pyramid,hr.ne',hh.ne']
    change F x = x
    rw [e,map_add,map_add,map_smul,map_smul,map_smul,fp,fp,fp]
  rw [id,LinearMap.det_id] at sign
  norm_num at sign
end
end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Plane
