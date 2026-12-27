import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet1.Orbits
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := Fin 6
noncomputable section

def points (r s t : ℝ) : I → E := ![
  !₂[r,0,t], !₂[r/2,s,-t], !₂[-r/2,s,t],
  !₂[-r,0,-t], !₂[-r/2,-s,t], !₂[r/2,-s,-t]]
def P (r t : ℝ) := points r (Real.sqrt 3 * r / 2) t

def kind (regular : Bool) (i j : I) : I :=
  if i = j then 0 else if i+3 = j then 3 else
  if regular ∨ j = i+1 ∨ j = i-1 then 1 else 2

def sq (r t : ℝ) (k : I) :=
  if k = 0 then 0 else if k = 1 then r^2 + 4*t^2 else
  if k = 2 then 3*r^2 else 4*(r^2 + t^2)

set_option maxHeartbeats 1500000 in
lemma table (r t : ℝ) (i j : I) :
    dist (P r t i) (P r t j) ^ 2 = sq r t (kind false i j) := by
  unfold P
  generalize hs : Real.sqrt 3 * r / 2 = s
  have e : 4*s^2 = 3*r^2 := by rw [← hs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
  rw [dist_eq_norm_sub,EuclideanSpace.norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [points,Fin.sum_univ_succ,sq,kind] <;> linarith

lemma norm (r t : ℝ) (i : I) : ‖P r t i‖^2 = r^2+t^2 := by
  unfold P
  generalize hs : Real.sqrt 3 * r / 2 = s
  have e : 4*s^2 = 3*r^2 := by rw [← hs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [points,Fin.sum_univ_succ] <;> linarith

lemma table' (r t : ℝ) {reg : Bool} (h : reg = true ↔ 2*t^2 = r^2) (i j : I) :
    dist (P r t i) (P r t j) ^ 2 = sq r t (kind reg i j) := by
  rw [table]
  cases reg
  · rfl
  have eq := h.mp rfl
  simp only [kind,Bool.false_eq_true,false_or,true_or,ite_true]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  norm_num [sq]
  linarith

lemma lift_perm {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {reg : Bool} (h : reg = true ↔ 2*t^2 = r^2) (σ : Equiv.Perm I)
    (pres : ∀ i j, kind reg (σ i) (σ j) = kind reg i j) :
    ∃ F : E ≃ᵢ E, ∀ i, F (P r t i) = P r t (σ i) := by
  have gram (i j) : ⟪P r t (σ i),P r t (σ j)⟫ = ⟪P r t i,P r t j⟫ := by
    have z := table' r t h (σ i) (σ j)
    rw [pres,← table' r t h i j,dist_eq_norm_sub,dist_eq_norm_sub,norm_sub_sq_real,norm_sub_sq_real,
      norm,norm,norm,norm] at z
    linarith
  let a : Fin 3 → I := ![0,1,2]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => P r t (a i) j
  have hd : M.det ≠ 0 := by
    have d : M.det = 3*r*(Real.sqrt 3 * r / 2)*t := by
      simp [M,a,P,points,Matrix.det_fin_three]
      ring
    rw [d]; positivity
  have li : LinearIndependent ℝ (fun i => P r t (a i)) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero hd
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [E])
  have hb (i) : b i = P r t (a i) := by
    rw [show ⇑b = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
  let L := b.constr ℝ (fun i => P r t (σ (a i)))
  have hl (i) : L (b i) = P r t (σ (a i)) := b.constr_basis _ _ i
  have ge (i j) : ⟪L (b i), L (b j)⟫ = ⟪b i, b j⟫ := by rw [hl,hl,hb,hb,gram]
  have isom (x y : E) : ⟪L x,L y⟫ = ⟪x,y⟫ := by
    rw [← b.sum_repr x,← b.sum_repr y]
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,ge]
  let T := L.isometryOfInner isom
  refine ⟨(LinearIsometryEquiv.ofSurjective T
    (LinearMap.surjective_of_injective T.injective)).toIsometryEquiv,fun i => ?_⟩
  change L (P r t i) = P r t (σ i)
  have e (x : E) : ⟪L x,P r t (σ i)⟫ = ⟪x,P r t i⟫ := by
    rw [← b.sum_repr x]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hl,gram,hb]
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,inner_sub_right,inner_sub_right,
    isom,e,real_inner_comm (P r t (σ i)),e,gram]
  ring
