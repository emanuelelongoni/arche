import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripFields

/-! Orientation of a strip from an ambient normal. The determinant is computed on the chart vectors at each point, without a smoothness assumption on the normal. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Orientation

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds Shared ChartMetric MatchEdges MatchEdges.Sheet StripFields
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open Complex (basisOneI)
open scoped Matrix

abbrev R3 := EuclideanSpace ℝ (Fin 3)
def rows (L : ℂ →L[ℝ] R3) (v : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![(L (basisOneI 0)).ofLp,(L (basisOneI 1)).ofLp,v.ofLp]

lemma nz {L : ℂ →L[ℝ] R3} (inj : Injective L) {v : R3} (unit : ‖v‖ = 1)
    (perp : ∀ z, ⟪v,L z⟫ = 0) : (rows L v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  apply Fintype.linearIndependent_iff.mpr
  intro w h
  rw [Fin.sum_univ_three] at h
  have e : w 0 • L (basisOneI 0) + w 1 • L (basisOneI 1) + w 2 • v = 0 := by
    exact WithLp.ofLp_injective 2 h
  have z := congrArg (fun x => ⟪v,x⟫) e
  simp only [inner_add_right,real_inner_smul_right,perp,mul_zero,real_inner_self_eq_norm_sq,
    unit,one_pow,mul_one,zero_add,inner_zero_right] at z
  rw [z,zero_smul,add_zero,← map_smul L,← map_smul L,← map_add L] at e
  have eq := Fintype.linearIndependent_iff.mp basisOneI.linearIndependent (fun i => w i.castSucc)
    (by rw [Fin.sum_univ_two]; exact inj (e.trans (map_zero L).symm))
  intro i
  fin_cases i
  · exact eq 0
  · exact eq 1
  · exact z

lemma rule {L R : ℂ →L[ℝ] R3} {D : ℂ →L[ℝ] ℂ} (v : R3) (e : ∀ z, L z = R (D z)) :
    (rows L v).det = (mat D).det * (rows R v).det := by
  have expand (i : Fin 2) :
      L (basisOneI i) = ∑ k, mat D k i • R (basisOneI k) := by
    simp only [← map_smul,← map_sum,e]
    congr 1
    simp only [mat,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
    exact (basisOneI.sum_repr (D (basisOneI i))).symm
  simp only [rows,expand,Fin.sum_univ_two]
  simp [Matrix.det_fin_three,Matrix.det_fin_two]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]

structure Normal (H : Immersion S R3) where
  ν : S → R3
  cont : Continuous ν
  unit : ∀ x, ‖ν x‖ = 1
  perp : ∀ x w, ⟪ν x, mfderiv (𝓡 2) 𝓘(ℝ,R3) H.F x w⟫ = 0

namespace Normal
variable {H : Immersion S R3} (N : Normal H) (T U : Sheet S)

def vol (z : ℂ) : ℝ := (rows (derivIn T.c H.F z) (N.ν (T.c.symm z))).det

lemma cont_vol : ContinuousOn (N.vol T) T.s.region := by
  have c := (deriv_cont T.c T.c.open_target Subset.rfl (fun z _ => H.smooth (T.c.symm z))).mono
    T.target
  have v := N.cont.comp_continuousOn (T.c.symm.contMDiffOn.continuousOn.mono T.target)
  refine (continuous_id.matrix_det (n := Fin 3) (R := ℝ)).comp_continuousOn ?_
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ j).comp_continuousOn (c.clm_apply continuousOn_const)
  · exact (PiLp.continuous_apply 2 _ j).comp_continuousOn (c.clm_apply continuousOn_const)
  · exact (PiLp.continuous_apply 2 _ j).comp_continuousOn v

lemma nonzero {z : ℂ} (hz : z ∈ T.s.region) : N.vol T z ≠ 0 :=
  nz (deriv_inj T.c (T.target hz) (H.inj _)) (N.unit _) (fun w => N.perp _ (e T.c z w))

lemma relation {z : ℂ} (hz : z ∈ overlap T.c U.c) :
    N.vol T z = (mat (derivIn T.c U.c z)).det * N.vol U (U.c (T.c.symm z)) := by
  unfold vol
  rw [left_inv U.c hz.2]
  apply rule
  intro v
  change _ = mfderiv (𝓡 2) 𝓘(ℝ,R3) H.F (U.c.symm (U.c (T.c.symm z)))
    (e U.c (U.c (T.c.symm z)) (d U.c (T.c.symm z) (e T.c z v)))
  rw [left_inv U.c hz.2,e_d U.c hz.2]
  rfl

def weight : ℤ := if 0 < N.vol T (T.s.pull 0) then 1 else -1

lemma nonzero_weight : N.weight T ≠ 0 := by unfold weight; split <;> decide

lemma weight_eq {z : ℂ} (hz : z ∈ T.s.region) :
    N.weight T = if 0 < N.vol T z then 1 else -1 := by
  have h : IsPreconnected T.s.region := by
    have e : T.s.region = range T.s.pull := Set.ext fun z =>
      ⟨fun hz => ⟨z,T.s.id_on hz⟩,by rintro ⟨x,rfl⟩; exact T.s.mem x⟩
    rw [e]
    exact isPreconnected_range T.s.cont
  unfold weight
  split_ifs with a b b
  · rfl
  · obtain ⟨x,hx,e⟩ := h.intermediate_value hz (T.s.mem 0) (N.cont_vol T)
      ⟨le_of_not_gt b,a.le⟩
    exact (N.nonzero T hx e).elim
  · obtain ⟨x,hx,e⟩ := h.intermediate_value (T.s.mem 0) hz (N.cont_vol T)
      ⟨le_of_not_gt a,b.le⟩
    exact (N.nonzero T hx e).elim
  · rfl

variable {T U}

theorem opposite {p : T.s.Segment} {q : U.s.Segment} (same : T.edge p = U.edge q)
    (dis : Disjoint T.interior U.interior) :
    (N.weight T = N.weight U ∧ T.trace p p.a = U.trace q q.b ∧ T.trace p p.b = U.trace q q.a) ∨
    (N.weight T = - N.weight U ∧ T.trace p p.a = U.trace q q.a ∧ T.trace p p.b = U.trace q q.b) := by
  let φ := reparam (T := T) (U := U) p q
  let A (t : ℝ) := mat (derivIn T.c U.c (p.line t))
  have cm : MapsTo p.line p.dom (overlap T.c U.c) := fun _ h => common same h
  have ca : ContinuousOn (fun t => (A t).det) p.dom :=
    (continuous_id.matrix_det (n := Fin 2) (R := ℝ)).comp_continuousOn
      (matrix_cont.comp_continuousOn ((transition_cont _ _).comp p.cont cm))
  have unit : ∀ t ∈ p.dom, (A t).det ≠ 0 := by
    intro t ht
    unfold A
    rw [det_eq]
    exact transition_ne _ _ (cm ht)
  have orient := StripDirection.direction p q (f := U.c ∘ T.c.symm) (φ := φ)
    (Sheet.continuous same) (bij same) (fun _ ht => change same ht)
    (fun _ ht => ⟨_,transition _ _ (cm ht),matrix_action _⟩) ca unit
    (fun _ ht => apart same dis ht)
  have l : p.a ∈ p.dom := left_mem_Icc.mpr p.ab.le
  have r : p.b ∈ p.dom := right_mem_Icc.mpr p.ab.le
  have a : T.trace p p.a = U.trace q (φ p.a) := (identify same l).2
  have b : T.trace p p.b = U.trace q (φ p.b) := (identify same r).2
  have e : N.vol T (p.line p.a) = (A p.a).det * N.vol U (q.line (φ p.a)) := by
    rw [N.relation T U (cm l),change same l]
  have h := (q.on_rim (identify same l).1).1
  have nv : N.vol U (q.line (φ p.a)) ≠ 0 := N.nonzero U h
  have eq : N.weight T = if 0 < (A p.a).det * N.vol U (q.line (φ p.a)) then 1 else -1 := by
    rw [N.weight_eq T (p.on_rim l).1,e]
  have eq' : N.weight U = if 0 < N.vol U (q.line (φ p.a)) then 1 else -1 := N.weight_eq U h
  rcases orient with ⟨pos,s,t⟩|⟨neg,s,t⟩
  · rw [s] at a
    rw [t] at b
    exact .inl ⟨by rw [eq,eq']; simp only [mul_pos_iff_of_pos_left (show 0 < (A p.a).det from pos _ l)],a,b⟩
  · rw [s] at a
    rw [t] at b
    refine .inr ⟨?_,a,b⟩
    rw [eq,eq']
    have m : (A p.a).det < 0 := neg _ l
    rcases nv.lt_or_gt with v | v
    · rw [ite_eq_left (mul_pos_of_neg_of_neg m v),ite_eq_right (not_lt.mpr v.le),neg_neg]
    · rw [ite_eq_right (not_lt.mpr (mul_neg_of_neg_of_pos m v).le),ite_eq_left v]
end Normal

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Orientation
