import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Arche.Lessons.Astra.GeoRipplesQFlatRing1.Lengths

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def lattice (z : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => (z i : ℝ)

def RingMap (F : Plane → Space) : Prop :=
  ContDiff ℝ 1 F ∧ ∀ x z, F (x + lattice z) = F x

noncomputable def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

noncomputable def gram (F : Plane → Space) (x : Plane) : Mat :=
  fun i j => ⟪fderiv ℝ F x (axis i), fderiv ℝ F x (axis j)⟫

def quad (A : Mat) (v : Plane) : ℝ :=
  A 0 0 * (v 0)^2 + (A 0 1 + A 1 0) * v 0 * v 1 + A 1 1 * (v 1)^2

/-- A curve on a closed interval with its continuous within-interval derivative. -/
def Arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (c v : ℝ → E) : Prop :=
  ContinuousOn v (Icc a b) ∧ ∀ t ∈ Icc a b, HasDerivWithinAt c (v t) (Icc a b) t

noncomputable def length {E : Type*} [NormedAddCommGroup E]
    (a b : ℝ) (v : ℝ → E) : ℝ := ∫ t in a..b, ‖v t‖

def CurveLaw (F : Plane → Space) (h : Plane → Mat) : Prop :=
  ∀ (a b : ℝ), a ≤ b → ∀ (c v : ℝ → Plane), Arc a b c v →
    length a b (fun t => fderiv ℝ F (c t) (v t)) =
      ∫ t in a..b, Real.sqrt (quad (h (c t)) (v t))

lemma gram_symm (F : Plane → Space) (x : Plane) : (gram F x)ᵀ = gram F x := by
  ext i j
  exact real_inner_comm (fderiv ℝ F x (axis i)) (fderiv ℝ F x (axis j))

lemma coords (v : Plane) : v 0 • axis 0 + v 1 • axis 1 = v := by
  ext i
  fin_cases i <;> simp [axis]

lemma quad_gram (F : Plane → Space) (x v : Plane) :
    quad (gram F x) v = ‖fderiv ℝ F x v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs =>
    rw [← coords v, map_add, map_smul, map_smul]
  simp only [quad, gram, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma quad_one (v : Plane) : quad 1 v = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [quad, Fin.sum_univ_two]

lemma symmetric_of_quad {A B : Mat} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : ∀ v, quad A v = quad B v) : A = B := by
  have a01 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
  have b01 : B 1 0 = B 0 1 := congrFun (congrFun hB 0) 1
  have e0 : A 0 0 = B 0 0 := by simpa [quad, axis] using h (axis 0)
  have e1 : A 1 1 = B 1 1 := by simpa [quad, axis] using h (axis 1)
  have cross := h (axis 0 + axis 1)
  simp [quad, axis] at cross
  have e01 : A 0 1 = B 0 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact e0
  · exact e01
  · exact a01.trans (e01.trans b01.symm)
  · exact e1

lemma chain {F : Plane → Space} (hF : RingMap F) {a b : ℝ} {c v : ℝ → Plane}
    (hc : Arc a b c v) :
    Arc a b (F ∘ c) (fun t => fderiv ℝ F (c t) (v t)) := by
  have hd (t : ℝ) := ((hF.1.differentiable one_ne_zero) (c t)).hasFDerivAt
  have hcont : ContinuousOn c (Icc a b) := fun t ht => (hc.2 t ht).continuousWithinAt
  refine ⟨?_, fun t ht => (hd t).comp_hasDerivWithinAt t (hc.2 t ht)⟩
  exact ((hF.1.continuous_fderiv one_ne_zero).comp_continuousOn hcont).clm_apply hc.1

lemma line_arc (x w : Plane) (a b : ℝ) : Arc a b (fun t : ℝ => x + t • w) (fun _ => w) := by
  refine ⟨continuousOn_const, fun t _ => ?_⟩
  simpa using (((hasDerivAt_id t).smul_const w).const_add x).hasDerivWithinAt (s := Icc a b)

lemma integral_test {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ s ≥ 0, (∫ t in 0..s, u t) = ∫ t in 0..s, v t) : u 0 = v 0 := by
  have du := intervalIntegral.integral_hasDerivAt_right
    (hu.intervalIntegrable 0 0) hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have dv := intervalIntegral.integral_hasDerivAt_right
    (hv.intervalIntegrable 0 0) hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have eq : Set.EqOn (fun s => ∫ t in 0..s, u t) (fun s => ∫ t in 0..s, v t) (Ici 0) :=
    fun s hs => he s hs
  have du' := du.hasDerivWithinAt (s := Ici 0)
  have hd := uniqueDiffWithinAt_Ici (0 : ℝ)
  rw [← du'.derivWithin hd, derivWithin_congr eq (eq (self_mem_Ici : (0 : ℝ) ∈ Ici 0)), dv.hasDerivWithinAt.derivWithin hd]

lemma length_iff (F : Plane → Space) (hF : RingMap F) (h : Plane → Mat)
    (hcont : Continuous h) (hs : ∀ x, (h x)ᵀ = h x)
    (hpos : ∀ x w, w ≠ 0 → 0 < quad (h x) w) :
    (∀ x, gram F x = h x) ↔ CurveLaw F h := by
  constructor
  · intro hm a b _ c v _
    unfold length
    apply intervalIntegral.integral_congr
    intro t _
    change ‖fderiv ℝ F (c t) (v t)‖ = Real.sqrt (quad (h (c t)) (v t))
    rw [← hm, quad_gram, Real.sqrt_sq (norm_nonneg _)]
  · intro hl x
    apply symmetric_of_quad (gram_symm F x) (hs x)
    intro w
    let c (t : ℝ) := x + t • w
    have hc : Continuous c := by unfold c; fun_prop
    have hu : Continuous (fun t => ‖fderiv ℝ F (c t) w‖) :=
      (((hF.1.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const).norm
    have hv : Continuous (fun t => Real.sqrt (quad (h (c t)) w)) := by
      unfold quad
      fun_prop
    have eq := integral_test hu hv (fun s hs => hl 0 s hs c (fun _ => w) (line_arc x w 0 s))
    rw [quad_gram]
    have hn : 0 ≤ quad (h x) w := by
      by_cases hw : w = 0
      · simp [hw, quad]
      · exact (hpos x w hw).le
    have at_zero : ‖fderiv ℝ F x w‖ = Real.sqrt (quad (h x) w) := by simpa [c] using eq
    rw [at_zero, Real.sq_sqrt hn]

/-- geo.ripples.lengths.proof. The chain rule and the recovery of the symmetric matrix. -/
theorem certificate (F : Plane → Space) (hF : RingMap F) (h : Plane → Mat)
    (hcont : Continuous h) (hs : ∀ x, (h x)ᵀ = h x)
    (hpos : ∀ x w, w ≠ 0 → 0 < quad (h x) w)
    (_hperiod : ∀ x z, h (x + lattice z) = h x) :
    ((∀ x, gram F x = h x) ↔ CurveLaw F h) ∧
    ((∀ x, gram F x = 1) ↔
      ∀ a b : ℝ, a ≤ b → ∀ (c v : ℝ → Plane), Arc a b c v →
        length a b (fun t => fderiv ℝ F (c t) (v t)) = length a b v) := by
  refine ⟨length_iff F hF h hcont hs hpos, ?_⟩
  have one := length_iff F hF (fun _ => 1) continuous_const (fun _ => transpose_one)
    (fun _ w hw => by rw [quad_one]; exact sq_pos_of_pos (norm_pos_iff.mpr hw))
  rw [one]
  simp [CurveLaw, length, quad_one, Real.sqrt_sq (norm_nonneg _)]

end Arche.Lessons.Astra.GeoRipplesQFlatRing1.Lengths
