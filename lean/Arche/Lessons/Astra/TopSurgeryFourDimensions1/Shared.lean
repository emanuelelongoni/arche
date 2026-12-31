import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
noncomputable section

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Param (V : Type*) := V × V × V

/-- Smooth collar and the time window for the perturbations. -/
def clock (t : ℝ) := Real.smoothTransition (3*t-1)
def gate (t : ℝ) := Real.smoothTransition (t-1/4) * Real.smoothTransition (3/4-t)

lemma clock_smooth : ContDiff ℝ ∞ clock :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
lemma clock_zero {t : ℝ} (h : t ≤ 1/3) : clock t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma clock_one {t : ℝ} (h : 2/3 ≤ t) : clock t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma gate_smooth : ContDiff ℝ ∞ gate :=
  (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t-1/4))).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 3/4-t)))

lemma gate_pos {t : ℝ} (h : t ∈ Ioo (1/4:ℝ) (3/4)) : 0 < gate t :=
  mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr h.1))
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr h.2))
lemma gate_left {t : ℝ} (h : t ≤ 1/4) : gate t = 0 := by
  rw [gate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_mul]
lemma gate_right {t : ℝ} (h : 3/4 ≤ t) : gate t = 0 := by
  rw [gate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]
lemma gate_le (t : ℝ) : ‖gate t‖ ≤ 1 := by
  have n : 0 ≤ gate t := mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)
  rw [Real.norm_of_nonneg n]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def eval (p : Param V) (z : Circle) : V :=
  p.1 + (z:ℂ).re • p.2.1 + (z:ℂ).im • p.2.2
def atAngle (p : Param V) (a : ℝ) : V :=
  p.1 + Real.cos a • p.2.1 + Real.sin a • p.2.2
def speed (p : Param V) (a : ℝ) : V :=
  (-Real.sin a) • p.2.1 + Real.cos a • p.2.2

lemma real_part (a : ℝ) : (Circle.exp a : ℂ).re = Real.cos a := by
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
lemma imag_part (a : ℝ) : (Circle.exp a : ℂ).im = Real.sin a := by
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
lemma eval_angle (p : Param V) (a : ℝ) : eval p (Circle.exp a) = atAngle p a := by
  rw [eval,real_part,imag_part]; rfl

lemma trig_small {p : Param V} {ρ : ℝ} (h : ‖p‖ < ρ/3) (a t : ℝ) :
    ‖gate t • atAngle p a‖ < ρ := by
  have b : ‖Real.cos a • p.2.1‖ ≤ ‖p‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      ((norm_fst_le p.2).trans (norm_snd_le p))
  have c : ‖Real.sin a • p.2.2‖ ≤ ‖p‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
      ((norm_snd_le p.2).trans (norm_snd_le p))
  rw [norm_smul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (gate_le t))
  unfold atAngle
  apply lt_of_le_of_lt (norm_add_le _ _)
  linarith [norm_add_le p.1 (Real.cos a • p.2.1),norm_fst_le p]

lemma at_line (p b : Param V) (t a : ℝ) :
    atAngle (p+t • b) a = atAngle p a + t • atAngle b a := by
  simp only [atAngle,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_add]
  module

lemma speed_line (p b : Param V) (t a : ℝ) :
    speed (p+t • b) a = speed p a + t • speed b a := by
  simp only [speed,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_add]
  module

lemma angle_deriv (p : Param V) (a : ℝ) : HasDerivAt (atAngle p) (speed p a) a :=
  (((Real.hasDerivAt_cos a).smul_const p.2.1).const_add _).add
    ((Real.hasDerivAt_sin a).smul_const _)

/-- Independent displacements of two distinct points. -/
lemma two_points {a b : ℝ} (h : Circle.exp a ≠ Circle.exp b) (x y : V) :
    ∃ p : Param V, atAngle p a = x ∧ atAngle p b = y := by
  have solve (u v : ℝ) (e : u ≠ v) : ∃ t w : V, t + u • w = x ∧ t + v • w = y := by
    let w := (v-u)⁻¹ • (y-x)
    have z : (v-u) • w = y-x := smul_inv_smul₀ (sub_ne_zero.mpr e.symm) _
    refine ⟨x-u • w,w,by abel,?_⟩
    rw [sub_smul] at z
    calc
      _ = x + (v • w - u • w) := by abel
      _ = y := by rw [z]; abel
  by_cases e : Real.cos a = Real.cos b
  · have ne : Real.sin a ≠ Real.sin b := fun bad =>
      h (Subtype.ext (Complex.ext (by rw [real_part,real_part,e]) (by rw [imag_part,imag_part,bad])))
    obtain ⟨t,w,i,j⟩ := solve _ _ ne
    exact ⟨(t,0,w),by simpa [atAngle] using i,by simpa [atAngle] using j⟩
  obtain ⟨t,w,i,j⟩ := solve _ _ e
  exact ⟨(t,w,0),by simpa [atAngle] using i,by simpa [atAngle] using j⟩

/-- A variation that keeps the value fixed and changes its velocity at will. -/
lemma fix_value (a : ℝ) (v : V) : ∃ b : Param V, atAngle b a = 0 ∧ speed b a = v := by
  refine ⟨(0,(-Real.sin a) • v,Real.cos a • v),?_,?_⟩
  · simp only [atAngle]; module
  · simp only [speed,smul_smul,← add_smul,← sq,neg_sq,Real.sin_sq_add_cos_sq,one_smul]

/-! The spun plane. Product norms are maximum norms. The two
Euclidean lengths used below are written out in coordinates. Hole j
in Fin n has number j+1 in the text, and none is the outside rim. -/
abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ
abbrev Five := Plane × Space
abbrev Rim (n : ℕ) := Option (Fin n)

variable {n : ℕ}

def center : Rim n → Plane
  | none => ((n:ℝ)/2,1/2)
  | some j => ((j.val:ℝ)+1/2,1/2)
def axes : Rim n → Plane
  | none => ((n:ℝ)/2+1,3/2)
  | some _ => (1,1)
def rimRad : Rim n → ℝ
  | none => 2
  | some _ => 1/8
def coreRad : Rim n → ℝ
  | none => 1
  | some _ => 1/6
def sign : Rim n → ℝ
  | none => -1
  | some _ => 1
def coords (i : Rim n) (q : Plane) : Plane :=
  ((q.1-(center i).1)/(axes i).1,(q.2-(center i).2)/(axes i).2)
def point (i : Rim n) (z : Plane) : Plane :=
  ((center i).1+(axes i).1*z.1,(center i).2+(axes i).2*z.2)
def rho (i : Rim n) (q : Plane) := ‖coords i q‖

/-- Nonnegative means on the permitted side. -/
def gap (i : Rim n) (r s : ℝ) := sign i * (r-s)
def flat (i : Rim n) (q : Plane) := gap i (rho i q) (rimRad i)
def coreGap (i : Rim n) (q : Plane) := gap i (rho i q) (coreRad i)
def fourth (z : Plane) := z.1^4 + z.2^4
def quartic (i : Rim n) (q : Plane) :=
  gap i (fourth (coords i q)) (rimRad i ^ 4)
def P (n : ℕ) : Set Plane := {q | ∀ i : Rim n, 0 ≤ flat i q}
def core (n : ℕ) : Set Plane := {q | ∀ i : Rim n, 0 ≤ coreGap i q}
def Q (n : ℕ) : Set Plane := {q | ∀ i : Rim n, 0 ≤ quartic i q}
def gamma : ℝ := (1/6:ℝ)^4 - (1/8:ℝ)^4
def clip (t : ℝ) := t + Real.smoothTransition (2*t/gamma-1) * (1-t)
def height (n : ℕ) (q : Plane) := ∏ i : Rim n, clip (quartic i q)
def sq (w : Space) := w.1^2+w.2.1^2+w.2.2^2
def length (w : Space) := Real.sqrt (sq w)
def equation (n : ℕ) (z : Five) := sq z.2 - height n z.1
def level (n : ℕ) : Set Five := {z | equation n z = 0}

def cube : Set Space := Metric.closedBall 0 1
def body (n : ℕ) : Set Five :=
  (P n ×ˢ frontier cube) ∪ (frontier (P n) ×ˢ cube)
def base : Plane := (0,-1/2)
def pole : Space := (0,0,1)
def top (u : Plane) : Space := (u.1,u.2,1)
def faceDomain (n : ℕ) : Set (Plane × Plane) :=
  interior (core n) ×ˢ Metric.ball 0 1
def face (z : Plane × Plane) := (z.1,top z.2)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
