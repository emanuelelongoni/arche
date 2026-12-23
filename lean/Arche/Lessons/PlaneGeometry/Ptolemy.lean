import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Ptolemy

open Complex
open scoped ComplexConjugate

def pos (z : ℂ) := ∃ r : ℝ, 0 < r ∧ z = r
def lhs (a b c d : ℂ) := ‖a-c‖*‖b-d‖
def rhs (a b c d : ℂ) := ‖a-b‖*‖c-d‖+‖b-c‖*‖a-d‖
def Q (a b c d : ℂ) := (a-b)*(c-d)/((b-c)*(a-d))
def claim (a b c d : ℂ) := lhs a b c d ≤ rhs a b c d ∧
  (lhs a b c d = rhs a b c d ↔ pos (Q a b c d))

lemma equality {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x+y‖ = ‖x‖+‖y‖ ↔ pos (x/y) := by
  rw [Complex.norm_add_eq_iff,or_iff_right hx,or_iff_right hy]
  constructor
  · intro h
    refine ⟨‖x‖/‖y‖,by positivity,?_⟩
    rw [ofReal_div,div_eq_iff hy]
    nth_rw 2 [(arg_eq_arg_iff hx hy).mp h |>.symm]
    have nx := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have ny := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    field_simp
  · rintro ⟨r,hr,h⟩
    rw [(div_eq_iff hy).mp h,mul_comm,arg_mul_ofReal _ hr]

def unit (x : ℝ) := exp (x*I)
def ordered (a b c d : ℂ) :=
  ∃ (m u : ℂ) (α β γ δ : ℝ), u ≠ 0 ∧ α < β ∧ β < γ ∧ γ < δ ∧
    δ < α+2*Real.pi ∧ a = m+u*unit α ∧ b = m+u*unit β ∧
    c = m+u*unit γ ∧ d = m+u*unit δ

lemma chord (x y : ℝ) :
    unit x-unit y = -2*I*unit ((x+y)/2)*↑(Real.sin ((y-x)/2)) := by
  rw [ofReal_sin,Complex.sin]
  unfold unit
  let A := (↑((x+y)/2 : ℝ) : ℂ)*I
  let B := (↑((y-x)/2 : ℝ) : ℂ)
  have ex : exp A*exp (-B*I) = exp (x*I) := by
    rw [← exp_add]; congr 1; unfold A B; push_cast; ring
  have ey : exp A*exp (B*I) = exp (y*I) := by
    rw [← exp_add]; congr 1; unfold A B; push_cast; ring
  rw [← ex,← ey]
  change _ = -2*I*exp A*((exp (-B*I)-exp (B*I))*I/2)
  linear_combination (exp A*(exp (-B*I)-exp (B*I)))*I_sq

lemma sineRatio {a b c d} (o : ordered a b c d) : pos (Q a b c d) := by
  obtain ⟨m,u,A,B,C,D,hu,h₁,h₂,h₃,h₄,rfl,rfl,rfl,rfl⟩ := o
  have s (x y : ℝ) (p : x < y) (q : y < x+2*Real.pi) :
      0 < Real.sin ((y-x)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ab := s A B h₁ (by linarith)
  have cd := s C D h₃ (by linarith)
  have bc := s B C h₂ (by linarith)
  have ad := s A D (by linarith) h₄
  have common : unit ((A+B)/2)*unit ((C+D)/2) =
      unit ((B+C)/2)*unit ((A+D)/2) := by
    unfold unit
    rw [← exp_add,← exp_add]; congr 1; push_cast; ring
  have diff (x y) : m+u*unit x-(m+u*unit y) =
      u*(-2*I*unit ((x+y)/2)*↑(Real.sin ((y-x)/2))) := by
    rw [← chord]; ring
  refine ⟨Real.sin ((B-A)/2)*Real.sin ((D-C)/2) /
    (Real.sin ((C-B)/2)*Real.sin ((D-A)/2)),by positivity,?_⟩
  have un (x) : unit x ≠ 0 := exp_ne_zero _
  unfold Q
  rw [diff,diff,diff,diff,ofReal_div,ofReal_mul,ofReal_mul]
  have i := I_ne_zero
  have v := un ((B+C)/2)
  have w := un ((A+D)/2)
  have t := ofReal_ne_zero.mpr bc.ne'
  have l := ofReal_ne_zero.mpr ad.ne'
  field_simp
  linear_combination ↑(Real.sin ((B-A)/2))*↑(Real.sin ((D-C)/2))*common

/-- geo.plane.ptolemy.proof-by-an-identity -/
theorem identity (a b c d : ℂ) (ab : a ≠ b) (_ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (_bd : b ≠ d) (cd : c ≠ d) :
    claim a b c d ∧ ((ordered a b c d ∨ ordered (conj a) (conj b) (conj c) (conj d)) →
      lhs a b c d = rhs a b c d) := by
  let x := (a-b)*(c-d)
  let y := (b-c)*(a-d)
  have rel : (a-c)*(b-d) = x+y := by unfold x y; ring
  have L : lhs a b c d = ‖x+y‖ := by rw [← rel,norm_mul]; rfl
  have R : rhs a b c d = ‖x‖+‖y‖ := by unfold rhs x y; rw [norm_mul,norm_mul]
  have bound : lhs a b c d ≤ rhs a b c d := by rw [L,R]; exact norm_add_le _ _
  have iffQ : lhs a b c d = rhs a b c d ↔ pos (Q a b c d) := by
    rw [L,R]
    exact equality (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd))
      (mul_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr ad))
  refine ⟨⟨bound,iffQ⟩,fun h => iffQ.mpr ?_⟩
  rcases h with o|o
  · exact sineRatio o
  · obtain ⟨r,hr,e⟩ := sineRatio o
    exact ⟨r,hr,by simpa [Q] using congrArg (starRingEnd ℂ) e⟩

def invPt (z : ℂ) := conj (z⁻¹)

lemma invDist {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖invPt z-invPt w‖ = ‖z-w‖/(‖z‖*‖w‖) := by
  unfold invPt
  rw [← map_sub,norm_conj,show z⁻¹-w⁻¹ = (w-z)/(z*w) by field_simp,
    norm_div,norm_mul,norm_sub_rev]

lemma posFlip (z : ℂ) : pos (conj z⁻¹) ↔ pos z := by
  have f (w : ℂ) : pos w → pos (conj w⁻¹) := by
    rintro ⟨r,h,rfl⟩
    exact ⟨r⁻¹,by positivity,by simp⟩
  exact ⟨fun h => by simpa using f _ h,f z⟩

-- The parameter interval lies on the circle punctured at the translated origin.
def arc (b c d : ℂ) :=
  ∃ (m : ℂ) (z : ℝ → ℂ) (i j k : ℝ), m ≠ 0 ∧
    ContinuousOn z (Set.Ioo 0 1) ∧ Set.InjOn z (Set.Ioo 0 1) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, z t ≠ 0 ∧ ‖z t-m‖ = ‖m‖) ∧
    0 < i ∧ i < j ∧ j < k ∧ k < 1 ∧ z i = b ∧ z j = c ∧ z k = d

lemma line {z m : ℂ} (nz : z ≠ 0) (e : ‖z-m‖ = ‖m‖) :
    (invPt z * conj m).re = 1/2 := by
  have h : normSq (z-m) = normSq m := by rw [normSq_eq_norm_sq,e,normSq_eq_norm_sq]
  have dot : normSq z = 2*(z.re*m.re+z.im*m.im) := by
    simp only [normSq_apply,sub_re,sub_im] at h ⊢
    linarith
  have ne : normSq z ≠ 0 := by rw [normSq_eq_norm_sq]; positivity
  rw [invPt,← map_mul,← div_eq_inv_mul,conj_re,div_re]
  field_simp
  linarith

lemma between {b c d} (o : arc b c d) :
    pos ((invPt b-invPt c)/(invPt c-invPt d)) := by
  obtain ⟨m,z,i,j,k,hm,hz,inj,onC,hi,hij,hjk,hk,rfl,rfl,rfl⟩ := o
  let S := Set.Ioo (0:ℝ) 1
  let F := fun t => invPt (z t)*conj m
  let y := fun t => (F t).im
  have re (t) (ht : t ∈ S) : (F t).re = 1/2 := line (onC t ht).1 (onC t ht).2
  have cont : ContinuousOn y S := by
    have iz := hz.inv₀ (fun t ht => (onC t ht).1)
    exact Complex.continuous_im.comp_continuousOn
      ((continuous_star.comp_continuousOn iz).mul continuousOn_const)
  have one : Set.InjOn y S := by
    intro t ht u hu e
    have E : F t = F u := Complex.ext ((re t ht).trans (re u hu).symm) e
    have em : conj m ≠ 0 := by simpa
    exact inj ht hu (inv_injective ((starRingEnd ℂ).injective (mul_right_cancel₀ em E)))
  have a : i ∈ S := ⟨hi,by linarith⟩
  have b' : j ∈ S := ⟨by linarith,by linarith⟩
  have c' : k ∈ S := ⟨by linarith,hk⟩
  have sign : 0 < (y i-y j)/(y j-y k) := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by norm_num : (0:ℝ)<1) cont one with l|l
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (l a b' hij)) (sub_neg.mpr (l b' c' hjk))
    · exact div_pos (sub_pos.mpr (l a b' hij)) (sub_pos.mpr (l b' c' hjk))
  have delta (x t) (hx : x ∈ S) (ht : t ∈ S) :
      (invPt (z x)-invPt (z t))*conj m = ↑(y x-y t)*I := by
    rw [sub_mul]
    change F x-F t = _
    apply Complex.ext <;> simp [re x hx,re t ht,y]
  have em : conj m ≠ 0 := by simpa
  refine ⟨_,sign,?_⟩
  rw [← mul_div_mul_right _ _ em,delta i j a b',delta j k b' c',
    mul_div_mul_right _ _ I_ne_zero,ofReal_div]

/-- geo.plane.ptolemy.proof-by-inversion -/
theorem inversion (a b c d : ℂ) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (_bd : b ≠ d) (cd : c ≠ d) :
    claim a b c d ∧ (arc (b-a) (c-a) (d-a) → lhs a b c d = rhs a b c d) := by
  let B := b-a
  let C := c-a
  let D := d-a
  have hb : B ≠ 0 := sub_ne_zero.mpr ab.symm
  have hc : C ≠ 0 := sub_ne_zero.mpr ac.symm
  have hd : D ≠ 0 := sub_ne_zero.mpr ad.symm
  let x := invPt B-invPt C
  let y := invPt C-invPt D
  let p := ‖B‖*‖C‖*‖D‖
  have hp : 0 < p := by unfold p; positivity
  have L : lhs a b c d = ‖x+y‖*p := by
    unfold x y p lhs
    rw [sub_add_sub_cancel,invDist hb hd,show B-D = b-d by unfold B D; abel,
      norm_sub_rev a c]
    change ‖C‖*‖b-d‖ = _
    field_simp
  have R : rhs a b c d = (‖x‖+‖y‖)*p := by
    unfold x y p rhs
    rw [invDist hb hc,invDist hc hd,show B-C = b-c by unfold B C; abel,
      show C-D = c-d by unfold C D; abel,norm_sub_rev a b,norm_sub_rev a d]
    change ‖B‖*‖c-d‖+‖b-c‖*‖D‖ = _
    field_simp
    ring
  have bound : lhs a b c d ≤ rhs a b c d := by
    rw [L,R]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hp.le
  have hx : x ≠ 0 := sub_ne_zero.mpr fun h =>
    bc (sub_left_inj.mp (inv_injective ((starRingEnd ℂ).injective h)))
  have hy : y ≠ 0 := sub_ne_zero.mpr fun h =>
    cd (sub_left_inj.mp (inv_injective ((starRingEnd ℂ).injective h)))
  have eq : lhs a b c d = rhs a b c d ↔ pos (x/y) := by
    rw [L,R,mul_left_inj' hp.ne',equality hx hy]
  have ratio : x/y = conj (Q a b c d)⁻¹ := by
    unfold x y invPt
    rw [← map_sub,← map_sub,← map_div₀]
    apply congrArg (starRingEnd ℂ)
    have q : Q a b c d = B*(C-D)/((B-C)*D) := by
      unfold Q B C D
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,← neg_sub b a,← neg_sub d a]
      rw [neg_mul,mul_neg,neg_div_neg_eq]
    rw [q,show B⁻¹-C⁻¹ = (C-B)/(B*C) by field_simp,
      show C⁻¹-D⁻¹ = (D-C)/(C*D) by field_simp]
    have hcd : C-D ≠ 0 := by unfold C D; rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr cd
    rw [← neg_sub C D,← neg_sub B C]
    field_simp
  refine ⟨⟨bound,eq.trans ?_⟩,fun o => eq.mpr (between o)⟩
  rw [ratio,posFlip]

end Arche.Lessons.PlaneGeometry.Ptolemy
