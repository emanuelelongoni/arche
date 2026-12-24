import Mathlib
noncomputable section
namespace Arche.Lessons.Reflections.Crystal
open Real
abbrev Basis := Module.Basis (Fin 2) ℝ ℂ
abbrev L (b : Basis) := Submodule.span ℤ (Set.range b)
def allowed (m : ℕ) := m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6
variable (b : Basis) (z : ℂ)
lemma basis_mem (i) : b i ∈ L b := Submodule.subset_span (Set.mem_range_self i)

lemma integral (h : Set.MapsTo (z * ·) (L b) (L b)) : ∃ t : ℤ, (t : ℝ) = 2*z.re := by
  have entry (i j : Fin 2) : ∃ t : ℤ, (t : ℝ) = Algebra.leftMulMatrix b z i j := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    simpa using (b.mem_span_iff_repr_mem ℤ _).mp (h (basis_mem b j)) i
  obtain ⟨a,ha⟩ := entry 0 0
  obtain ⟨c,hc⟩ := entry 1 1
  exact ⟨a+c,by rw [← Algebra.trace_complex_apply,Algebra.trace_eq_matrix_trace b,
    Matrix.trace_fin_two,Int.cast_add,ha,hc]⟩

/-- grp.reflections.crystal.proof-by-the-trace. The angle is represented by its
unit complex number. The five cosine values give power equations. -/
theorem byTrace (hz : ‖z‖ = 1) (h : Set.MapsTo (z * ·) (L b) (L b)) :
    allowed (orderOf z) := by
  obtain ⟨t,ht⟩ := integral b z h
  have r := Complex.abs_re_le_norm z
  rw [hz,abs_le] at r
  have lo : -2 ≤ t := by exact_mod_cast (show (-2 : ℝ) ≤ t by linarith)
  have hi : t ≤ 2 := by exact_mod_cast (show (t : ℝ) ≤ 2 by linarith)
  have unit := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at unit
  have quad : z^2+1 = (t : ℂ)*z := by
    apply Complex.ext <;> simp [pow_two,ht] <;> nlinarith
  have powers : z^6 = 1 ∨ z^4 = 1 := by
    interval_cases t <;> norm_num at quad
    · have e : z+1 = 0 := sq_eq_zero_iff.mp (by linear_combination quad)
      left; rw [eq_neg_of_add_eq_zero_left e]; norm_num
    · left
      have e : z^3 = 1 := by linear_combination (z-1)*quad
      rw [show 6 = 3*2 by decide,pow_mul,e,one_pow]
    · right; linear_combination (z^2-1)*quad
    · left; linear_combination (z^3-1)*(z+1)*quad
    · have e : z-1 = 0 := sq_eq_zero_iff.mp (by linear_combination quad)
      left; rw [sub_eq_zero.mp e,one_pow]
  unfold allowed
  rcases powers with e|e
  · have d := orderOf_dvd_of_pow_eq_one e
    have le := Nat.le_of_dvd (by decide : 0 < 6) d
    generalize orderOf z = m at *
    interval_cases m <;> norm_num at *
  · have d := orderOf_dvd_of_pow_eq_one e
    have le := Nat.le_of_dvd (by decide : 0 < 4) d
    generalize orderOf z = m at *
    interval_cases m <;> norm_num at *

lemma shortest : ∃ v ∈ L b, v ≠ 0 ∧ ∀ w ∈ L b, w ≠ 0 → ‖v‖ ≤ ‖w‖ := by
  classical
  let S := (Metric.closedBall 0 ‖b 0‖ ∩ (L b : Set ℂ)) \ {0}
  have fin : S.Finite := (ZSpan.setFinite_inter b Metric.isBounded_closedBall).sdiff
  have mem : b 0 ∈ S := ⟨⟨by simp,basis_mem b 0⟩,b.ne_zero 0⟩
  obtain ⟨v,hv,minimal⟩ := fin.toFinset.exists_min_image norm ⟨b 0,fin.mem_toFinset.mpr mem⟩
  simp only [Set.Finite.mem_toFinset] at hv minimal
  refine ⟨v,hv.1.2,hv.2,?_⟩
  intro w hw ne
  by_cases small : ‖w‖ ≤ ‖b 0‖
  · exact minimal w ⟨⟨by simpa using small,hw⟩,ne⟩
  exact (minimal _ mem).trans (le_of_not_ge small)

lemma finiteOrder (hz : ‖z‖ = 1) (v : ℂ) (ne : v ≠ 0) (orbit : ∀ k : ℕ, z^k*v ∈ L b) :
    0 < orderOf z := by
  have fin := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ‖v‖))
  let f : ℕ → ↥(Metric.closedBall 0 ‖v‖ ∩ (L b : Set ℂ)) :=
    fun k => ⟨z^k*v,by simp [hz,orbit]⟩
  let := fin.fintype
  obtain ⟨i,j,neij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have same : z^i = z^j := mul_right_cancel₀ ne (congrArg Subtype.val e)
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  apply orderOf_pos_iff.mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  wlog lt : i < j generalizing i j
  · exact this j i neij.symm e.symm same.symm (by omega)
  refine ⟨j-i,by omega,mul_right_cancel₀ (pow_ne_zero i nz) ?_⟩
  rw [← pow_add,Nat.sub_add_cancel lt.le,one_mul,same]

def rot (x : ℝ) := Complex.exp (x * Complex.I)
lemma chord (x : ℝ) :
    ‖rot (2*x)-1‖^2 = (2*sin x)^2 ∧ ‖1+rot (2*x)‖^2 = (2*cos x)^2 := by
  have h : ‖rot (2*x)‖ = 1 := by rw [rot,Complex.norm_exp_ofReal_mul_I]
  have r : (rot (2*x)).re = 2*cos x^2-1 := by
    rw [rot,Complex.exp_ofReal_mul_I_re,cos_two_mul]
  have u := Complex.sq_norm (rot (2*x))
  rw [h,Complex.normSq_apply] at u
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  constructor <;> nlinarith [sin_sq_add_cos_sq x]

/-- grp.reflections.crystal.proof-by-a-shortest-vector -/
theorem byShortest (hz : ‖z‖ = 1) (h : Set.MapsTo (z * ·) (L b) (L b)) :
    allowed (orderOf z) := by
  obtain ⟨v,hv,ne,minimal⟩ := shortest b
  have orbit (k : ℕ) : z^k*v ∈ L b := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ',mul_assoc]; exact h ih
  let m := orderOf z
  have hm : 0 < m := finiteOrder b z hz v ne orbit
  let : NeZero m := ⟨hm.ne'⟩
  let σ := rot (2*(π/m))
  have root : σ^m = 1 := by
    convert (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one using 2
    unfold σ rot
    push_cast
    ring
  obtain ⟨k,_,ek⟩ := (IsPrimitiveRoot.orderOf z).eq_pow_of_pow_eq_one root
  have exclude (c : ℂ) (hc : c*v ∈ L b) (pos : 0 < ‖c‖^2) (lt : ‖c‖^2 < 1) : False := by
    have nz : c ≠ 0 := by intro e; simp [e] at pos
    have le := minimal _ hc (mul_ne_zero nz ne)
    rw [norm_mul] at le
    exact (not_lt.mpr le) (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) (by nlinarith))
  have bound : m ≤ 6 := by
    by_contra! big
    have small : π/m < π/6 := div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast big)
    have pos : 0 < π/m := by positivity
    have a := sin_pos_of_pos_of_lt_pi pos (by linarith [pi_pos])
    have d := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) small
    rw [sin_pi_div_six] at d
    refine exclude (σ-1) ?_ ?_ ?_
    · rw [sub_mul,one_mul,← ek]; exact (L b).sub_mem (orbit k) hv
    · unfold σ; rw [(chord _).1]; positivity
    · unfold σ; rw [(chord _).1]; nlinarith
  have five : m ≠ 5 := by
    intro eq
    have e : σ^2 = rot (2*(2*π/5)) := by
      unfold σ rot
      rw [eq,← Complex.exp_natCast_mul]
      push_cast
      congr 1
      ring
    have a := cos_pos_of_mem_Ioo (show 2*π/5 ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
    have d := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/3 by positivity)
      (show 2*π/5 ≤ π by linarith [pi_pos]) (by linarith [pi_pos])
    rw [cos_pi_div_three] at d
    refine exclude (1+σ^2) ?_ ?_ ?_
    · rw [add_mul,one_mul,← ek,← pow_mul]; exact (L b).add_mem hv (orbit _)
    · rw [e,(chord _).2]; positivity
    · rw [e,(chord _).2]; nlinarith
  change allowed m
  unfold allowed
  omega
end Arche.Lessons.Reflections.Crystal
