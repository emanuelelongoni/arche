import Arche.Lessons.Astra.LevelsAboveTreatises.LinearRods

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearKept

open Matrix LinearRods Filter Topology
noncomputable section

def u : Vec := ![1,1,1]
def v : Vec := ![1,1,-3]
def w : Vec := ![2,-3,2]
def axes : Table := !![1,1,2; 1,1,-3; 1,-3,2]

theorem kept : M *ᵥ u = (6:ℝ) • u ∧ M *ᵥ v = (2:ℝ) • v ∧ M *ᵥ w = w := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> norm_num [M,u,v,w]

theorem independent : LinearIndependent ℝ ![u,v,w] := by
  have eq : axes.col = ![u,v,w] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← eq]
  exact linearIndependent_cols_of_det_ne_zero (by norm_num [axes,det_fin_three])

theorem span (p : Vec) : ∃ a b c : ℝ, p = a • u + b • v + c • w := by
  refine ⟨(7*p 0+8*p 1+5*p 2)/20,(p 0-p 2)/4,(p 0-p 1)/5,?_⟩
  ext i
  fin_cases i <;> simp [u,v,w] <;> ring

theorem volume (t : ℝ) : (M - t • (1:Table)).det = -(t^3-9*t^2+20*t-12) := by
  simp [M,det_fin_three]
  ring

theorem eigenvalues (t : ℝ) :
    (∃ p : Vec, p ≠ 0 ∧ M *ᵥ p = t • p) ↔ t = 1 ∨ t = 2 ∨ t = 6 := by
  have edge : (∃ p : Vec, p ≠ 0 ∧ M *ᵥ p = t • p) ↔ (M - t • (1:Table)).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  rw [edge, volume, show -(t^3-9*t^2+20*t-12) = -((t-1)*(t-2)*(t-6)) by ring]
  simp [mul_eq_zero,sub_eq_zero,or_assoc]

theorem powers (a b c : ℝ) (n : ℕ) :
    M^n *ᵥ (a • u + b • v + c • w) = (6^n*a) • u + (2^n*b) • v + c • w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    simp only [mulVec_add, mulVec_smul, kept.1, kept.2.1, kept.2.2, smul_smul, pow_succ]
    module

def direction (p : Vec) : Vec := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3))‖⁻¹ • p

lemma scale (s : ℝ) (hs : 0 < s) (p : Vec) : direction (s • p) = direction p := by
  unfold direction
  rw [show (WithLp.toLp 2 (s • p) : EuclideanSpace ℝ (Fin 3)) = s • WithLp.toLp 2 p by rfl,
    norm_smul, Real.norm_eq_abs, abs_of_pos hs, _root_.mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hs.ne', mul_one]

lemma dir_cont {p : Vec} (hp : p ≠ 0) : ContinuousAt direction p := by
  have cn : Continuous (fun q : Vec => ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 3))‖) :=
    (PiLp.continuous_toLp 2 _).norm
  exact (cn.continuousAt.inv₀ (norm_ne_zero_iff.mpr (fun h => hp (congrArg WithLp.ofLp h)))).smul
    continuousAt_id

/-- Divide through by 6^n before normalizing on the Euclidean sphere. -/
theorem limit (a b c : ℝ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => direction (M^n *ᵥ (a • u + b • v + c • w))) atTop
      (𝓝 (if 0 < a then direction u else direction (-u))) := by
  have two := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/6) (by norm_num)
  have one := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)
  have lim : Tendsto (fun n : ℕ => a • u + ((2/6:ℝ)^n*b) • v + ((1/6:ℝ)^n*c) • w)
      atTop (𝓝 (a • u)) := by
    simpa using ((tendsto_const_nhds (x := a • u)).add
      ((two.mul_const b).smul (tendsto_const_nhds (x := v)))).add
      ((one.mul_const c).smul (tendsto_const_nhds (x := w)))
  have hu : u ≠ 0 := by intro h; simpa [u] using congrFun h 0
  have he : (if 0 < a then direction u else direction (-u)) = direction (a • u) := by
    split
    · exact (scale a (by assumption) u).symm
    · simpa using (scale (-a) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) ha)) (-u)).symm
  rw [he]
  refine ((dir_cont (smul_ne_zero ha hu)).tendsto.comp lim).congr' (Eventually.of_forall ?_)
  intro n
  simp only [Function.comp_apply, powers]
  rw [← scale ((6:ℝ)^n) (by positivity) (a • u + _ + _)]
  simp only [smul_add, smul_smul, div_pow, one_pow]
  congr 3 <;> field_simp

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearKept
