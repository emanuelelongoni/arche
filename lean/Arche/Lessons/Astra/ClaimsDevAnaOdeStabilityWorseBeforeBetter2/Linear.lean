import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Linear
noncomputable section
open Set Filter Topology Matrix
abbrev V := ℝ × ℝ

def swing (c : ℝ) (v : V) : V := (v.2, -Real.sin v.1 - c*v.2)
def coupled (v : V) : V := (-v.1 + v.2^2, -2*v.2 + v.1^2)
def cubic (x : ℝ) := -(x^3)

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def jac (f : V → V) : M :=
  let A := fderiv ℝ f 0
  !![(A (1,0)).1, (A (0,1)).1; (A (1,0)).2, (A (0,1)).2]

/-- Complex eigenvalue test by the determinant of zI − A. -/
def root (A : M) (z : ℂ) := (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map Complex.ofReal).det = 0
def applies (f : V → V) := ContDiff ℝ 1 f ∧ f 0 = 0 ∧ ∀ z, root (jac f) z → z.re < 0
def appliesLine (f : ℝ → ℝ) := ContDiff ℝ 1 f ∧ f 0 = 0 ∧ deriv f 0 < 0

lemma pend (c : ℝ) : jac (swing c) = !![0,1;-1,-c] := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := (0:V))
  have k := hasFDerivAt_snd (𝕜 := ℝ) (p := (0:V))
  unfold jac swing
  erw [(k.prodMk (h.sin.neg.sub (k.const_mul c))).fderiv]
  simp

lemma pair : jac coupled = !![-1,0;0,-2] := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := (0:V))
  have k := hasFDerivAt_snd (𝕜 := ℝ) (p := (0:V))
  unfold jac coupled
  erw [((h.neg.add (k.pow 2)).prodMk ((k.const_mul (-2)).add (h.pow 2))).fderiv]
  simp

lemma swingRoots (c : ℝ) (z : ℂ) :
    root (jac (swing c)) z ↔ z*z+c*z+1 = 0 := by
  rw [pend]
  simp [root,det_fin_two]
  ring_nf

lemma realparts (z : ℂ) (h : root (jac (swing (1/2))) z) : z.re = -1/4 := by
  rw [swingRoots] at h
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  norm_num [Complex.mul_re,Complex.mul_im] at r i
  have ne : z.im ≠ 0 := by
    intro e
    rw [e] at r
    nlinarith [sq_nonneg (z.re + 1/4)]
  have h0 : (z.re + 1/4)*z.im = 0 := by linarith
  linarith [(mul_eq_zero.mp h0).resolve_right ne]

lemma frictionless (z : ℂ) : root (jac (swing 0)) z ↔ z = Complex.I ∨ z = -Complex.I := by
  rw [swingRoots]
  have h : (z-Complex.I)*(z+Complex.I) = z*z+(↑(0:ℝ):ℂ)*z+1 := by
    rw [mul_comm, ← sq_sub_sq,Complex.I_sq]; simp [pow_two]
  rw [← h,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

lemma coupledRoots (z : ℂ) : root (jac coupled) z ↔ z = -1 ∨ z = -2 := by
  rw [pair]
  simp [root,det_fin_two,add_eq_zero_iff_eq_neg]

lemma cubicLimit (x : ℝ → ℝ) (h : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (cubic (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 0) := by
  let F := fun t => t * x t ^ 4 + x t ^ 2
  have d (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt F (-(x t ^ 4 + 4*t*x t ^ 6)) (Ici 0) t := by
    have k := h t ht
    convert (((hasDerivWithinAt_id t (Ici (0:ℝ))).mul (k.pow 4)).add (k.pow 2)) using 1
    all_goals first | rfl | (simp [cubic];ring)
  have anti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -(x t ^ 4 + 4*t*x t ^ 6))
      (convex_Ici _) (fun t ht => (d t ht).continuousWithinAt)
    · exact fun t ht => (d t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      exact neg_nonpos.mpr (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε he
  refine ⟨(x 0)^2 / ε^4 + 1, fun t ht => ?_⟩
  have pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have gt := (div_lt_iff₀ (by positivity : 0 < ε^4)).mp
    (show (x 0)^2/ε^4 < t by linarith)
  rw [Real.dist_eq,sub_zero]
  by_contra! bad
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le bad 4) pos.le
  rw [Even.pow_abs (by decide : Even 4)] at z
  have le := anti (mem_Ici.mpr (le_refl (0:ℝ))) pos.le pos.le
  unfold F at le
  nlinarith [sq_nonneg (x t)]


lemma cubicDerivative : deriv cubic 0 = 0 := by
  unfold cubic
  simp

lemma traceDet : (jac (swing (1/2))).trace = -1/2 ∧ (jac (swing (1/2))).det = 1 := by
  rw [pend]
  norm_num [trace,Fin.sum_univ_two,det_fin_two]

theorem where_it_applies :
    applies (swing (1/2)) ∧ ¬applies (swing 0) ∧ ¬appliesLine cubic ∧ applies coupled := by
  refine ⟨⟨by unfold swing; fun_prop, by simp [swing], ?_⟩, ?_, ?_,
    ⟨by unfold coupled; fun_prop, by simp [coupled], ?_⟩⟩
  · intro z h
    rw [realparts z h]
    norm_num
  · intro h
    simpa using h.2.2 Complex.I ((frictionless _).mpr (.inl rfl))
  · intro h
    simpa [cubicDerivative] using h.2.2
  · intro z h
    rcases (coupledRoots z).mp h with rfl | rfl <;> norm_num

lemma otherEquilibria : ContDiff ℝ 1 (swing 0) ∧ swing 0 0 = 0 ∧
    ContDiff ℝ 1 cubic ∧ cubic 0 = 0 := by
  exact ⟨by unfold swing; fun_prop, by simp [swing],
    by unfold cubic; fun_prop, by simp [cubic]⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Linear
