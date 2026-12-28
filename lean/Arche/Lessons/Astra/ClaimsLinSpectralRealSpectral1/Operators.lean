import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.Operators
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma scale (T : Module.End ℝ E) {v : E} {a : ℝ} (h : T v = a • v) (n : ℕ) :
    (T^n) v = a^n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul, pow_succ]

lemma oddPower (T : Module.End ℝ E) (h : T.IsSymmetric)
    {n : ℕ} (hn : Odd n) {a : ℝ} (hp : T^n = a^n • (1 : Module.End ℝ E)) :
    T = a • (1 : Module.End ℝ E) := by
  apply (h.eigenvectorBasis rfl).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis]
  obtain ⟨he,hne⟩ := h.hasEigenvector_eigenvectorBasis rfl i
  have hv := Module.End.mem_eigenspace_iff.mp he
  have hs := scale T hv n
  rw [hp] at hs
  have ha := hn.pow_injective (smul_left_injective ℝ hne hs)
  rw [hv,← ha]
  rfl

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def reflect : Module.End ℝ Plane where
  toFun x := !₂[x 0,-x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a x := by ext i; fin_cases i <;> simp

lemma reflection :
    ∃ R : Module.End ℝ Plane, R.IsSymmetric ∧ R^2 = 1 ∧ R ≠ 1 ∧ R ≠ -1 := by
  refine ⟨reflect,?_,?_,?_,?_⟩
  · intro x y
    simp [reflect,PiLp.inner_apply,Fin.sum_univ_two]
  · ext x i
    fin_cases i <;> simp [pow_two,reflect]
  · intro h
    have e := congrArg (fun T : Module.End ℝ Plane => T !₂[0,1] 1) h
    norm_num [reflect] at e
  · intro h
    have e := congrArg (fun T : Module.End ℝ Plane => T !₂[1,0] 0) h
    norm_num [reflect] at e

theorem equations :
    (∀ T : Module.End ℝ E, T.IsSymmetric →
      (T^5 = 0 → T = 0) ∧ (T^3 = 1 → T = 1) ∧
      (T^2 = T → T = T.range.starProjection.toLinearMap)) ∧
    (∃ R : Module.End ℝ Plane, R.IsSymmetric ∧ R^2 = 1 ∧ R ≠ 1 ∧ R ≠ -1) := by
  refine ⟨fun T h => ⟨?_,?_,?_⟩,reflection⟩
  · intro e
    simpa using oddPower T h (n := 5) (by decide) (a := 0) (by simpa using e)
  · intro e
    simpa using oddPower T h (n := 3) (by decide) (a := 1) (by simpa using e)
  · intro e
    rw [pow_two] at e
    exact (LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
      ((LinearMap.isSymmetricProjection_iff T).mpr ⟨e,h⟩)).choose_spec

theorem highPower (T : Module.End ℝ Plane)
    (h : T !₂[3,4] = !₂[3,4]) (k : T !₂[4,-3] = (1/2 : ℝ) • !₂[4,-3]) :
    (∀ n : ℕ, (T^n) !₂[10,5] = !₂[6,8] + (1/2 : ℝ)^n • !₂[4,-3]) ∧
    Tendsto (fun n : ℕ => (T^n) !₂[10,5]) atTop (𝓝 !₂[6,8]) := by
  have a : (!₂[10,5] : Plane) = (2:ℝ) • !₂[3,4] + !₂[4,-3] := by
    ext i; fin_cases i <;> norm_num
  have b : (2:ℝ) • (!₂[3,4] : Plane) = !₂[6,8] := by
    ext i; fin_cases i <;> norm_num
  have eq (n : ℕ) : (T^n) !₂[10,5] = !₂[6,8] + (1/2 : ℝ)^n • !₂[4,-3] := by
    rw [a,map_add,map_smul,scale T k n,scale T (a := 1) (h.trans (one_smul ℝ _).symm) n,
      one_pow,one_smul,b]
  refine ⟨eq,?_⟩
  simp_rw [eq]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := (!₂[6,8] : Plane))).add
    (ht.smul (tendsto_const_nhds (x := (!₂[4,-3] : Plane))))

end
end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.Operators
