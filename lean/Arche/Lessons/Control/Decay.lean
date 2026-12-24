import Arche.Lessons.Control.Hautus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
/-! # The exponential of a stable matrix decays

The step from (1) to (2) of `ana.ode.stability`, which several proofs on control cite. The space is
the sum of the generalised eigenspaces, on each of which the exponential is `e^{λt}` times a
polynomial in `t`. -/
open Matrix NormedSpace Set
open scoped Matrix.Norms.Operator Topology
noncomputable section
namespace Arche.Lessons.Control.Decay
open Shared Hautus
variable {n : ℕ}

/-- On a generalised eigenvector the exponential is an exponential function times a polynomial. -/
lemma onGeneral (M : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (k : ℕ) (v : Fin n → ℂ)
    (h : ((M - l • 1) ^ k) *ᵥ v = 0) (t : ℝ) : exp (t • M) *ᵥ v =
      Complex.exp (t * l) • ∑ j ∈ Finset.range k,
        ((j.factorial : ℝ)⁻¹ * t ^ j) • ((M - l • 1) ^ j *ᵥ v) := by
  have split : t • M = ((t * l : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) + t • (M - l • 1) := by
    rw [smul_sub, mul_smul, ← Complex.coe_smul t (l • (1 : Matrix (Fin n) (Fin n) ℂ))]; simp
  have scal : exp ((t * l : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Complex.exp (t * l) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  let ev : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun N => N *ᵥ v
      map_add' := fun a b => add_mulVec a b v
      map_smul' := fun c a => smul_mulVec c a v }
  have ser := ev.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (t • (M - l • 1)))
  have term : ∀ j : ℕ, ev ((j.factorial : ℝ)⁻¹ • (t • (M - l • 1)) ^ j) =
      ((j.factorial : ℝ)⁻¹ * t ^ j) • ((M - l • 1) ^ j *ᵥ v) := fun j => by
    rw [smul_pow, smul_smul, map_smul]; rfl
  simp only [term] at ser
  have fin : HasSum (fun j : ℕ => ((j.factorial : ℝ)⁻¹ * t ^ j) • ((M - l • 1) ^ j *ᵥ v))
      (∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹ * t ^ j) • ((M - l • 1) ^ j *ᵥ v)) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hj))
      rw [add_comm k d, pow_add (M - l • 1), ← mulVec_mulVec, h, mulVec_zero, smul_zero]
  have e : exp (t • (M - l • 1)) *ᵥ v = _ := ser.unique fin
  rw [split, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), scal,
    ← mulVec_mulVec, e, smul_mulVec, one_mulVec]

/-- The vectors on which the exponential decays at least like `e^{-αt}`. -/
def small (M : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t → ‖exp (t • M) *ᵥ v‖ ≤ c * Real.exp (-a * t)}
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, fun t ht => ?_⟩
    rw [mulVec_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hc t ht) (hd t ht))
  zero_mem' := ⟨0, fun t _ => by simp⟩
  smul_mem' := by
    rintro z x ⟨c, hc⟩
    refine ⟨‖z‖ * c, fun t ht => ?_⟩
    rw [mulVec_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc t ht) (norm_nonneg _)

lemma general_small (M : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) {a : ℝ} (hl : l.re < -a) (k : ℕ)
    (v : Fin n → ℂ) (h : ((M - l • 1) ^ k) *ᵥ v = 0) : v ∈ small M a := by
  let b := -a - l.re
  have hb : 0 < b := by simp only [b]; linarith
  refine ⟨∑ j ∈ Finset.range k, (b ^ j)⁻¹ * ‖(M - l • 1) ^ j *ᵥ v‖, fun t ht => ?_⟩
  rw [onGeneral M l k v h, norm_smul, Complex.norm_exp]
  have re : ((t : ℂ) * l).re = t * l.re := by simp
  have fe : Real.exp (-a * t) = Real.exp (t * l.re) * Real.exp (b * t) := by
    rw [← Real.exp_add]; congr 1; simp only [b]; ring
  rw [re, fe, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Real.exp_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ (j.factorial : ℝ)⁻¹ * t ^ j by positivity),
    mul_right_comm (b ^ j)⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have p := Real.pow_div_factorial_le_exp (b * t) (by positivity) j
  calc (j.factorial : ℝ)⁻¹ * t ^ j = (b ^ j)⁻¹ * ((b * t) ^ j / j.factorial) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)

/-- All zeros of the characteristic polynomial lie to the left of some `-α < 0`. -/
lemma gap {A : Matrix (Fin n) (Fin n) ℝ} (h : Stable A) :
    ∃ a > 0, ∀ z : ℂ, (cx A).charpoly.IsRoot z → z.re < -a := by
  let s := (cx A).charpoly.roots.toFinset
  have mem : ∀ z, (cx A).charpoly.IsRoot z → z ∈ s := fun z hz =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (cx A).charpoly_monic.ne_zero).mpr hz)
  rcases s.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun z hz => absurd (mem z hz) (by simp [e])⟩
  · obtain ⟨w, hw, max⟩ := s.exists_max_image Complex.re ne
    have hw' := h w ((Polynomial.mem_roots (cx A).charpoly_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp hw))
    exact ⟨-w.re / 2, by linarith, fun z hz => by have := max z (mem z hz); linarith⟩

lemma exp_cx (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : exp (t • cx A) = cx (exp (t • A)) := by
  have c : Continuous (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _) c (t • A)
  refine Eq.trans ?_ this.symm
  congr 1
  ext i j
  simp

/-- For a stable matrix `|e^{tA}x| ≤ c e^{-αt}|x|` for `t ≥ 0`, in the maximum norm. -/
theorem decay {A : Matrix (Fin n) (Fin n) ℝ} (h : Stable A) :
    ∃ c > 0, ∃ a > 0, ∀ t : ℝ, 0 ≤ t → ∀ x : V n,
      ‖exp (t • A) *ᵥ x‖ ≤ c * Real.exp (-a * t) * ‖x‖ := by
  obtain ⟨a, ha, left⟩ := gap h
  have all : small (cx A) a = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (cx A).mulVecLin]
    refine iSup_le fun l v hv => ?_
    by_cases z : v = 0
    · rw [z]; exact Submodule.zero_mem _
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
    have r : (cx A).charpoly.IsRoot l := by
      have e : Module.End.HasEigenvalue (cx A).mulVecLin l := by
        apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k)
        rw [Module.End.hasGenEigenvalue_iff, Submodule.ne_bot_iff]
        exact ⟨v, by rw [Module.End.mem_genEigenspace_nat]; exact hk, z⟩
      have := Module.End.hasEigenvalue_iff_isRoot_charpoly _ l |>.mp e
      rwa [Matrix.charpoly_mulVecLin] at this
    refine general_small _ l (left l r) k v ?_
    rw [← Matrix.mulVecLin_apply, Matrix.mulVecLin_pow]
    have e : (cx A - l • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin = (cx A).mulVecLin - l • 1 := by
      ext x; simp
    rw [e]; exact hk
  have col : ∀ j : Fin n, ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • cx A) *ᵥ Pi.single j 1‖ ≤ c * Real.exp (-a * t) := fun j => by
    have : (Pi.single j 1 : Fin n → ℂ) ∈ small (cx A) a := by rw [all]; trivial
    exact this
  choose c hc using col
  refine ⟨(∑ j, |c j|) + 1, by positivity, a, ha, fun t ht x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have en : ∀ j, |exp (t • A) i j| ≤ |c j| * Real.exp (-a * t) := fun j => by
    have := (norm_le_pi_norm _ i).trans (hc j t ht)
    rw [exp_cx, mulVec_single_one] at this
    simp only [col_apply, map_apply, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _))
  calc ‖(exp (t • A) *ᵥ x) i‖ ≤ ∑ j, |exp (t • A) i j| * |x j| := by
        rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ ≤ ∑ j, |c j| * Real.exp (-a * t) * ‖x‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul (en j) (norm_le_pi_norm x j) (abs_nonneg _) (by positivity)
    _ = (∑ j, |c j|) * (Real.exp (-a * t) * ‖x‖) := by simp only [Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A solution of `y' = My` is the exponential applied to its starting point. -/
lemma free (M : Matrix (Fin n) (Fin n) ℝ) {y : ℝ → V n} {T : ℝ} (hT : 0 ≤ T)
    (h : VPrim T y (fun t => M *ᵥ y t)) : ∀ t ∈ Icc 0 T, y t = exp (t • M) *ᵥ y 0 := by
  have z : IsControl T (fun _ : ℝ => (0 : V 1)) := IsControl.of_continuousOn continuousOn_const
  have := state_unique M (0 : Matrix (Fin n) (Fin 1) ℝ) (y 0) hT z rfl
    (h.congr_deriv fun t => by rw [mulVec_zero, add_zero])
  intro t ht
  rw [this t ht, state]
  simp

/-- The same for a solution of the differential equation on `[0,∞)`. -/
lemma freeDeriv (M : Matrix (Fin n) (Fin n) ℝ) {y : ℝ → V n}
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt y (M *ᵥ y t) (Ici 0) t) :
    ∀ t, 0 ≤ t → y t = exp (t • M) *ᵥ y 0 := by
  intro t ht
  have d : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (M *ᵥ y s) (Icc 0 t) s := fun s hs =>
    (h s hs.1).mono Icc_subset_Ici_self
  have c : ContinuousOn y (Icc 0 t) := fun s hs => (d s hs).continuousWithinAt
  have cM : ContinuousOn (fun s => M *ᵥ y s) (Icc 0 t) :=
    (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn c
  exact free M ht (fun i => Prim.of_deriv ht (fun s hs => hasDerivWithinAt_pi.mp (d s hs) i)
    ((continuous_apply i).comp_continuousOn cM)) t (right_mem_Icc.mpr ht)

/-- All solutions of `y' = My` tend to `0` if `M` is stable. -/
lemma tendsto_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : Stable M) (x : V n) :
    Filter.Tendsto (fun t : ℝ => exp (t • M) *ᵥ x) Filter.atTop (𝓝 0) := by
  obtain ⟨c, _, a, ha, hc⟩ := decay hM
  have e : Filter.Tendsto (fun t : ℝ => c * Real.exp (-a * t) * ‖x‖) Filter.atTop (𝓝 0) := by
    have : Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).mpr Filter.tendsto_id)
    simpa using (this.const_mul c).mul_const ‖x‖
  exact squeeze_zero_norm' ((Filter.eventually_ge_atTop 0).mono fun t ht => hc t ht x) e

end Arche.Lessons.Control.Decay
