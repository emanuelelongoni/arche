import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Borders
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Round
import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Equation
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Borders Round TauCeti Manifold

lemma compact_Q (n : ℕ) : IsCompact (Q n) := by
  have closed : IsClosed (Q n) := by
    unfold Q
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (quartic_cont i)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:Plane) (2*(n:ℝ)+5)) closed ?_
  intro q h
  have l : fourth (coords (none : Rim n) q) ≤ 2^4 := by
    simpa only [quartic,gap,sign,rimRad,neg_one_mul,neg_nonneg,sub_nonpos] using h none
  have hh : rho (none : Rim n) q ≤ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by norm_num)
      ((fourth_bounds _).1.trans l)
  rw [core_out q (by norm_num),abs_le,abs_le] at hh
  obtain ⟨⟨a,b⟩,c,d⟩ := hh
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  have nn : (0:ℝ) ≤ n := by positivity
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma core_Q (n : ℕ) : core n ⊆ Q n := fun q h i =>
  gamma_pos.le.trans (quartic_bound i q (h i))

lemma sq_nn (w : Space) : 0 ≤ Shared.sq w := by unfold Shared.sq; positivity
lemma sq_zero {w : Space} : Shared.sq w = 0 ↔ w = 0 := by
  constructor
  · intro h
    unfold Shared.sq at h
    exact Prod.ext (by change w.1 = 0; nlinarith [sq_nonneg w.2.1,sq_nonneg w.2.2])
      (Prod.ext (by change w.2.1 = 0; nlinarith [sq_nonneg w.1,sq_nonneg w.2.2])
        (by change w.2.2 = 0; nlinarith [sq_nonneg w.1,sq_nonneg w.2.1]))
  · rintro rfl; norm_num [Shared.sq]

lemma sq_smul (t : ℝ) (w : Space) : Shared.sq (t • w) = t^2 * Shared.sq w := by
  simp only [Shared.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma norm_le_sq (w : Space) : ‖w‖ ^ 2 ≤ Shared.sq w := by
  simp only [Shared.sq,Prod.norm_def,Real.norm_eq_abs]
  have h (x y : ℝ) : (max x y)^2 ≤ x^2+y^2 := by
    rcases le_total x y with b|b
    · rw [max_eq_right b]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left b]; exact le_add_of_nonneg_right (sq_nonneg _)
  have a := h |w.1| (max |w.2.1| |w.2.2|)
  have b := h |w.2.1| |w.2.2|
  simp only [sq_abs] at a b
  linarith

@[fun_prop] lemma smooth_sq : ContDiff ℝ ∞ Shared.sq := by unfold Shared.sq; fun_prop
@[fun_prop] lemma cont_sq : Continuous Shared.sq := smooth_sq.continuous
@[fun_prop] lemma smooth (n : ℕ) : ContDiff ℝ ∞ (equation n) := by unfold equation; fun_prop
lemma level_iff (z : Five) : z ∈ level n ↔ Shared.sq z.2 = height n z.1 := sub_eq_zero

lemma compact_level (n : ℕ) : IsCompact (level n) := by
  have closed : IsClosed (level n) := isClosed_eq (smooth n).continuous continuous_const
  refine IsCompact.of_isClosed_subset ((compact_Q n).prod (isCompact_closedBall (0:Space) 1))
    closed ?_
  intro z hz
  have e := (level_iff z).mp hz
  have h := (height_nn z.1).mp (e ▸ sq_nn z.2)
  refine ⟨h,?_⟩
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_le_sq z.2,height_le z.1 h]

theorem onto (n : ℕ) (z : Five) (h : equation n z = 0) :
    Surjective (fderiv ℝ (equation n) z) := by
  obtain ⟨q,w⟩ := z
  have v : ∃ v, fderiv ℝ (equation n) (q,w) v ≠ 0 := by
    have d := ((smooth n).differentiable (by simp) (q,w)).hasFDerivAt
    by_cases hw : w = 0
    · have hq : height n q = 0 := ((level_iff (q,w)).mp h).symm.trans (sq_zero.mpr hw)
      obtain ⟨v,hv⟩ := transverse hq
      let f := fun x : Plane => (x,w)
      have df : HasFDerivAt f (ContinuousLinearMap.inl ℝ Plane Space) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const _ _)
      have a := d.comp q df
      have b := ((height_smooth n).differentiable (by simp) q).hasFDerivAt.const_sub (Shared.sq w)
      have k := DFunLike.congr_fun (a.unique b) v
      exact ⟨(v,0),fun m => hv (neg_eq_zero.mp (k.symm.trans m))⟩
    · let f := fun t : ℝ => (q,t • w)
      have e : f 1 = (q,w) := by simp [f]
      have df : HasDerivAt f (0,w) 1 := (hasDerivAt_const _ _).prodMk
        (by simpa using (hasDerivAt_id' (1:ℝ)).smul_const w)
      have t := ((smooth n).differentiable (by simp) (f 1)).hasFDerivAt.comp_hasDerivAt 1 df
      have eq : equation n ∘ f = fun t => t^2 * Shared.sq w - height n q := by
        funext t; simp [equation,f,sq_smul]
      rw [eq,e] at t
      have u := (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (Shared.sq w)).sub_const (height n q)
      refine ⟨(0,w),?_⟩
      rw [t.unique u]
      simp [hw,sq_zero]
  obtain ⟨u,hu⟩ := v
  intro t
  exact ⟨(t / fderiv ℝ (equation n) (q,w) u) • u,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]⟩

/-- Step 2. The four-dimensional regular fibre in five-space. -/
theorem manifold (n : ℕ) : ∃ a : ChartedSpace (Vec 4) (level n), letI := a
    IsManifold 𝓘(ℝ, Vec 4) ∞ (level n) ∧ IsSmoothEmbedding 𝓘(ℝ,Vec 4) 𝓘(ℝ,Five) ∞
      (Subtype.val : level n → Five) := by
  have reg : IsRegularValue 𝓘(ℝ,Five) 𝓘(ℝ,ℝ) (equation n) 0 :=
    fun z hz => isRegularPoint_iff_surjective_fderiv.mpr (onto n z hz)
  have ex := exists_regularFiber_smoothEmbedding (by simp) (smooth n).contMDiff
    BoundarylessManifold.isInteriorPoint reg
  have dim : finrank ℝ Five - finrank ℝ ℝ = 4 := by simp [Five,Plane,Space,finrank_prod]
  rw [dim] at ex
  obtain ⟨a,m,e,_⟩ := ex
  exact ⟨a,m,e⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Equation
