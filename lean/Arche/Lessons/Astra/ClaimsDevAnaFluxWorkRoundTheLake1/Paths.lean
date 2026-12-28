import Arche.Lessons.Astra.AnaFlux1.Work
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Paths
open Arche.Lessons.Astra.AnaFlux1.Work Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem constant (w : E) {U : Set E} {p q : E} {u : ℝ}
    (path : Walk U (fun _ => w) p q u) :
    u = ⟪w, q - p⟫ ∧ (p = q → u = 0) := by
  have h := path.change (f := innerSL ℝ w) continuousOn_const
    (fun _ _ => (innerSL ℝ w).hasFDerivAt)
  rw [← map_sub] at h
  exact ⟨h,fun e => by rw [h,e,sub_self,map_zero]⟩

/-- Split at clock corners and preimages of path corners. Each leaf records
the two work integrals on matching intervals. -/
inductive Paired (F : E → E) (γ : ℝ → E) (τ : ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → Prop where
  | arc {l r : ℝ} (lr : l ≤ r) (inc : StrictMonoOn τ (Icc l r))
      (v : ℝ → E) (s : ℝ → ℝ)
      (d : ∀ x ∈ Icc (τ l) (τ r), HasDerivWithinAt γ (v x) (Icc (τ l) (τ r)) x)
      (cv : ContinuousOn v (Icc (τ l) (τ r)))
      (dt : ∀ t ∈ Icc l r, HasDerivWithinAt τ (s t) (Icc l r) t)
      (cs : ContinuousOn s (Icc l r)) :
      Paired F γ τ l r (∫ x in τ l..τ r, ⟪F (γ x), v x⟫)
        (∫ t in l..r, ⟪F ((γ ∘ τ) t), s t • v (τ t)⟫)
  | join {l m r u v x y : ℝ} : Paired F γ τ l m u x → Paired F γ τ m r v y →
      Paired F γ τ l r (u+v) (x+y)

theorem changeTime {F : E → E} {U : Set E} :
    (∀ (p q : E) (w : ℝ), Walk U F p q w → Walk U F q p (-w)) ∧
    ∀ (γ : ℝ → E) (τ : ℝ → ℝ) (l r u w : ℝ),
      Paired F γ τ l r u w → w = u ∧ Walk univ F ((γ ∘ τ) l) ((γ ∘ τ) r) w := by
  refine ⟨fun _ _ _ h => h.reverse,?_⟩
  intro γ τ l r u w h
  induction h with
  | join _ _ ih ij => exact ⟨congrArg₂ (· + ·) ih.1 ij.1,ih.2.join ij.2⟩
  | @arc l r lr inc v s d cv dt cs =>
    have ct : ContinuousOn τ (Icc l r) := fun t ht => (dt t ht).continuousWithinAt
    have maps := inc.monotoneOn.mapsTo_Icc
    have D (t) (ht : t ∈ Ioo l r) := (dt t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    constructor
    · have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a:=l) (b:=r) (f:=τ) (f':=s) (g:=fun x => ⟪F (γ x), v x⟫)
        (by rwa [uIcc_of_le lr]) (by rwa [min_eq_left lr,max_eq_right lr])
        (by
          rw [min_eq_left lr,max_eq_right lr]
          intro t ht
          rw [← (dt t (Ioo_subset_Icc_self ht)).derivWithin
            (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))]
          exact inc.monotoneOn.derivWithin_nonneg)
      simpa only [Function.comp_apply,real_inner_smul_right,mul_comm] using sub
    · apply Walk.arc l r (γ ∘ τ) (fun t => s t • v (τ t))
      · exact mapsTo_univ _ _
      · rw [uIcc_of_le lr]
        exact fun t ht => (d _ (maps ht)).scomp t (dt t ht) maps
      · rw [uIcc_of_le lr]
        exact cs.smul (cv.comp ct maps)

end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Paths
