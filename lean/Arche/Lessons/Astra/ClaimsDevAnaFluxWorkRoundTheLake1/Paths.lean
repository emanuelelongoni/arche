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

/-- Keep the actual path and its time interval in every piece. -/
inductive WorkOn (F : E → E) (γ : ℝ → E) : ℝ → ℝ → ℝ → Prop where
  | arc {a b : ℝ} (h : a ≤ b) (v : ℝ → E)
      (d : ∀ x ∈ Icc a b, HasDerivWithinAt γ (v x) (Icc a b) x)
      (cv : ContinuousOn v (Icc a b)) :
      WorkOn F γ a b (∫ x in a..b, ⟪F (γ x), v x⟫)
  | join {a m b u w : ℝ} : WorkOn F γ a m u → WorkOn F γ m b w → WorkOn F γ a b (u+w)

lemma reflect {F : E → E} {γ : ℝ → E} {a b u : ℝ} (c : ℝ) (h : WorkOn F γ a b u) :
    WorkOn F (fun t => γ (c-t)) (c-b) (c-a) (-u) := by
  induction h with
  | join _ _ l r => rw [neg_add_rev]; exact r.join l
  | @arc a b ab v d cv =>
    let τ := fun t : ℝ => c-t
    have maps : MapsTo τ (Icc (c-b) (c-a)) (Icc a b) := by
      intro t ht
      exact ⟨by unfold τ; linarith [ht.2],by unfold τ; linarith [ht.1]⟩
    have deriv (t : ℝ) : HasDerivWithinAt τ (-1) (Icc (c-b) (c-a)) t :=
      ((hasDerivAt_id' t).const_sub c).hasDerivWithinAt
    have e : (∫ t in c-b..c-a, ⟪F (γ (c-t)), (-1:ℝ) • v (c-t)⟫) =
        -(∫ t in a..b, ⟪F (γ t), v t⟫) := by
      simp only [neg_one_smul,inner_neg_right,intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_comp_sub_left (fun x => ⟪F (γ x), v x⟫) c,
        sub_sub_cancel,sub_sub_cancel]
    rw [← e]
    exact WorkOn.arc (sub_le_sub_left ab c) (fun t => (-1:ℝ) • v (τ t))
      (fun t ht => (d _ (maps ht)).scomp t (deriv t) maps)
      (continuousOn_const.smul (cv.comp (continuousOn_const.sub continuousOn_id) maps))

theorem changeTime {F : E → E} :
    (∀ (γ : ℝ → E) (a b w : ℝ), WorkOn F γ a b w →
      WorkOn F (fun t => γ (a+b-t)) a b (-w)) ∧
    ∀ (γ : ℝ → E) (τ : ℝ → ℝ) (l r u w : ℝ),
      Paired F γ τ l r u w → w = u ∧ Walk univ F ((γ ∘ τ) l) ((γ ∘ τ) r) w := by
  constructor
  · intro γ a b w h
    simpa only [add_sub_cancel_right,add_sub_cancel_left] using reflect (a+b) h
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

