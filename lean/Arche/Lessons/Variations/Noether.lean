import Mathlib
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace Arche.Lessons.Variations.Noether

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable section

def Y (R : ℝ × E → E) (x : E) := fderiv ℝ R (0,x) (1,0)
def push (R : ℝ × E → E) (s : ℝ) (x v : E) := fderiv ℝ R (s,x) (0,v)

set_option maxHeartbeats 800000 in
lemma mixed (R : ℝ × E → E) (x v : E) (h : ContDiffAt ℝ 2 R (0,x)) :
    HasDerivAt (fun s => push R s x v)
      (fderiv ℝ (fderiv ℝ R) (0,x) (0,v) (1,0)) 0 := by
  have ds : HasDerivAt (fun s : ℝ => (s,x)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have sym := h.isSymmSndFDerivAt (by simp)
  rw [← sym (1,0) (0,v)]
  have e := (d.comp_hasDerivAt 0 ds).clm_apply (hasDerivAt_const (0 : ℝ) ((0,v) : ℝ × E))
  simp only [map_zero,add_zero] at e
  exact e

lemma atZero (R : ℝ × E → E) (idR : ∀ x, R (0,x) = x)
    (x v : E) (h : ContDiffAt ℝ 2 R (0,x)) : push R 0 x v = v := by
  have dc : HasDerivAt (fun t : ℝ => t • v + x) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).add_const x
  have map := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk dc
  have d : HasFDerivAt R (fderiv ℝ R (0,x)) (0,(0 : ℝ) • v + x) := by
    simpa using (h.differentiableAt (by norm_num)).hasFDerivAt
  have dr := d.comp_hasDerivAt 0 map
  simp only [Function.comp_def,idR] at dr
  exact dr.unique dc

set_option maxHeartbeats 600000 in
/-- ana.variations.noether.proof. Differentiate the symmetry, exchange the mixed
derivatives and apply the product rule to the stationary momentum pairing. -/
theorem conservation {a b : ℝ} (_ab : a < b)
    (L : ℝ → E × E → ℝ) (x v : ℝ → E) (P Q : ℝ → E →L[ℝ] ℝ)
    (cx : ContinuousOn x (Icc a b)) (dx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t)
    (cp : ContinuousOn P (Icc a b)) (dp : ∀ t ∈ Ioo a b, HasDerivAt P (Q t) t)
    (dl : ∀ t ∈ Ioo a b, HasFDerivAt (L t) ((Q t).coprod (P t)) (x t,v t))
    (R : ℝ × E → E) (idR : ∀ z, R (0,z) = z)
    (smooth : ∀ z, ContDiffAt ℝ 2 R (0,z))
    (inv : ∀ t ∈ Ioo a b, ∀ z w, ∀ᶠ s in 𝓝 (0 : ℝ),
      L t (R (s,z),push R s z w) = L t (z,w)) :
    ∀ t ∈ Icc a b, P t (Y R (x t)) = P a (Y R (x a)) := by
  let B := fun t => P t (Y R (x t))
  have cb : ContinuousOn B (Icc a b) := by
    apply cp.clm_apply
    intro t ht
    have d := ((smooth (x t)).fderiv_right (m := 1) (by norm_num)).continuousAt
    have path : ContinuousWithinAt (fun s => ((0 : ℝ),x s)) (Icc a b) t :=
      continuousWithinAt_const.prodMk (cx t ht)
    exact (d.comp_continuousWithinAt (f := fun s => ((0 : ℝ),x s)) path).clm_apply
      (continuousWithinAt_const (b := ((1,0) : ℝ × E)))
  have zero (t) (ht : t ∈ Ioo a b) : HasDerivAt B 0 t := by
    have h := smooth (x t)
    have ds : HasDerivAt (fun s : ℝ => (s,x t)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have move := (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 ds
    have path := move.prodMk (mixed R (x t) (v t) h)
    have dl' : HasFDerivAt (L t) ((Q t).coprod (P t)) (R (0,x t),push R 0 (x t) (v t)) := by
      rw [idR,atZero R idR _ _ h]
      exact dl t ht
    have fixed := (dl'.comp_hasDerivAt 0 path).unique
      ((hasDerivAt_const (0 : ℝ) (L t (x t,v t))).congr_of_eventuallyEq (inv t ht _ _))
    have dy := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk (dx t ht))).clm_apply
        (hasDerivAt_const t ((1,0) : ℝ × E))
    simp only [map_zero,add_zero] at dy
    rw [← fixed]
    exact (dp t ht).clm_apply dy
  intro t ht
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have eq := integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0 : ℝ)) ht.1 (cb.mono sub)
    (fun s hs => zero s ⟨hs.1,hs.2.trans_le ht.2⟩) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using eq.symm : B t - B a = 0)
end

end Arche.Lessons.Variations.Noether
