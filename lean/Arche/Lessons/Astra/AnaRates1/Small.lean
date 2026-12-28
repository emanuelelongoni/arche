import Arche.Lessons.Astra.AnaRates1.Trap
import Arche.Lessons.Astra.AnaRates1.Well
import Arche.Lessons.Astra.AnaRates1.Global
import Arche.Lessons.Astra.AnaRates1.Spacing

open Filter Topology Set
namespace Arche.Lessons.Astra.AnaRates1.Small

open Real
open scoped NNReal

def Released (V : ℝ → ℝ) (R h : ℝ) (x : ℝ → ℝ) :=
  x 0 = h ∧ deriv x 0 = 0 ∧ ∀ t, |x t| < R ∧
    HasDerivAt x (deriv x t) t ∧ HasDerivAt (deriv x) (-deriv V (x t)) t

lemma reflect {F x v : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K F)
    (dx : ∀ t, HasDerivAt x (v t) t) (dv : ∀ t, HasDerivAt v (-F (x t)) t)
    (s : ℝ) (vs : v s = 0) : ∀ t, x (2*s-t) = x t := by
  let y (t : ℝ) := x (2*s-t)
  let w (t : ℝ) := -v (2*s-t)
  have dy (t) : HasDerivAt y (w t) t := by
    simpa [y,w,Function.comp_def] using (dx (2*s-t)).comp t ((hasDerivAt_id' t).const_sub (2*s))
  have dw (t) : HasDerivAt w (-F (y t)) t := by
    simpa [y,w,Function.comp_def] using! ((dv (2*s-t)).comp t ((hasDerivAt_id' t).const_sub (2*s))).neg
  exact congrFun (Global.unique hf dy dw dx dv s (by simp [two_mul]) (by simp [w,two_mul,vs]))

lemma regularity {V : ℝ → ℝ} {R w : ℝ} (hR : 0 < R)
    (c : ContDiffOn ℝ 2 V (Ioo (-R) R)) (z : deriv (deriv V) 0 = w^2) :
    (∀ y, |y| < R → HasDerivAt V (deriv V y) y) ∧
    ContDiffOn ℝ 1 (deriv V) (Ioo (-R) R) ∧ HasDerivAt (deriv V) (w^2) 0 := by
  have cf : ContDiffOn ℝ 1 (deriv V) (Ioo (-R) R) :=
    c.deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨fun y hy => ((c.differentiableOn (by norm_num)) y (abs_lt.mp hy)).differentiableAt
    (isOpen_Ioo.mem_nhds (abs_lt.mp hy)) |>.hasDerivAt, cf, ?_⟩
  have hz : (0:ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  rw [← z]
  exact ((cf.differentiableOn one_ne_zero _ hz).differentiableAt
    (isOpen_Ioo.mem_nhds hz)).hasDerivAt

/-- The corrected proof excludes shorter periods directly by the signs of the velocities. -/
theorem corrected {V : ℝ → ℝ} {R w ε : ℝ} (hR : 0 < R)
    (c : ContDiffOn ℝ 2 V (Ioo (-R) R)) (z : deriv V 0 = 0)
    (zz : deriv (deriv V) 0 = w^2) (hw : 0 < w) (he : 0 < ε) (hew : ε < w) :
    ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      ∃ x, Released V R h x ∧ (∀ y, Released V R h y → y = x) ∧
        ∃ T, IsLeast {P | 0 < P ∧ Function.Periodic x P} T ∧
          2*π/(w+ε) < T ∧ T < 2*π/(w-ε) := by
  obtain ⟨d,cf,dz⟩ := regularity hR c zz
  obtain ⟨r,δ,_,hrR,hδ,hδr,q,cq,bq,barrier⟩ :=
    Well.well hR (sub_pos.mpr hew) (sub_lt_self w he) (lt_add_of_pos_right w he)
      d cf.continuousOn z dz
  have sub : Icc (-r) r ⊆ Ioo (-R) R :=
    fun _ hy => abs_lt.mp ((abs_le.mpr hy).trans_lt hrR)
  obtain ⟨K,hK⟩ := (cf.mono sub).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨F,hF,eq⟩ := hK.extend_real
  refine ⟨δ,hδ,?_⟩
  intro h hn hh
  obtain ⟨pos,lo,hi⟩ := barrier h hn hh
  have localD (y) (hy : |y| ≤ r) := d y (hy.trans_lt hrR)
  obtain ⟨x,v,x0,v0,dx,dv⟩ := Global.motion hF h
  have cv := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  have inside := Trap.confined (hh.trans_le hδr) lo hi localD x0 v0 dx cv
    (fun t ht => by rw [eq (abs_le.mp ht)]; exact dv t)
  have mem (t) : x t ∈ Icc (-r) r := abs_le.mp (inside t).1.le
  have vel : deriv x = v := funext fun t => (dx t).deriv
  refine ⟨x, ?_, ?_, ?_⟩
  · unfold Released
    rw [vel]
    exact ⟨x0,v0,fun t => ⟨(inside t).1.trans hrR,dx t,by rw [eq (mem t)]; exact dv t⟩⟩
  · rintro y ⟨y0,u0,sol⟩
    have dy (t) := (sol t).2.1
    have du (t) := (sol t).2.2
    have cu := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
    have iy := Trap.confined (hh.trans_le hδr) lo hi localD y0 u0 dy cu (fun t _ => du t)
    refine Global.unique hF dy ?_ dx dv 0 (y0.trans x0.symm) (u0.trans v0.symm)
    intro t
    rw [← eq (abs_le.mp (iy t).1.le)]
    exact du t
  · have cx := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
    have C : Continuous (q ∘ x) := cq.comp_continuous cx mem
    refine Spacing.period (sub_pos.mpr hew) (add_pos hw he) C
      (fun t => (bq _ (inside t).1.le).2) dx ?_ (by rw [x0]; exact abs_pos.mp hn) v0 ?_
      (reflect hF dx dv)
    · intro t
      rw [Function.comp_apply,neg_mul,(bq _ (inside t).1.le).1,eq (mem t)]
      exact dv t
    · intro t ht hv
      have e := (inside t).2
      rw [ht,hv] at e
      linarith

end Arche.Lessons.Astra.AnaRates1.Small
