import Mathlib
noncomputable section
set_option maxHeartbeats 800000

namespace Arche.Lessons.Pde.Burgers
open Set MeasureTheory intervalIntegral
abbrev Plane := ℝ × ℝ
abbrev Field := Plane → ℝ
def strip (I : Set ℝ) := {z : Plane | z.2 ∈ I}

structure Solution (f : ℝ → ℝ) (I : Set ℝ) (u : Field)
    (D : Plane → Plane →L[ℝ] ℝ) : Prop where
  diff : ∀ z ∈ strip I, HasFDerivWithinAt u (D z) (strip I) z
  smooth : ContinuousOn D (strip I)
  initial : ∀ x, u (x,0) = f x
  pde : ∀ z ∈ strip I, D z (u z,1) = 0

def phi (f : ℝ → ℝ) (t y : ℝ) := y + t * f y

variable {f : ℝ → ℝ} {I : Set ℝ} {u : Field} {D : Plane → Plane →L[ℝ] ℝ}

/-- ana.pde.burgers.proof (a). Multiply the discrepancy by the integrating factor. -/
theorem travel (h : Solution f I u D) (y t : ℝ) (ht : 0 ≤ t) (hi : Icc 0 t ⊆ I) :
    u (phi f t y,t) = f y := by
  let z : ℝ → Plane := fun s => (phi f s y,s)
  have hz (s : ℝ) : HasDerivAt z (f y,1) s := by
    simpa [z, phi] using HasDerivAt.prodMk (((hasDerivAt_id' s).mul_const (f y)).const_add y)
      (hasDerivAt_id' s)
  have zm : MapsTo z (Icc 0 t) (strip I) := fun _ hs => hi hs
  have zc : Continuous z := continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt
  let w := fun s => u (z s) - f y
  let clamp := fun s : ℝ => max 0 (min s t)
  let a := fun s => D (z (clamp s)) (1,0)
  have ac : Continuous a := by
    have hc : Continuous clamp := by unfold clamp; fun_prop
    have hd := h.smooth.comp_continuous (zc.comp hc)
      (fun s => zm (show clamp s ∈ Icc 0 t from
        ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩))
    exact hd.clm_apply continuous_const
  have dw (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt w (-(a s) * w s) (Icc 0 t) s := by
    have d := ((h.diff _ (zm hs)).comp_hasDerivWithinAt s
      (hz s).hasDerivWithinAt zm).sub_const (f y)
    have he : clamp s = s := by simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
    have hv : (f y, (1 : ℝ)) = (u (z s), (1 : ℝ)) - w s • ((1,0) : Plane) := by
      ext <;> simp [w]
    rw [hv, map_sub, h.pde _ (zm hs), map_smul, smul_eq_mul] at d
    unfold a
    rw [he, show -D (z s) (1,0) * w s = 0 - w s * D (z s) (1,0) by ring]
    exact d
  let A := fun s => ∫ r in (0 : ℝ)..s, a r
  have da (s : ℝ) : HasDerivAt A (a s) s :=
    integral_hasDerivAt_right (ac.intervalIntegrable _ _)
      ac.aestronglyMeasurable.stronglyMeasurableAtFilter ac.continuousAt
  let v := fun s => w s * Real.exp (A s)
  have dv (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt v 0 (Icc 0 t) s := by
    convert (dw s hs).mul (da s).exp.hasDerivWithinAt using 1
    ring
  have eq := integral_eq_sub_of_hasDerivAt_of_le (f := v) (f' := fun _ => (0 : ℝ)) ht
    (fun s hs => (dv s hs).continuousWithinAt)
    (fun s hs => (dv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    intervalIntegrable_const
  have w0 : w 0 = 0 := by simp [w,z,phi,h.initial]
  simp [v,w0,Real.exp_ne_zero] at eq
  exact sub_eq_zero.mp eq

/-- ana.pde.burgers.proof (b), breakdown even when the infimum is not attained. -/
theorem breakdown (hf : ContDiff ℝ 1 f) (hm : sInf (range (deriv f)) < 0)
    {T : ℝ} (hT : -1 / sInf (range (deriv f)) < T) :
    ¬ Solution f (Ico 0 T) u D := by
  intro h
  have pos := lt_trans (div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hm) hT
  have hlt : sInf (range (deriv f)) < -1 / T := by
    rw [lt_div_iff₀ pos, mul_comm]
    exact (div_lt_iff_of_neg hm).mp hT
  obtain ⟨_, ⟨y,rfl⟩, hy⟩ := exists_lt_of_csInf_lt (range_nonempty _) hlt
  have hn := lt_trans hy (div_neg_of_neg_of_pos (by norm_num) pos)
  let t := -1 / deriv f y
  have ht : 0 ≤ t := (div_pos_of_neg_of_neg (by norm_num) hn).le
  have htT : t < T := by
    rw [show t = -1 / deriv f y from rfl, div_lt_iff_of_neg hn, mul_comm]
    exact (lt_div_iff₀ pos).mp hy
  let z := fun x => (phi f t x,t)
  have he : u ∘ z = f := funext fun x => travel h x t ht
    (fun _ hs => ⟨hs.1, hs.2.trans_lt htT⟩)
  have dz : HasDerivAt z (0 : Plane) y := by
    have d := ((hasDerivAt_id' y).add
      (((hf.differentiable one_ne_zero) y).hasDerivAt.const_mul t)).prodMk (hasDerivAt_const y t)
    rw [show 1 + t * deriv f y = 0 by unfold t; rw [div_mul_cancel₀ _ hn.ne]; ring] at d
    exact d
  have du := (h.diff (z y) (show t ∈ Ico 0 T from ⟨ht,htT⟩)).comp_hasDerivAt y dz
    (Filter.Eventually.of_forall fun _ => show t ∈ Ico 0 T from ⟨ht,htT⟩)
  rw [he,map_zero] at du
  exact hn.ne du.deriv

def times (m : ℝ) : Set ℝ := if m < 0 then Ico 0 (-1/m) else Ici 0

lemma interval {m t : ℝ} (ht : t ∈ times m) :
    0 ≤ t ∧ Icc 0 t ⊆ times m ∧ 0 < 1 + t*m := by
  unfold times at *
  by_cases hm : m < 0
  · rw [ite_eq_left hm] at ht ⊢
    exact ⟨ht.1,fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩,
      by linarith [(lt_div_iff_of_neg hm).mp ht.2]⟩
  · rw [ite_eq_right hm] at ht ⊢
    exact ⟨ht,Icc_subset_Ici_self,add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg ht (le_of_not_gt hm))⟩

lemma slope (_hf : ContDiff ℝ 1 f) (hb : BddBelow (range (deriv f)))
    {t : ℝ} (ht : t ∈ times (sInf (range (deriv f)))) (x : ℝ) :
    1 + t * sInf (range (deriv f)) ≤ 1 + t * deriv f x :=
  add_le_add_right (mul_le_mul_of_nonneg_left (csInf_le hb (mem_range_self x))
    (interval ht).1) _

lemma bij (hf : ContDiff ℝ 1 f) (hb : BddBelow (range (deriv f)))
    {t : ℝ} (ht : t ∈ times (sInf (range (deriv f)))) : Function.Bijective (phi f t) := by
  let a := 1 + t * sInf (range (deriv f))
  have ha : 0 < a := (interval ht).2.2
  have d (x : ℝ) : HasDerivAt (phi f t) (1+t*deriv f x) x :=
    (hasDerivAt_id' x).add (((hf.differentiable one_ne_zero) x).hasDerivAt.const_mul t)
  have hc : Continuous (phi f t) := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have grow {x y : ℝ} (h : x < y) : a*(y-x) ≤ phi f t y - phi f t x := by
    obtain ⟨z,_,e⟩ := exists_hasDerivAt_eq_slope (phi f t) (fun x => 1+t*deriv f x)
      h hc.continuousOn (fun x _ => d x)
    exact (le_div_iff₀ (sub_pos.mpr h)).mp ((slope hf hb ht z).trans_eq e)
  have mono : StrictMono (phi f t) := fun _ _ h =>
    sub_pos.mp (lt_of_lt_of_le (mul_pos ha (sub_pos.mpr h)) (grow h))
  refine ⟨mono.injective, fun x => ?_⟩
  let r := (|x - phi f t 0| + 1)/a
  have hr : 0 < r := by unfold r; positivity
  have e : a*r = |x - phi f t 0| + 1 := mul_div_cancel₀ _ ha.ne'
  have lo : phi f t (-r) ≤ x := by
    linarith [grow (neg_lt_zero.mpr hr), neg_le_abs (x - phi f t 0)]
  have hi : x ≤ phi f t r := by linarith [grow hr, le_abs_self (x - phi f t 0)]
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (neg_le_self hr.le) hc.continuousOn
    (show x ∈ Icc _ _ from ⟨lo,hi⟩)
  exact ⟨y,hy⟩

def flow (f : ℝ → ℝ) (p : Plane) : Plane := (phi f p.2 p.1,p.2)

lemma regular (hf : ContDiff ℝ 1 f) (p : Plane) (hp : 0 < 1+p.2*deriv f p.1) :
    ∃ e : Plane ≃L[ℝ] Plane, HasFDerivAt (flow f) (e : Plane →L[ℝ] Plane) p := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  let M := (X + (p.2 • (deriv f p.1 • X) + f p.1 • Y)).prod Y
  have dm : HasFDerivAt (flow f) M p := by
    have dx : HasFDerivAt Prod.fst X p := hasFDerivAt_fst
    have dy : HasFDerivAt Prod.snd Y p := hasFDerivAt_snd
    exact (dx.add (dy.mul (((hf.differentiable one_ne_zero) p.1).hasDerivAt.comp_hasFDerivAt p dx))).prodMk dy
  have ker : LinearMap.ker M.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    change M z = 0 at hz
    have z2 : z.2 = 0 := congrArg Prod.snd hz
    have z1 : z.1 + (p.2 * (deriv f p.1 * z.1) + f p.1 * z.2) = 0 := congrArg Prod.fst hz
    have h : (1+p.2*deriv f p.1)*z.1 = 0 := by rw [z2] at z1; linarith
    exact Prod.ext ((mul_eq_zero.mp h).resolve_left hp.ne') z2
  have ran : LinearMap.range M.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp ker))
  exact ⟨ContinuousLinearEquiv.ofBijective M ker ran,dm⟩

/-- ana.pde.burgers.proof, step 2. Invert the triangular map locally and
identify its inverses on the strip by the global bijections at fixed time. -/
theorem lifespan (hf : ContDiff ℝ 1 f) (hb : BddBelow (range (deriv f))) :
    let J := times (sInf (range (deriv f)))
    ∃ u D, Solution f J u D ∧ ∀ v E, Solution f J v E → EqOn v u (strip J) := by
  intro J
  let inv : Plane → Plane := fun z => (Function.invFun (phi f z.2) z.1,z.2)
  have left (p : Plane) (hp : p ∈ strip J) : inv (flow f p) = p :=
    Prod.ext (Function.leftInverse_invFun (bij hf hb hp).1 p.1) rfl
  have right (z : Plane) (hz : z ∈ strip J) : flow f (inv z) = z :=
    Prod.ext (Function.rightInverse_invFun (bij hf hb hz).2 z.1) rfl
  have sc : ContDiff ℝ 1 (flow f) := by unfold flow phi; fun_prop
  have ic : ContDiffOn ℝ 1 inv (strip J) := by
    intro z hz
    let p := inv z
    have hp : p.2 ∈ J := hz
    obtain ⟨e,de⟩ := regular hf p ((interval hp).2.2.trans_le (slope hf hb hp p.1))
    have dc := sc.contDiffAt (x := p)
    let H := dc.toOpenPartialHomeomorph (flow f) de one_ne_zero
    have hm : z ∈ H.target := right z hz ▸
      (show flow f (inv z) ∈ H.target from dc.image_mem_toOpenPartialHomeomorph_target de one_ne_zero)
    have hloc : ContDiffAt ℝ 1 H.symm z := by
      have hh : ContDiffAt ℝ 1 H.symm (flow f (inv z)) := dc.to_localInverse de one_ne_zero
      rwa [right z hz] at hh
    refine hloc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (H.open_target.mem_nhds hm),
      self_mem_nhdsWithin] with w hw hw'
    have hwf : flow f (H.symm w) = w := H.right_inv hw
    have mem : H.symm w ∈ strip J := by
      change flow f (H.symm w) ∈ strip J
      rwa [hwf]
    exact (congrArg inv hwf).symm.trans (left _ mem)
  let U := fun z => f (inv z).1
  let D' := fderivWithin ℝ U (strip J)
  have uc : ContDiffOn ℝ 1 U (strip J) := hf.comp_contDiffOn ic.fst
  have ud (z : Plane) (hz : z ∈ strip J) : HasFDerivWithinAt U (D' z) (strip J) z :=
    (uc.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
  have uj : UniqueDiffOn ℝ J := by
    unfold J times
    split
    · exact uniqueDiffOn_Ico _ _
    · exact uniqueDiffOn_Ici _
  have us : UniqueDiffOn ℝ (strip J) := by
    have hset : strip J = (univ : Set ℝ) ×ˢ J := by ext; simp [strip]
    rw [hset]
    exact uniqueDiffOn_univ.prod uj
  have line (y t : ℝ) (ht : t ∈ J) : U (phi f t y,t) = f y :=
    congrArg (fun z : Plane => f z.1) (left (y,t) ht)
  have zero : (0 : ℝ) ∈ J := by
    unfold J times
    split <;> rename_i hm
    · exact ⟨le_rfl,div_pos_of_neg_of_neg (by norm_num) hm⟩
    · exact (le_refl (0 : ℝ))
  refine ⟨U,D',⟨ud,uc.continuousOn_fderivWithin us le_rfl,?_,?_⟩,?_⟩
  · intro x
    simpa [phi] using line x 0 zero
  · rintro ⟨x,t⟩ ht
    change t ∈ J at ht
    obtain ⟨y,rfl⟩ := (bij hf hb ht).2 x
    let z := fun s => (phi f s y,s)
    have dz : HasDerivAt z (f y,1) t := by
      simpa [z,phi] using HasDerivAt.prodMk (((hasDerivAt_id' t).mul_const (f y)).const_add y)
        (hasDerivAt_id' t)
    have du := (ud (z t) ht).comp_hasDerivWithinAt t (s := J) dz.hasDerivWithinAt
      (fun _ hs => hs)
    have dc : HasDerivWithinAt (U ∘ z) 0 J t :=
      (hasDerivWithinAt_const t J (f y)).congr (fun s hs => line y s hs) (line y t ht)
    rw [line y t ht]
    exact (uj t ht).eq_deriv J du dc
  · intro v E hv
    rintro ⟨x,t⟩ ht
    change t ∈ J at ht
    obtain ⟨y,rfl⟩ := (bij hf hb ht).2 x
    exact (travel hv y t (interval ht).1 (interval ht).2.1).trans (line y t ht).symm

/-- ana.pde.burgers.proof. Transport, the unique solution on the maximal
time strip, and failure on every longer strip in the finite-time case. -/
theorem burgers (hf : ContDiff ℝ 1 f) (hb : BddBelow (range (deriv f))) :
    let m := sInf (range (deriv f))
    (∀ I u D, Solution f I u D → ∀ y t, 0 ≤ t → Icc 0 t ⊆ I → u (phi f t y,t) = f y) ∧
    (∃ u D, Solution f (times m) u D ∧
      ∀ v E, Solution f (times m) v E → EqOn v u (strip (times m))) ∧
    (m < 0 → ∀ T, -1/m < T → ∀ u D, ¬ Solution f (Ico 0 T) u D) :=
  ⟨fun _ _ _ h => travel h, lifespan hf hb, fun hm _ ht _ _ => breakdown hf hm ht⟩

end Arche.Lessons.Pde.Burgers
