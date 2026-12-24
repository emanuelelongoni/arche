import Mathlib

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace Arche.Lessons.Asymptotics.VanDerCorput
noncomputable section

open intervalIntegral

def wave (p : ℝ → ℝ) (x : ℝ) := exp (↑(p x)*I)

@[simp] lemma unitWave (p : ℝ → ℝ) (x : ℝ) : ‖wave p x‖ = 1 := by
  simp [wave, norm_exp]

lemma signOn {a b μ : ℝ} {d : ℝ → ℝ} (hp : 0 < μ)
    (hc : ContinuousOn d (Icc a b)) (hd : ∀ x ∈ Icc a b, μ ≤ |d x|) :
    (∀ x ∈ Icc a b, μ ≤ d x) ∨ (∀ x ∈ Icc a b, d x ≤ -μ) := by
  by_contra! h
  obtain ⟨⟨x,hx,h⟩,y,hy,k⟩ := h
  have hn : d x ≤ -μ := by rcases le_abs.mp (hd x hx) with l|l <;> linarith
  have hm : μ ≤ d y := by rcases le_abs.mp (hd y hy) with l|l <;> linarith
  obtain ⟨z,hz,h0⟩ := isPreconnected_Icc.intermediate_value hx hy hc
    (show (0:ℝ) ∈ Icc (d x) (d y) from ⟨by linarith, by linarith⟩)
  simpa [h0, hp.not_ge] using hd z hz

lemma variation {a b : ℝ} (ab : a < b) {q v : ℝ → ℝ}
    (dq : ∀ x ∈ Icc a b, HasDerivWithinAt q (v x) (Icc a b) x)
    (cv : ContinuousOn v (Icc a b))
    (hm : MonotoneOn q (Icc a b) ∨ AntitoneOn q (Icc a b)) :
    (∫ x in a..b, |v x|) = |q b-q a| := by
  have dv (x) (hx : x ∈ Icc a b) :
      derivWithin q (Icc a b) x = v x :=
    (dq x hx).derivWithin (uniqueDiffOn_Icc ab x hx)
  have he : (∫ x in a..b, v x) = q b-q a := by
    apply integral_eq_sub_of_hasDerivAt_of_le ab.le
    · exact fun x hx => (dq x hx).continuousWithinAt
    · exact fun x hx => (dq x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    · exact cv.intervalIntegrable_of_Icc ab.le
  rcases hm with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (h (left_mem_Icc.mpr ab.le)
      (right_mem_Icc.mpr ab.le) ab.le)), ← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab.le]
    intro x hx
    exact abs_of_nonneg ((dv x hx) ▸ h.derivWithin_nonneg (x := x))
  · rw [abs_of_nonpos (sub_nonpos.mpr (h (left_mem_Icc.mpr ab.le)
      (right_mem_Icc.mpr ab.le) ab.le)), ← he, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab.le]
    intro x hx
    exact abs_of_nonpos ((dv x hx) ▸ h.derivWithin_nonpos (x := x))

/-- ana.asymptotics.van-der-corput.proof, step 1. Integrate by parts
against the reciprocal derivative and compute its variation. -/
theorem fast {a b μ : ℝ} (ab : a ≤ b) (hp : 0 < μ) {p d e : ℝ → ℝ}
    (dp : ∀ x ∈ Icc a b, HasDerivWithinAt p (d x) (Icc a b) x)
    (dd : ∀ x ∈ Icc a b, HasDerivWithinAt d (e x) (Icc a b) x)
    (ce : ContinuousOn e (Icc a b))
    (hd : ∀ x ∈ Icc a b, μ ≤ |d x|)
    (hm : MonotoneOn d (Icc a b) ∨ AntitoneOn d (Icc a b)) :
    ‖∫ x in a..b, wave p x‖ ≤ 3/μ := by
  rcases ab.eq_or_lt with rfl|lt
  · simp; positivity
  have cd : ContinuousOn d (Icc a b) := fun x hx => (dd x hx).continuousWithinAt
  have nz (x) (hx : x ∈ Icc a b) := abs_pos.mp (hp.trans_le (hd x hx))
  let q := fun x => (d x)⁻¹
  let v := fun x => -e x / d x^2
  have dq (x) (hx : x ∈ Icc a b) : HasDerivWithinAt q (v x) (Icc a b) x :=
    (dd x hx).inv (nz x hx)
  have cv : ContinuousOn v (Icc a b) := ce.neg.div (cd.pow 2)
    (fun x hx => pow_ne_zero _ (nz x hx))
  have hs := signOn hp cd hd
  have rev (x y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : d x ≤ d y) :
      q y ≤ q x := by
    rcases hs with s|s
    · exact (inv_le_inv₀ (hp.trans_le (s y hy)) (hp.trans_le (s x hx))).mpr h
    · exact (inv_le_inv_of_neg ((s y hy).trans_lt (neg_neg_of_pos hp))
        ((s x hx).trans_lt (neg_neg_of_pos hp))).mpr h
  have mq : MonotoneOn q (Icc a b) ∨ AntitoneOn q (Icc a b) := by
    rcases hm with h|h
    · exact Or.inr fun x hx y hy k => rev x y hx hy (h hx hy k)
    · exact Or.inl fun x hx y hy k => rev y x hy hx (h hx hy k)
  have bd (x) (hx : x ∈ Icc a b) : |q x| ≤ μ⁻¹ := by
    unfold q
    rw [abs_inv]
    exact (inv_le_inv₀ (hp.trans_le (hd x hx)) hp).mpr (hd x hx)
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have diff : |q b-q a| ≤ μ⁻¹ := by
    have qa := abs_le.mp (bd a ha)
    have qb := abs_le.mp (bd b hb)
    rcases hs with s|s
    · have h (x) (hx : x ∈ Icc a b) : 0 ≤ q x := inv_nonneg.mpr (hp.le.trans (s x hx))
      rw [abs_le]; constructor <;> linarith [h a ha, h b hb]
    · have h (x) (hx : x ∈ Icc a b) : q x ≤ 0 := inv_nonpos.mpr ((s x hx).trans (by linarith))
      rw [abs_le]; constructor <;> linarith [h a ha, h b hb]

  let w := fun x => wave p x * (↑(d x)*I)
  let u := fun x => (q x : ℂ) * (-I)
  let r := fun x => (v x : ℂ) * (-I)
  have dw (x) (hx : x ∈ Icc a b) : HasDerivWithinAt (wave p) (w x) (Icc a b) x :=
    ((dp x hx).ofReal_comp.mul_const I).cexp
  have du (x) (hx : x ∈ Icc a b) : HasDerivWithinAt u (r x) (Icc a b) x :=
    (dq x hx).ofReal_comp.mul_const (-I)
  have cw : ContinuousOn (wave p) (Icc a b) := fun x hx => (dw x hx).continuousWithinAt
  have iw : IntervalIntegrable w volume a b :=
    (cw.mul ((continuous_ofReal.comp_continuousOn cd).mul continuousOn_const)).intervalIntegrable_of_Icc ab
  have ir : IntervalIntegrable r volume a b :=
    ((continuous_ofReal.comp_continuousOn cv).mul continuousOn_const).intervalIntegrable_of_Icc ab
  have ib := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := u) (v := wave p) (by rwa [uIcc_of_le ab]) (by rwa [uIcc_of_le ab]) ir iw
  have eq : (∫ x in a..b, wave p x) = ∫ x in a..b, u x * w x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab]
    intro x hx
    have ne := ofReal_ne_zero.mpr (nz x hx)
    unfold u w q
    simp only [ofReal_inv]
    field_simp
    linear_combination wave p x * I_sq
  have rem := intervalIntegral.norm_integral_le_integral_norm
    (f := fun x => r x * wave p x) (μ := volume) ab
  simp only [r, norm_mul, norm_neg, norm_I, unitWave, mul_one, norm_real, Real.norm_eq_abs] at rem
  rw [variation lt dq cv mq] at rem
  rw [eq, ib]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [u, norm_mul, unitWave, norm_neg, norm_I, norm_real, Real.norm_eq_abs, mul_one]
  rw [div_eq_mul_inv]
  linarith [bd a ha, bd b hb]

lemma cut {a b : ℝ} (ab : a ≤ b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hm : MonotoneOn f (Icc a b)) (y : ℝ) :
    ∃ c ∈ Icc a b, (a < c → ∀ x ∈ Icc a c, f x ≤ y) ∧
      (c < b → ∀ x ∈ Icc c b, y ≤ f x) := by
  by_cases ha : y ≤ f a
  · exact ⟨a,left_mem_Icc.mpr ab, by simp, fun _ _ hx =>
      ha.trans (hm (left_mem_Icc.mpr ab) hx hx.1)⟩
  by_cases hb : f b ≤ y
  · exact ⟨b,right_mem_Icc.mpr ab, fun _ _ hx =>
      (hm hx (right_mem_Icc.mpr ab) hx.2).trans hb, by simp⟩
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc ab hc
    (show y ∈ Icc (f a) (f b) from ⟨le_of_not_ge ha,le_of_not_ge hb⟩)
  subst y
  exact ⟨c,hc,fun _ _ hx => hm ⟨hx.1,hx.2.trans hc.2⟩ hc hx.2,
    fun _ _ hx => hm hc ⟨hc.1.trans hx.1,hx.2⟩ hx.1⟩

/-- ana.asymptotics.van-der-corput.proof, step 2. Split at the two
thresholds of the increasing signed derivative. -/
theorem curved {a b μ : ℝ} (ab : a ≤ b) (hp : 0 < μ) {p d e : ℝ → ℝ}
    (dp : ∀ x ∈ Icc a b, HasDerivWithinAt p (d x) (Icc a b) x)
    (dd : ∀ x ∈ Icc a b, HasDerivWithinAt d (e x) (Icc a b) x)
    (ce : ContinuousOn e (Icc a b))
    (he : ∀ x ∈ Icc a b, μ ≤ |e x|) :
    ‖∫ x in a..b, wave p x‖ ≤ 8/Real.sqrt μ := by
  have cd : ContinuousOn d (Icc a b) := fun x hx => (dd x hx).continuousWithinAt
  have slope (x y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x < y) :
      ∃ z ∈ Icc a b, d y-d x = e z*(y-x) := by
    have sub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope d e h (cd.mono sub)
      fun t ht => (dd t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt ht.1) (ht.2.trans_le hy.2))
    exact ⟨z,sub (Ioo_subset_Icc_self hz), ((eq_div_iff (sub_pos.mpr h).ne').mp hz').symm⟩
  obtain ⟨f,cf,af,grow,md⟩ : ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
      (∀ x, |f x| = |d x|) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → μ*(y-x) ≤ f y-f x) ∧
      (MonotoneOn d (Icc a b) ∨ AntitoneOn d (Icc a b)) := by
    rcases signOn hp ce he with s|s
    · have h (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (k : x < y) :
          μ*(y-x) ≤ d y-d x := by
        obtain ⟨z,hz,hz'⟩ := slope x y hx hy k
        rw [hz']; exact mul_le_mul_of_nonneg_right (s z hz) (by linarith)
      refine ⟨d,cd,fun _ => rfl,h,Or.inl ?_⟩
      intro x hx y hy k
      rcases k.eq_or_lt with rfl|l
      · exact le_rfl
      nlinarith [h x hx y hy l]
    · have h (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (k : x < y) :
          μ*(y-x) ≤ -d y- -d x := by
        obtain ⟨z,hz,hz'⟩ := slope x y hx hy k
        nlinarith [mul_le_mul_of_nonneg_right (s z hz) (sub_nonneg.mpr k.le)]
      refine ⟨-d,cd.neg,fun _ => abs_neg _,h,Or.inr ?_⟩
      intro x hx y hy k
      rcases k.eq_or_lt with rfl|l
      · exact le_rfl
      nlinarith [h x hx y hy l]
  have mf : MonotoneOn f (Icc a b) := by
    intro x hx y hy k
    rcases k.eq_or_lt with rfl|l
    · exact le_rfl
    nlinarith [grow x hx y hy l]
  let δ := Real.sqrt (3*μ)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨l,hl,left,lo⟩ := cut ab cf mf (-δ)
  have sub := Icc_subset_Icc hl.1 (le_refl b)
  obtain ⟨r,hr,hi,right⟩ := cut hl.2 (cf.mono sub) (mf.mono sub) δ
  have side (x y) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b)
      (h : x < y → ∀ t ∈ Icc x y, δ ≤ |f t|) :
      ‖∫ t in x..y, wave p t‖ ≤ 3/δ := by
    rcases xy.eq_or_lt with rfl|k
    · simp; positivity
    have inc := Icc_subset_Icc ax yb
    apply fast xy pos (p := p) (d := d) (e := e)
      (fun t ht => (dp t (inc ht)).mono inc) (fun t ht => (dd t (inc ht)).mono inc)
      (ce.mono inc) _ (md.imp (fun m => m.mono inc) (fun m => m.mono inc))
    intro t ht
    rw [← af]
    exact h k t ht
  have L := side a l le_rfl hl.1 hl.2 fun k t ht =>
    le_abs.mpr (Or.inr (by linarith [left k t ht]))
  have R := side r b (sub hr).1 hr.2 le_rfl fun k t ht =>
    (right k t ht).trans (le_abs_self _)
  have M : ‖∫ t in l..r, wave p t‖ ≤ 2*δ/μ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
    simp only [unitWave, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [le_div_iff₀ hp]
    rcases hr.1.eq_or_lt with h|k
    · rw [h]; simp; positivity
    nlinarith [grow l hl r (sub hr) k, lo (k.trans_le hr.2) l (left_mem_Icc.mpr hl.2),
      hi k r (right_mem_Icc.mpr hr.1)]
  have cp : ContinuousOn p (Icc a b) := fun t ht => (dp t ht).continuousWithinAt
  have cw : ContinuousOn (wave p) (Icc a b) := by unfold wave; fun_prop
  have iw (x y) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) : IntervalIntegrable (wave p) volume x y :=
    (cw.mono (Icc_subset_Icc ax yb)).intervalIntegrable_of_Icc xy
  rw [← integral_add_adjacent_intervals (iw a l le_rfl hl.1 hl.2) (iw l b hl.1 hl.2 le_rfl),
    ← integral_add_adjacent_intervals (iw l r hl.1 hr.1 hr.2) (iw r b (sub hr).1 hr.2 le_rfl)]
  refine (norm_add_le _ _).trans ((add_le_add L ((norm_add_le _ _).trans (add_le_add M R))).trans ?_)
  unfold δ
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs := Real.sq_sqrt hp.le
  have sp := Real.sqrt_pos.mpr hp
  field_simp
  ring_nf
  rw [h3, hs]
  have low : 3/2 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  nlinarith [mul_le_mul_of_nonneg_left low hp.le]

/-- ana.asymptotics.van-der-corput.proof, step 3. Bound the primitive
on each initial interval and transfer the derivative to the amplitude. -/
theorem amplitude {a b μ : ℝ} (ab : a ≤ b) (hp : 0 < μ) {p d e : ℝ → ℝ}
    (dp : ∀ x ∈ Icc a b, HasDerivWithinAt p (d x) (Icc a b) x)
    (dd : ∀ x ∈ Icc a b, HasDerivWithinAt d (e x) (Icc a b) x)
    (ce : ContinuousOn e (Icc a b)) (he : ∀ x ∈ Icc a b, μ ≤ |e x|)
    {g v : ℝ → ℂ} (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (v x) (Icc a b) x)
    (cv : ContinuousOn v (Icc a b)) :
    ‖∫ x in a..b, g x * wave p x‖ ≤ 8/Real.sqrt μ * (‖g b‖ + ∫ x in a..b, ‖v x‖) := by
  let E := fun t => ∫ x in a..t, wave p x
  let C := 8/Real.sqrt μ
  have bound (t) (ht : t ∈ Icc a b) : ‖E t‖ ≤ C := by
    have inc := Icc_subset_Icc (le_refl a) ht.2
    exact curved ht.1 hp (d := d) (e := e) (fun x hx => (dp x (inc hx)).mono inc)
      (fun x hx => (dd x (inc hx)).mono inc) (ce.mono inc) (fun x hx => he x (inc hx))
  have cp : ContinuousOn p (Icc a b) := fun t ht => (dp t ht).continuousWithinAt
  have cw : ContinuousOn (wave p) (Icc a b) := by unfold wave; fun_prop
  have cg : ContinuousOn g (Icc a b) := fun x hx => (dg x hx).continuousWithinAt
  have cE : ContinuousOn E (uIcc a b) := continuousOn_primitive_interval
    (by rw [uIcc_of_le ab]; exact cw.integrableOn_Icc)
  have dE (x) (hx : x ∈ Ioo a b) : HasDerivAt E (wave p x) x := by
    have inc := Icc_subset_Icc (le_refl a) hx.2.le
    exact integral_hasDerivAt_right ((cw.mono inc).intervalIntegrable_of_Icc hx.1.le)
      ((cw.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (cw.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have ib := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := g) (v := E) (u' := v) (v' := wave p) (by rwa [uIcc_of_le ab]) cE
    (by rw [min_eq_left ab,max_eq_right ab]; exact fun x hx =>
      (dg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (by rwa [min_eq_left ab,max_eq_right ab])
    (cv.intervalIntegrable_of_Icc ab) (cw.intervalIntegrable_of_Icc ab)
  rw [uIcc_of_le ab] at cE
  have rem : ‖∫ x in a..b, v x * E x‖ ≤ (∫ x in a..b, ‖v x‖) * C := by
    refine (intervalIntegral.norm_integral_le_integral_norm ab).trans ?_
    rw [← intervalIntegral.integral_mul_const]
    apply integral_mono_on ab ((cv.mul cE).norm.intervalIntegrable_of_Icc ab)
      ((cv.norm.mul continuousOn_const).intervalIntegrable_of_Icc ab)
    intro x hx
    change ‖v x * E x‖ ≤ ‖v x‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound x hx) (norm_nonneg _)
  rw [ib, show E a = 0 by simp [E], mul_zero, sub_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, mul_comm (8/Real.sqrt μ), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound b (right_mem_Icc.mpr ab)) (norm_nonneg _)) rem

/-- ana.asymptotics.van-der-corput.proof. Parts (a), (b) and (c), with
continuous derivatives on the closed interval represented explicitly. -/
theorem vanDerCorput {a b μ : ℝ} (ab : a ≤ b) (hp : 0 < μ) {p d e : ℝ → ℝ}
    (dp : ∀ x ∈ Icc a b, HasDerivWithinAt p (d x) (Icc a b) x)
    (dd : ∀ x ∈ Icc a b, HasDerivWithinAt d (e x) (Icc a b) x)
    (ce : ContinuousOn e (Icc a b)) :
    ((∀ x ∈ Icc a b, μ ≤ |d x|) → (MonotoneOn d (Icc a b) ∨ AntitoneOn d (Icc a b)) →
      ‖∫ x in a..b, wave p x‖ ≤ 3/μ) ∧
    ((∀ x ∈ Icc a b, μ ≤ |e x|) → ‖∫ x in a..b, wave p x‖ ≤ 8/Real.sqrt μ) ∧
    ((∀ x ∈ Icc a b, μ ≤ |e x|) → ∀ g v : ℝ → ℂ,
      (∀ x ∈ Icc a b, HasDerivWithinAt g (v x) (Icc a b) x) → ContinuousOn v (Icc a b) →
      ‖∫ x in a..b, g x * wave p x‖ ≤ 8/Real.sqrt μ * (‖g b‖ + ∫ x in a..b, ‖v x‖)) :=
  ⟨fast ab hp dp dd ce, curved ab hp dp dd ce, fun he _ _ => amplitude ab hp dp dd ce he⟩

end
end Arche.Lessons.Asymptotics.VanDerCorput

