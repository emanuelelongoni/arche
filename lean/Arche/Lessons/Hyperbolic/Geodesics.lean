import Mathlib
import Arche.Lessons.Hyperbolic.Parallels
import Arche.Lessons.Hyperbolic.HalfPlane
open Arche.Lessons.Hyperbolic.Parallels
open UpperHalfPlane Set
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.Geodesics

open Arche.Lessons.Hyperbolic.HalfPlane

open intervalIntegral Real

lemma pieceBound {a b : ℝ} (hab : a ≤ b) (f v : ℝ → ℂ)
    (hp : ∀ t ∈ Icc a b, 0 < (f t).im)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (hv : ContinuousOn v (Icc a b)) :
    log (f b).im - log (f a).im ≤ (∫ t in a..b, ‖v t‖ / (f t).im) ∧
    ((∫ t in a..b, ‖v t‖ / (f t).im) = log (f b).im - log (f a).im →
      a < b → ∀ t ∈ Icc a b, (v t).re = 0 ∧ 0 ≤ (v t).im) := by
  have dy (t) (ht : t ∈ Icc a b) : HasDerivAt (fun s => (f s).im) (v t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have cy : ContinuousOn (fun s => (f s).im) (Icc a b) :=
    fun t ht => (dy t ht).continuousAt.continuousWithinAt
  have cn := hv.norm.div cy (fun t ht => (hp t ht).ne')
  have ci : ContinuousOn (fun s => (v s).im / (f s).im) (Icc a b) :=
    (Complex.continuous_im.comp_continuousOn hv).div cy (fun t ht => (hp t ht).ne')
  have cmp (t) (ht : t ∈ Icc a b) : (v t).im / (f t).im ≤ ‖v t‖ / (f t).im :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (hp t ht).le
  have ft : (∫ t in a..b, (v t).im / (f t).im) = log (f b).im - log (f a).im :=
    integral_eq_sub_of_hasDerivAt (f := fun t => log (f t).im)
      (by rw [uIcc_of_le hab]; exact fun t ht => (dy t ht).log (hp t ht).ne')
      (ci.intervalIntegrable_of_Icc hab)
  rw [← ft]
  refine ⟨integral_mono_on hab (ci.intervalIntegrable_of_Icc hab)
    (cn.intervalIntegrable_of_Icc hab) cmp, ?_⟩
  intro eq lt t ht
  have e : (v t).im = ‖v t‖ := by
    by_contra h
    have hs := (cmp t ht).lt_of_ne (fun he => h ((div_left_inj₀ (hp t ht).ne').mp he))
    exact (integral_lt_integral_of_continuousOn_of_le_of_exists_lt lt ci cn
      (fun s hs => cmp s (Ioc_subset_Icc_self hs)) ⟨t,ht,hs⟩).ne eq.symm
  refine ⟨?_, e.symm ▸ norm_nonneg _⟩
  have q := Complex.sq_norm (v t)
  rw [← e, Complex.normSq_apply] at q
  nlinarith [sq_nonneg (v t).re]

lemma lower {z w : ℍ} {l : ℝ} (h : Length z w l) : log w.im - log z.im ≤ l := by
  induction h with
  | piece hab f v hp hd hv => exact (pieceBound hab f v hp hd hv).1
  | join _ _ i j => linarith

def axis (p : ℝ) (hp : 0 < p) : ℍ := ⟨p * Complex.I, by simpa⟩

/-- geo.hyperbolic.geodesics.proof, step 1. The infimum is attained by t ↦ it. -/
theorem vertical {p q : ℝ} (hp : 0 < p) (h : p ≤ q) :
    Length (axis p hp) (axis q (hp.trans_le h)) (log (q/p)) ∧
    distance (axis p hp) (axis q (hp.trans_le h)) = log (q/p) := by
  have pos (t) (ht : t ∈ Icc p q) : 0 < ((t : ℂ) * Complex.I).im := by
    simpa using hp.trans_le ht.1
  have seg := Length.piece h (fun t => t * Complex.I) (fun _ => Complex.I) pos
    (by intro t _; simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I))
    continuousOn_const
  have ft : (∫ t in p..q, 1 / t) = log q - log p := by
    have nz (t) (ht : t ∈ Icc p q) := (hp.trans_le ht.1).ne'
    apply integral_eq_sub_of_hasDerivAt (f := log)
    · rw [uIcc_of_le h]
      exact fun t ht => (hasDerivAt_id' t).log (nz t ht)
    · exact (continuousOn_const.div continuousOn_id nz).intervalIntegrable_of_Icc h
  rw [log_div (hp.trans_le h).ne' hp.ne']
  have att : Length (axis p hp) (axis q (hp.trans_le h)) (log q - log p) := by
    rw [← ft]
    simpa [axis] using seg
  refine ⟨att, IsLeast.csInf_eq ⟨att, ?_⟩⟩
  intro l hl
  simpa [axis, UpperHalfPlane.im] using lower (show Length (axis p hp) (axis q (hp.trans_le h)) l from hl)

def radiusSq (z : ℍ) (c : ℝ) := (z.re-c)^2 + z.im^2

/-- geo.hyperbolic.geodesics.proof, step 2. A line is indexed by its centre
(some c) or the vertical through the first point (none). -/
theorem incidence {z w : ℍ} (h : z ≠ w) :
    ∃! c : Option ℝ, match c with
      | none => z.re = w.re
      | some x => radiusSq z x = radiusSq w x := by
  by_cases e : z.re = w.re
  · refine ⟨none, e, ?_⟩
    rintro (_|c) hc
    · rfl
    change radiusSq z c = radiusSq w c at hc
    unfold radiusSq at hc
    rw [e] at hc
    exfalso
    apply h
    apply UpperHalfPlane.ext
    apply Complex.ext e
    change z.im = w.im
    nlinarith [z.im_pos,w.im_pos]
  · have ne := sub_ne_zero.mpr e
    let x := (z.re^2+z.im^2-w.re^2-w.im^2)/(2*(z.re-w.re))
    have q : x*(2*(z.re-w.re)) = z.re^2+z.im^2-w.re^2-w.im^2 :=
      div_mul_cancel₀ _ (by positivity)
    refine ⟨some x, ?_, ?_⟩
    · change radiusSq z x = radiusSq w x
      unfold radiusSq
      linarith
    rintro (_|c) hc
    · exact (e hc).elim
    change radiusSq z c = radiusSq w c at hc
    unfold radiusSq at hc
    congr 1
    apply mul_right_cancel₀ ne
    linarith

lemma realZero (g : SL(2, ℝ)) (z : ℍ)
    (h : (g 0 0*z.re+g 0 1)*(g 1 0*z.re+g 1 1)+g 0 0*g 1 0*z.im^2 = 0) :
    (g • z).re = 0 := by
  change (↑(g • z) : ℂ).re = 0
  rw [coe_specialLinearGroup_apply,Complex.div_re]
  rw [← add_div]
  apply div_eq_zero_iff.mpr
  left
  simp
  linarith

lemma straighten (z w : ℍ) : ∃ g : SL(2, ℝ), (g • z).re = 0 ∧ (g • w).re = 0 := by
  by_cases e : z.re = w.re
  · let g : SL(2, ℝ) := ⟨!![1,-z.re;0,1],by simp⟩
    exact ⟨g,realZero _ _ (by simp [g]),realZero _ _ (by simp [g,e])⟩
  obtain ⟨_|c,hc,_⟩ := incidence (show z ≠ w from fun h => e (h ▸ rfl))
  · exact (e hc).elim
  change radiusSq z c = radiusSq w c at hc
  let r := √(radiusSq z c)
  have hr : 0 < radiusSq z c := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
  have er : r^2 = radiusSq z c := Real.sq_sqrt hr.le
  let s := √(2*r)
  have pr : 0 < r := Real.sqrt_pos.mpr hr
  have ps : 0 < s := by unfold s; positivity
  have es : s^2 = 2*r := Real.sq_sqrt (by positivity)
  let g : SL(2, ℝ) := ⟨!![1/s,-(c-r)/s;-1/s,(c+r)/s],by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linarith⟩
  have maps (u : ℍ) (hu : r^2 = radiusSq u c) : (g • u).re = 0 := by
    apply realZero
    change (1/s*u.re + -(c-r)/s)*(-1/s*u.re+(c+r)/s)+1/s*(-1/s)*u.im^2 = 0
    field_simp
    unfold radiusSq at hu
    linarith
  exact ⟨g,maps z er,maps w (er.trans hc)⟩

lemma flipAxis (z : ℍ) (h : z.re = 0) :
    let S : SL(2, ℝ) := ⟨!![0,-1;1,0],by simp⟩
    (S • z).re = 0 ∧ (S • z).im = z.im⁻¹ := by
  intro S
  constructor
  · apply realZero; simp [S,h]
  · change (↑(S • z) : ℂ).im = _
    rw [coe_specialLinearGroup_apply]
    simp [S,Complex.div_im,Complex.normSq_apply,h]
    have := z.im_pos
    field_simp

lemma ordered (z w : ℍ) : ∃ g : SL(2, ℝ),
    (g • z).re = 0 ∧ (g • w).re = 0 ∧ (g • z).im ≤ (g • w).im := by
  obtain ⟨g,a,b⟩ := straighten z w
  rcases le_total (g • z).im (g • w).im with h|h
  · exact ⟨g,a,b,h⟩
  let S : SL(2, ℝ) := ⟨!![0,-1;1,0],by simp⟩
  refine ⟨S*g,?_⟩
  rw [mul_smul,mul_smul]
  obtain ⟨u,v⟩ := flipAxis _ a
  obtain ⟨x,y⟩ := flipAxis _ b
  exact ⟨u,x, v.trans_le ((one_div _).symm.trans_le ((one_div_le_one_div_of_le (g • w).im_pos h |>.trans_eq
    (one_div _)).trans_eq y.symm))⟩

def rhs (z w : ℍ) := 1 + ‖(z : ℂ)-w‖^2 / (2*z.im*w.im)

lemma difference (g : SL(2, ℝ)) (z w : ℍ) :
    (↑(g • z) : ℂ) - ↑(g • w) = ((z : ℂ)-w)/(denom g z*denom g w) := by
  have formula (u : ℍ) : (↑(g • u) : ℂ) = num g u / denom g u :=
    coe_smul_of_det_pos (g := (g : GL (Fin 2) ℝ)) (by simp) _
  rw [formula,formula,div_sub_div _ _ (denom_ne_zero _ _) (denom_ne_zero _ _)]
  congr 1
  have det : (g 0 0 : ℂ)*g 1 1 - (g 0 1 : ℂ)*g 1 0 = 1 := by
    exact_mod_cast (show g 0 0*g 1 1-g 0 1*g 1 0 = 1 by simpa only [Matrix.det_fin_two] using g.property)
  change ((g 0 0 : ℂ)*z+g 0 1)*(g 1 0*w+g 1 1) -
    (g 1 0*z+g 1 1)*(g 0 0*w+g 0 1) = _
  linear_combination ((z : ℂ)-w)*det

lemma invariant (g : SL(2, ℝ)) (z w : ℍ) : rhs (g • z) (g • w) = rhs z w := by
  have height (u : ℍ) : (g • u).im = u.im / ‖denom g u‖^2 := by
    simpa [Complex.sq_norm] using! im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) u
  unfold rhs
  rw [difference,norm_div,norm_mul,height,height]
  have a := denom_ne_zero g z
  have b := denom_ne_zero g w
  field_simp

lemma onAxis (z : ℍ) (h : z.re = 0) : axis z.im z.im_pos = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [axis,h]

/-- geo.hyperbolic.geodesics.proof, steps 2 and 3. Attainment and the distance formula. -/
theorem formula (z w : ℍ) : Length z w (distance z w) ∧ 0 ≤ distance z w ∧
    cosh (distance z w) = rhs z w := by
  obtain ⟨g,a,b,h⟩ := ordered z w
  obtain ⟨e,d⟩ := (invariance g).1.2 z w
  rw [← d, ← e, ← invariant g z w]
  obtain ⟨att,eq⟩ := vertical (g • z).im_pos h
  rw [onAxis _ a,onAxis _ b] at att eq
  rw [eq]
  have p := (g • z).im_pos
  have q := (g • w).im_pos
  refine ⟨att,log_nonneg ((one_le_div p).mpr h),?_⟩
  rw [cosh_log (div_pos q p),inv_div]
  unfold rhs
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    coe_re,coe_im,a,b]
  field_simp
  ring

lemma sharp {z w : ℍ} {l : ℝ} (p : Length z w l) (e : l = log w.im - log z.im) :
    z.re = w.re ∧ z.im ≤ w.im := by
  induction p with
  | join p q i j =>
    have u := lower p
    have v := lower q
    obtain ⟨a,b⟩ := i (by linarith)
    obtain ⟨c,d⟩ := j (by linarith)
    exact ⟨a.trans c,b.trans d⟩
  | @piece a b hab f v hp hd hv =>
    rcases hab.eq_or_lt with rfl|lt
    · exact ⟨rfl,le_rfl⟩
    have vel := (pieceBound hab f v hp hd hv).2 e lt
    have re : (∫ _t in a..b, (0 : ℝ)) = (f b).re - (f a).re := by
      apply integral_eq_sub_of_hasDerivAt (f := fun t => (f t).re)
      · rw [uIcc_of_le hab]
        intro t ht
        rw [← (vel t ht).1]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
      · exact intervalIntegrable_const
    have pos : 0 ≤ ∫ t in a..b, ‖v t‖ / (f t).im :=
      integral_nonneg hab (fun t ht => div_nonneg (norm_nonneg _) (hp t ht).le)
    rw [e] at pos
    simp at re
    exact ⟨(sub_eq_zero.mp re.symm).symm,(log_le_log_iff (hp a (left_mem_Icc.mpr hab))
      (hp b (right_mem_Icc.mpr hab))).mp (sub_nonneg.mp pos)⟩

lemma upright {z w : ℍ} (a : z.re = 0) (b : w.re = 0) (h : z.im ≤ w.im) :
    distance z w = log w.im - log z.im := by
  have e := (vertical z.im_pos h).2
  rw [onAxis _ a,onAxis _ b,log_div w.im_pos.ne' z.im_pos.ne'] at e
  exact e

/-- geo.hyperbolic.geodesics.proof, step 4, with the segment expressed
in the ordered vertical coordinates constructed by ordered. -/
theorem between (z w u : ℍ) (g : SL(2, ℝ)) (a : (g • z).re = 0)
    (b : (g • w).re = 0) (h : (g • z).im ≤ (g • w).im) :
    distance z w = distance z u + distance u w ↔
      (g • u).re = 0 ∧ (g • z).im ≤ (g • u).im ∧ (g • u).im ≤ (g • w).im := by
  have d := (invariance g).1.2
  rw [← (d z w).2,← (d z u).2,← (d u w).2,upright a b h]
  constructor
  · intro e
    have p := (formula (g • z) (g • u)).1
    have q := (formula (g • u) (g • w)).1
    have i := lower p
    have j := lower q
    obtain ⟨r,s⟩ := sharp p (by linarith)
    exact ⟨r.symm.trans a,s,(sharp q (by linarith)).2⟩
  · rintro ⟨c,i,j⟩
    rw [upright a c i,upright c b j]
    ring

/-- geo.hyperbolic.geodesics.proof (a). Any excursion or reversal
detected at two ordered cuts of a path forces strict excess length. -/
theorem strictExcess (z w u v : ℍ) (g : SL(2, ℝ)) (a : (g • z).re = 0)
    (b : (g • w).re = 0) (h : (g • z).im ≤ (g • w).im)
    {l m n : ℝ} (p : Length z u l) (q : Length u v m) (r : Length v w n)
    (bad : ¬ ((g • u).re = 0 ∧ (g • v).re = 0 ∧ (g • z).im ≤ (g • u).im ∧
        (g • u).im ≤ (g • v).im ∧ (g • v).im ≤ (g • w).im)) :
    distance z w < l+m+n := by
  have d := (invariance g).1.2
  rw [← (d z w).2,upright a b h]
  replace p := ((d z u).1 l).mpr p
  replace q := ((d u v).1 m).mpr q
  replace r := ((d v w).1 n).mpr r
  have i := lower p
  have j := lower q
  have k := lower r
  by_contra! e
  obtain ⟨x,s⟩ := sharp p (by linarith)
  obtain ⟨y,t⟩ := sharp q (by linarith)
  exact bad ⟨x.symm.trans a,y.symm.trans (x.symm.trans a),s,t,(sharp r (by linarith)).2⟩

/-- A cut at any parameter value preserves the sum, including at a pause. -/
lemma splitPiece {a b s : ℝ} (hs : s ∈ Icc a b) (f v : ℝ → ℂ)
    (hp : ∀ t ∈ Icc a b, 0 < (f t).im)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (hv : ContinuousOn v (Icc a b)) :
    ∃ l r, Length ⟨f a,hp a ⟨le_rfl,hs.1.trans hs.2⟩⟩ ⟨f s,hp s hs⟩ l ∧
      Length ⟨f s,hp s hs⟩ ⟨f b,hp b ⟨hs.1.trans hs.2,le_rfl⟩⟩ r ∧
      l+r = ∫ t in a..b, ‖v t‖ / (f t).im := by
  have i : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have j : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have c := hv.norm.div (Complex.continuous_im.comp_continuousOn cf)
    (fun t ht => (hp t ht).ne')
  exact ⟨_,_,Length.piece hs.1 f v (fun t h => hp t (i h)) (fun t h => hd t (i h)) (hv.mono i),
    Length.piece hs.2 f v (fun t h => hp t (j h)) (fun t h => hd t (j h)) (hv.mono j),
    integral_add_adjacent_intervals ((c.mono i).intervalIntegrable_of_Icc hs.1)
      ((c.mono j).intervalIntegrable_of_Icc hs.2)⟩

/-- geo.hyperbolic.geodesics.proof, part (a). The vertical coordinate
used for betweenness parametrizes precisely the unique line. -/
theorem uniqueLine {z w : ℍ} (ne : z ≠ w) :
    ∃ g : SL(2, ℝ), (g • z).re = 0 ∧ (g • w).re = 0 ∧ (g • z).im ≤ (g • w).im ∧
      Line ((fun v : ℍ => g • v) ⁻¹' vert 0) ∧
      ∀ m, Line m → z ∈ m → w ∈ m → m = (fun v : ℍ => g • v) ⁻¹' vert 0 := by
  obtain ⟨g,a,b,h⟩ := ordered z w
  refine ⟨g,a,b,h,changeLine g _ (.inl ⟨0,rfl⟩),?_⟩
  intro m hm hz hw
  have n : g • z ≠ g • w := fun e => ne ((invariance g).1.1.1 e)
  have e : (fun v : ℍ => g⁻¹ • v) ⁻¹' m = vert 0 := by
    have i : g • z ∈ (fun v : ℍ => g⁻¹ • v) ⁻¹' m := by simpa
    have j : g • w ∈ (fun v : ℍ => g⁻¹ • v) ⁻¹' m := by simpa
    rcases changeLine g⁻¹ m hm with ⟨c,eq⟩|⟨c,r,_,eq⟩
    · rw [eq] at i ⊢
      change (g • z).re = c at i
      rw [i.symm,a]
    · rw [eq] at i j
      have u := incidence n
      have v : (some c : Option ℝ) = none :=
        u.unique (show radiusSq (g • z) c = radiusSq (g • w) c from
          (show sq (g • z) c = r^2 from i).trans
            (show sq (g • w) c = r^2 from j).symm) (a.trans b.symm)
      contradiction
  rw [← e]
  ext u; simp
