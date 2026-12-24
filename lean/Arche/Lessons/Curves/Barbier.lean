import Mathlib
import Arche.Lessons.Curves.Crofton

namespace Arche.Lessons.Curves.Barbier
open Set MeasureTheory Real Crofton
open scoped ENNReal Topology
noncomputable section

def line (θ p t : ℝ) : ℂ := ⟨p*cos θ - t*sin θ,p*sin θ + t*cos θ⟩
def along (θ : ℝ) (z : ℂ) := z.im*cos θ - z.re*sin θ

lemma coords (θ p t : ℝ) :
    proj θ (line θ p t) = p ∧ along θ (line θ p t) = t := by
  simp only [proj,line,along]
  constructor
  · linear_combination p * sin_sq_add_cos_sq θ
  · linear_combination t * sin_sq_add_cos_sq θ

lemma back (θ : ℝ) (z : ℂ) : line θ (proj θ z) (along θ z) = z := by
  apply Complex.ext <;> simp only [line,proj,along]
  · linear_combination z.re * sin_sq_add_cos_sq θ
  · linear_combination z.im * sin_sq_add_cos_sq θ

lemma cline (θ p : ℝ) : Continuous (line θ p) := by
  have e : line θ p = fun t => (↑(p*cos θ - t*sin θ) : ℂ) + ↑(p*sin θ + t*cos θ)*Complex.I := by
    funext t; apply Complex.ext <;> simp only [line,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  rw [e]; fun_prop

variable {K : Set ℂ} {θ p : ℝ}

lemma middle (hk : Convex ℝ K) {c x y : ℝ}
    (hc : line θ p c ∈ interior K) (hy : line θ p y ∈ K)
    (hx : x ∈ openSegment ℝ c y) : line θ p x ∈ interior K := by
  apply hk.openSegment_interior_self_subset_interior hc hy
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  refine ⟨a,b,ha,hb,hab,?_⟩
  apply Complex.ext <;> simp [line,Complex.real_smul]
  · linear_combination p*cos θ*hab
  · linear_combination p*sin θ*hab

lemma spread {t : ℝ} (ht : line θ p t ∈ interior K) :
    (∃ x < t, line θ p x ∈ K) ∧ (∃ y > t, line θ p y ∈ K) := by
  have hn := (cline θ p).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨a,b,⟨ha,hb⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨x,hx,hxt⟩ := exists_between ha
  obtain ⟨y,hy,hyt⟩ := exists_between hb
  exact ⟨⟨x,hxt,h ⟨hx,hxt.trans hb⟩⟩,⟨y,hy,h ⟨ha.trans hy,hyt⟩⟩⟩

def lo (K : Set ℂ) (θ : ℝ) := sInf (proj θ '' K)
def hi (K : Set ℂ) (θ : ℝ) := sSup (proj θ '' K)

lemma cp (θ : ℝ) : Continuous (proj θ) := by unfold proj; fun_prop

lemma crossing (hk : IsCompact K) (hv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hp : p ∈ Ioo (lo K θ) (hi K θ)) : ∃ t, line θ p t ∈ interior K := by
  have ne := (hn.mono interior_subset).image (proj θ)
  have hc := hk.image (cp θ)
  obtain ⟨x,hx,h1⟩ := hc.sInf_mem ne
  obtain ⟨y,hy,h2⟩ := hc.sSup_mem ne
  have dense : K ⊆ closure (interior K) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff.mp (dense hx) _ (isOpen_lt (cp θ) (continuous_const (y := p)))
    (show proj θ x < p by rw [h1]; exact hp.1)
  obtain ⟨v,hv',hv''⟩ := mem_closure_iff.mp (dense hy) _ (isOpen_lt (continuous_const (y := p)) (cp θ))
    (show p < proj θ y by rw [h2]; exact hp.2)
  obtain ⟨z,hz,hz'⟩ := hv.interior.isPreconnected.intermediate_value hu' hv''
    (cp θ).continuousOn (show p ∈ Icc (proj θ u) (proj θ v) from
      ⟨le_of_lt hu,le_of_lt hv'⟩)
  exact ⟨along θ z,by rw [← hz',back]; exact hz⟩

/-- geo.curves.barbier.proof, step 1. Interior slices have two frontier points. -/
theorem two (hk : IsCompact K) (hv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hp : p ∈ Ioo (lo K θ) (hi K θ)) :
    {z ∈ frontier K | proj θ z = p}.encard = 2 := by
  obtain ⟨c,hc⟩ := crossing hk hv hn hp
  let S := line θ p ⁻¹' K
  have hs : IsCompact S := by
    have e : S = along θ '' (K ∩ proj θ ⁻¹' {p}) := by
      ext t
      constructor
      · intro ht
        exact ⟨line θ p t,⟨ht,(coords θ p t).1⟩,(coords θ p t).2⟩
      rintro ⟨z,⟨hz,he⟩,rfl⟩
      change proj θ z = p at he
      change line θ p (along θ z) ∈ K
      rw [← he,back]
      exact hz
    rw [e]
    exact (hk.inter_right (isClosed_singleton.preimage (cp θ))).image
      (by unfold along; fun_prop)
  have ne : S.Nonempty := ⟨c,interior_subset (s := K) hc⟩
  let l := sInf S
  let r := sSup S
  have hl : line θ p l ∈ K := hs.sInf_mem ne
  have hr : line θ p r ∈ K := hs.sSup_mem ne
  have low (x) (hx : line θ p x ∈ K) : l ≤ x := csInf_le hs.bddBelow hx
  have high (x) (hx : line θ p x ∈ K) : x ≤ r := le_csSup hs.bddAbove hx
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := spread hc
  have lc := (low x hx').trans_lt hx
  have cr := hy.trans_le (high y hy')
  rw [frontier,hk.isClosed.closure_eq,encard_eq_two]
  refine ⟨line θ p l,line θ p r,?_,?_⟩
  · intro h
    have e := congrArg (along θ) h
    rw [(coords θ p l).2,(coords θ p r).2] at e
    exact (lc.trans cr).ne e
  ext z
  constructor
  · rintro ⟨⟨hz,hout⟩,he⟩
    have e : line θ p (along θ z) = z := by rw [← he,back]
    rw [← e] at hz hout ⊢
    rcases (low _ hz).eq_or_lt with h|h
    · exact Or.inl (congrArg (line θ p) h.symm)
    rcases (high _ hz).eq_or_lt with h'|h'
    · exact Or.inr (congrArg (line θ p) h')
    exfalso
    apply hout
    rcases lt_trichotomy (along θ z) c with ht|ht|ht
    · exact middle hv hc hl (by rw [openSegment_symm,openSegment_eq_Ioo lc]; exact ⟨h,ht⟩)
    · rw [ht]; exact hc
    exact middle hv hc hr (by rw [openSegment_eq_Ioo cr]; exact ⟨ht,h'⟩)
  rintro (rfl|hz)
  · refine ⟨⟨hl,fun h => ?_⟩,(coords θ p l).1⟩
    obtain ⟨t,ht,ht'⟩ := (spread h).1
    exact ht.not_ge (low t ht')
  rw [mem_singleton_iff.mp hz]
  refine ⟨⟨hr,fun h => ?_⟩,(coords θ p r).1⟩
  obtain ⟨t,ht,ht'⟩ := (spread h).2
  exact ht.not_ge (high t ht')

-- Length is recorded by summing the speed integrals of the pieces.
inductive Pieces (γ : ℝ → ℂ) : ℝ → ℝ → ℝ → Prop
  | single {a b : ℝ} (hab : a < b) (V : ℝ → ℂ) (hc : ContinuousOn γ (Icc a b))
      (hv : ContinuousOn V (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (V t) t) :
      Pieces γ a b (∫ t in a..b, ‖V t‖)
  | join {a b d l r : ℝ} : Pieces γ a b l → Pieces γ b d r → Pieces γ a d (l+r)

def shadow (γ : ℝ → ℂ) (a b θ : ℝ) :=
  ∫⁻ p, {t ∈ Ico a b | proj θ (γ t) = p}.encard.toENNReal

variable {γ : ℝ → ℂ} {a b L : ℝ}

set_option maxHeartbeats 600000 in
lemma piecewise (h : Pieces γ a b L) :
    a < b ∧ ContinuousOn γ (Icc a b) ∧ 0 ≤ L ∧ Measurable (shadow γ a b) ∧
    (∫⁻ θ in Icc 0 π, shadow γ a b θ) = ENNReal.ofReal (2*L) := by
  induction h with
  | @single a b hab V hc hv hd =>
    have e : shadow γ a b = fun θ => ∫⁻ p, hits γ a b θ p := by
      funext θ
      unfold shadow
      apply lintegral_congr_ae
      filter_upwards [volume.ae_ne (proj θ (γ b))] with p hp
      have he : {t ∈ Ico a b | proj θ (γ t) = p} = {t ∈ Icc a b | (proj θ ∘ γ) t = p} := by
        ext t; simp; grind
      unfold hits Crofton.multiplicity
      rw [he]
    rw [e]
    exact ⟨hab,hc,intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _),
      (joint hab γ hc).lintegral_prod_right,crofton hab γ V hc hv hd⟩
  | @join a b d l r _ _ il ir =>
    obtain ⟨hab,hc,hl,ml,el⟩ := il
    obtain ⟨hbd,hd,hr,mr,er⟩ := ir
    have e : shadow γ a d = fun θ => shadow γ a b θ + shadow γ b d θ := by
      funext θ
      unfold shadow
      have hm : Measurable (fun p => {t ∈ Ico a b | proj θ (γ t) = p}.encard.toENNReal) := by
        have eq : (fun p => {t ∈ Ico a b | proj θ (γ t) = p}.encard.toENNReal) =
            fun p => ⨆ n, count (proj θ ∘ γ) n a b (Ico a b) p := by
          funext p
          rw [← recover hab {t ∈ Ico a b | proj θ (γ t) = p}
            (fun x hx => Ico_subset_Icc_self hx.1),ENat.toENNReal_iSup]
          rfl
        rw [eq]
        apply Measurable.iSup
        intro n
        have h1 := jointCells γ n a b (Ico a b) isLocallyClosed_Ico (hc.mono Ico_subset_Icc_self)
        have h2 : Measurable (fun p : ℝ => (θ,p)) := measurable_const.prodMk measurable_id
        have h3 := h1.comp h2
        simp only [Function.comp_def] at h3
        exact h3
      rw [← lintegral_add_left hm]
      apply lintegral_congr
      intro p
      rw [split _ b, ENat.toENNReal_add]
      congr 3 <;> ext <;> simp <;> grind
    rw [e,lintegral_add_left ml,el,er,mul_add,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ⟨hab.trans hbd,by rw [← Icc_union_Icc_eq_Icc hab.le hbd.le]; exact hc.union_of_isClosed hd isClosed_Icc isClosed_Icc,add_nonneg hl hr,ml.add mr,rfl⟩


def width (K : Set ℂ) (θ : ℝ) := hi K θ - lo K θ

lemma sectionIntegral (hk : IsCompact K) (hv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hiγ : InjOn γ (Ico a b)) (he : γ '' Ico a b = frontier K) (θ : ℝ) :
    shadow γ a b θ = 2 * ENNReal.ofReal (width K θ) := by
  unfold shadow width
  rw [← volume_Ioo,← lintegral_indicator_const measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (lo K θ),volume.ae_ne (hi K θ)] with p hl hr
  let S := {t ∈ Ico a b | proj θ (γ t) = p}
  have eq : γ '' S = {z ∈ frontier K | proj θ z = p} := by
    rw [← he]
    ext z
    constructor
    · rintro ⟨t,⟨ht,hp⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,hp⟩
    rintro ⟨⟨t,ht,rfl⟩,hp⟩
    exact ⟨t,⟨ht,hp⟩,rfl⟩
  have inj : InjOn γ S := hiγ.mono (fun _ hx => hx.1)
  change S.encard.toENNReal = _
  rw [← inj.encard_image,eq]
  by_cases h : p ∈ Ioo (lo K θ) (hi K θ)
  · rw [indicator_of_mem h,two hk hv hn h]
    norm_num
  have em : {z ∈ frontier K | proj θ z = p} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz,rfl⟩
    have mem : proj θ z ∈ proj θ '' K := ⟨z,frontier_subset_iff_isClosed.mpr hk.isClosed hz,rfl⟩
    have c := hk.image (cp θ)
    exact h ⟨lt_of_le_of_ne (csInf_le c.bddBelow mem) hl.symm,
      lt_of_le_of_ne (le_csSup c.bddAbove mem) hr⟩
  rw [indicator_of_notMem h,em]
  simp

/-- geo.curves.barbier.proof. The width integral and the constant width corollary. -/
theorem barbier (hk : IsCompact K) (hv : Convex ℝ K) (hn : (interior K).Nonempty)
    (h : Pieces γ a b L) (hiγ : InjOn γ (Ico a b)) (he : γ '' Icc a b = frontier K)
    (closed : γ b = γ a) :
    ENNReal.ofReal L = (∫⁻ θ in Icc 0 π, ENNReal.ofReal (width K θ)) ∧
    ∀ w : ℝ, (∀ θ ∈ Icc 0 π, width K θ = w) → L = π*w := by
  obtain ⟨hab,_,hl,_,eq⟩ := piecewise h
  have e : γ '' Ico a b = frontier K := by
    rw [← he]
    apply Subset.antisymm (image_mono Ico_subset_Icc_self)
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.2.eq_or_lt with rfl|ht'
    · exact ⟨a,⟨le_rfl,hab⟩,closed.symm⟩
    exact ⟨t,⟨ht.1,ht'⟩,rfl⟩
  rw [funext (sectionIntegral hk hv hn hiγ e),lintegral_const_mul' _ _ (by norm_num),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at eq
  have result := (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp eq.symm
  refine ⟨result,fun w hw => ?_⟩
  have hw0 : 0 ≤ w := by
    rw [← hw 0 ⟨le_rfl,pi_pos.le⟩]
    have c := hk.image (cp 0)
    exact sub_nonneg.mpr (csInf_le_csSup ((hn.mono interior_subset).image _) c.bddBelow c.bddAbove)
  have ew : (∫⁻ θ in Icc 0 π, ENNReal.ofReal (width K θ)) =
      ∫⁻ _θ in Icc 0 π, ENNReal.ofReal w :=
    setLIntegral_congr_fun measurableSet_Icc (fun θ ht => congrArg ENNReal.ofReal (hw θ ht))
  rw [ew,setLIntegral_const,volume_Icc,sub_zero,mul_comm,← ENNReal.ofReal_mul pi_pos.le] at result
  exact (ENNReal.ofReal_eq_ofReal_iff hl (mul_nonneg pi_pos.le hw0)).mp result


-- The three circular arcs in the Reuleaux example.
open Metric
def u (t : ℝ) := Complex.exp (t * Complex.I)
def arc (a : ℂ) (w α t : ℝ) := a + w * u (α+t)
def tri (w : ℝ) (a b c : ℂ) := closedBall a w ∩ closedBall b w ∩ closedBall c w

lemma uNorm (t : ℝ) : ‖u t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma uRe (t : ℝ) : (u t).re = cos t := by simp [u,Complex.exp_mul_I,← Complex.ofReal_cos]
lemma uIm (t : ℝ) : (u t).im = sin t := by simp [u,Complex.exp_mul_I,← Complex.ofReal_sin]
lemma uAdd (x y : ℝ) : u (x+y) = u x * u y := by simp [u,add_mul,Complex.exp_add]
lemma chord (s t : ℝ) : ‖u s-u t‖^2 = 2-2*cos (s-t) := by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    uNorm,uNorm,Complex.mul_re,Complex.conj_re,Complex.conj_im,uRe,uRe,uIm,uIm,cos_sub]
  ring

variable {w : ℝ}
lemma radius (a : ℂ) (hw : 0 < w) (α t : ℝ) : dist (arc a w α t) a = w := by
  rw [dist_eq_norm,arc,add_sub_cancel_left,norm_mul,uNorm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hw,mul_one]

lemma near (a : ℂ) (hw : 0 < w) (α s t : ℝ) (h : |s-t| ≤ π) :
    arc a w α s ∈ closedBall (arc a w α t) w ↔ |s-t| ≤ π/3 := by
  rw [mem_closedBall,dist_eq_norm,arc,arc,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
  have e := chord (α+s) (α+t)
  rw [add_sub_add_left_eq_sub,← cos_abs] at e
  have cmp := strictAntiOn_cos.le_iff_ge (show π/3 ∈ Icc 0 π by
    constructor <;> linarith [pi_pos]) (show |s-t| ∈ Icc 0 π from ⟨abs_nonneg _,h⟩)
  rw [← cmp,cos_pi_div_three]
  rw [show w * ‖u (α+s) - u (α+t)‖ ≤ w ↔ ‖u (α+s) - u (α+t)‖ ≤ 1 by
    constructor <;> intro H <;> nlinarith]
  constructor <;> intro hh <;> nlinarith [norm_nonneg (u (α+s)-u (α+t))]

lemma arcSet (a : ℂ) (hw : 0 < w) (α : ℝ) :
    sphere a w ∩ closedBall (arc a w α 0) w ∩ closedBall (arc a w α (π/3)) w =
      arc a w α '' Icc 0 (π/3) := by
  ext z
  constructor
  · rintro ⟨⟨hz,hb⟩,hc⟩
    rw [mem_sphere,dist_eq_norm] at hz
    let r := (z-a) / (w*u α)
    have hr : ‖r‖ = 1 := by
      simp [r,uNorm,hz,abs_of_pos hw,hw.ne']
    have er : u r.arg = r := by
      simpa only [hr,Complex.ofReal_one,one_mul,u] using Complex.norm_mul_exp_arg_mul_I r
    have e : arc a w α r.arg = z := by
      rw [arc,uAdd,er,← mul_assoc]
      have hne : (w:ℂ)*u α ≠ 0 := mul_ne_zero (by exact_mod_cast hw.ne') (Complex.exp_ne_zero _)
      unfold r
      rw [mul_div_cancel₀ _ hne]
      ring
    rw [← e] at hb hc
    have h := (near a hw α r.arg 0 (by rw [sub_zero,abs_le]; exact
      ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩)).mp hb
    rw [sub_zero,abs_le] at h
    have h' := (near a hw α r.arg (π/3) (by rw [abs_le]; constructor <;> linarith [pi_pos])).mp hc
    exact ⟨r.arg,⟨by linarith [(abs_le.mp h').1],h.2⟩,e⟩
  rintro ⟨t,⟨h0,h1⟩,rfl⟩
  exact ⟨⟨radius a hw α t,(near a hw α t 0 (by rw [abs_le]; constructor <;> linarith)).mpr
    (by rw [abs_le]; constructor <;> linarith)⟩,
    (near a hw α t (π/3) (by rw [abs_le]; constructor <;> linarith)).mpr
    (by rw [abs_le]; constructor <;> linarith)⟩

lemma arcLength (a : ℂ) (hw : 0 < w) (α : ℝ) :
    Pieces (arc a w α) 0 (π/3) (π/3*w) := by
  let V := fun t => (w:ℂ)*(u (α+t)*Complex.I)
  have d (t : ℝ) : HasDerivAt (arc a w α) (V t) t := by
    have h := (((((hasDerivAt_id' t).const_add α).ofReal_comp.mul_const Complex.I).cexp).const_mul
      (w:ℂ)).const_add a
    simp only [Complex.ofReal_one,one_mul] at h
    exact h
  have v (t) : ‖V t‖ = w := by simp [V,uNorm,abs_of_pos hw]
  have e : (∫ t in (0:ℝ)..π/3, ‖V t‖) = π/3*w := by simp [v]
  rw [← e]
  exact Pieces.single (by positivity) V (fun t _ => (d t).continuousAt.continuousWithinAt)
    (by unfold V u; fun_prop) (fun t _ => d t)


lemma endpoints (w : ℝ) :
    arc 0 w 0 0 = w ∧ arc 0 w 0 (π/3) = w*u (π/3) ∧
    arc w w (2*π/3) 0 = w*u (π/3) ∧ arc w w (2*π/3) (π/3) = 0 ∧
    arc (w*u (π/3)) w (4*π/3) 0 = 0 ∧ arc (w*u (π/3)) w (4*π/3) (π/3) = w := by
  have neg (t) : u (t+π) = -u t := by rw [uAdd]; simp [u,Complex.exp_pi_mul_I]
  have reflection : u (2*π/3) = u (π/3)-1 := by
    apply Complex.ext <;> rw [show 2*π/3 = π-π/3 by ring] <;> simp [uRe,uIm,cos_pi_div_three]; ring
  simp only [arc,zero_add,add_zero,show 2*π/3+π/3 = π by ring,
    show π/3+π+π/3 = 2*π/3+π by ring, show 4*π/3 = π/3+π by ring,
    neg,reflection,show u 0 = 1 by simp [u],show u π = -1 from Complex.exp_pi_mul_I]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring

lemma arcFace {a b c : ℂ} {α : ℝ} (hw : 0 < w)
    (hb : arc a w α 0 = b) (hc : arc a w α (π/3) = c) :
    sphere a w ∩ closedBall b w ∩ closedBall c w = arc a w α '' Icc 0 (π/3) := by
  rw [← hb,← hc,arcSet a hw]

/-- geo.curves.barbier.proof, Reuleaux example. The frontier consists of the
three circular arcs of angle π/3, whose lengths sum to πw. -/
theorem reuleaux (hw : 0 < w) :
    let a : ℂ := 0
    let b : ℂ := w
    let c := w*u (π/3)
    dist b a = w ∧ dist c b = w ∧ dist a c = w ∧
    frontier (tri w a b c) = (arc a w 0 '' Icc 0 (π/3) ∪
      arc b w (2*π/3) '' Icc 0 (π/3) ∪ arc c w (4*π/3) '' Icc 0 (π/3)) ∧
    Pieces (arc a w 0) 0 (π/3) (π/3*w) ∧
    Pieces (arc b w (2*π/3)) 0 (π/3) (π/3*w) ∧
    Pieces (arc c w (4*π/3)) 0 (π/3) (π/3*w) ∧
    π/3*w + π/3*w + π/3*w = π*w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := endpoints w
  refine ⟨by rw [← h1]; exact radius _ hw _ _,by rw [← h3]; exact radius _ hw _ _,
    by rw [← h5]; exact radius _ hw _ _,?_,arcLength _ hw _,arcLength _ hw _,
    arcLength _ hw _,by ring⟩
  rw [← arcFace hw h1 h2,← arcFace hw h3 h4,← arcFace hw h5 h6]
  have cl : IsClosed (tri w 0 w (w*u (π/3))) :=
    (isClosed_closedBall.inter isClosed_closedBall).inter isClosed_closedBall
  rw [frontier,cl.closure_eq,tri,interior_inter,interior_inter,
    interior_closedBall' ,interior_closedBall',interior_closedBall']
  ext z
  simp only [mem_sdiff,mem_inter_iff,mem_union,mem_closedBall,mem_ball,mem_sphere]
  grind


lemma projected (θ : ℝ) (a : ℂ) (w : ℝ) :
    proj θ (a + w*u θ) = proj θ a + w := by
  simp only [proj,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,uRe,uIm]
  linear_combination w * sin_sq_add_cos_sq θ

lemma boundProj (θ : ℝ) {a z : ℂ} (h : z ∈ closedBall a w) :
    |proj θ z - proj θ a| ≤ w := by
  rw [mem_closedBall,dist_eq_norm] at h
  rw [show proj θ z - proj θ a = proj θ (z-a) by simp [proj]; ring,
    polar,abs_mul,abs_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans h

lemma sector {a b c : ℂ} {α : ℝ} (hw : 0 < w)
    (hb : arc a w α 0 = b) (hc : arc a w α (π/3) = c)
    (hθ : θ ∈ Icc α (α+π/3)) :
    ∃ q, q ∈ proj θ '' tri w a b c ∧ q+w ∈ proj θ '' tri w a b c ∧
      ∀ y ∈ proj θ '' tri w a b c, q ≤ y ∧ y ≤ q+w := by
  have ha : a ∈ tri w a b c := by
    refine ⟨⟨mem_closedBall_self hw.le,?_⟩,?_⟩
    · rw [← hb,mem_closedBall,dist_comm,radius a hw]
    rw [← hc,mem_closedBall,dist_comm,radius a hw]
  refine ⟨proj θ a,⟨a,ha,rfl⟩,?_,?_⟩
  · have h : arc a w α (θ-α) ∈ sphere a w ∩ closedBall b w ∩ closedBall c w := by
      rw [arcFace hw hb hc]
      exact ⟨θ-α,⟨by linarith [hθ.1],by linarith [hθ.2]⟩,rfl⟩
    refine ⟨_,⟨⟨sphere_subset_closedBall h.1.1,h.1.2⟩,h.2⟩,?_⟩
    rw [arc,add_sub_cancel,projected]
  rintro _ ⟨z,⟨⟨za,zb⟩,zc⟩,rfl⟩
  refine ⟨?_,by linarith [(abs_le.mp (boundProj θ za)).2]⟩
  have h1 := (abs_le.mp (boundProj α zb)).1
  have h2 := (abs_le.mp (boundProj (α+π/3) zc)).1
  rw [← hb,arc,add_zero,projected] at h1
  rw [← hc,arc,projected] at h2
  have h3 := sin_nonneg_of_nonneg_of_le_pi (x := α+π/3-θ)
    (by linarith [hθ.2]) (by linarith [hθ.1,pi_pos])
  have h4 := sin_nonneg_of_nonneg_of_le_pi (x := θ-α)
    (by linarith [hθ.1]) (by linarith [hθ.2,pi_pos])
  have ident (x : ℂ) : sin (π/3)*proj θ x =
      sin (α+π/3-θ)*proj α x + sin (θ-α)*proj (α+π/3) x := by
    simp only [proj,sin_sub,sin_add,cos_add]
    linear_combination -sin (π/3)*(x.re*cos θ+x.im*sin θ) * sin_sq_add_cos_sq α
  apply le_of_mul_le_mul_left _ (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos] : π/3 < π))
  rw [ident,ident]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) h3)
    (mul_le_mul_of_nonneg_left (by linarith) h4)

/-- geo.curves.barbier.proof. The example has width w in each unoriented direction. -/
theorem constantWidth (hw : 0 < w) (hθ : θ ∈ Icc 0 π) :
    width (tri w 0 w (w*u (π/3))) θ = w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := endpoints w
  let S := tri w 0 w (w*u (π/3))
  suffices ∃ q, q ∈ proj θ '' S ∧ q+w ∈ proj θ '' S ∧
      ∀ y ∈ proj θ '' S, q ≤ y ∧ y ≤ q+w by
    obtain ⟨q,hq,hr,he⟩ := this
    have low : IsLeast (proj θ '' S) q := ⟨hq,fun y hy => (he y hy).1⟩
    have high : IsGreatest (proj θ '' S) (q+w) := ⟨hr,fun y hy => (he y hy).2⟩
    change sSup (proj θ '' S) - sInf (proj θ '' S) = w
    rw [high.csSup_eq,low.csInf_eq]; ring
  rcases le_or_gt θ (π/3) with h|h
  · exact sector hw h1 h2 ⟨hθ.1,by simpa⟩
  rcases le_or_gt (2*π/3) θ with g|g
  · have e : S = tri w w (w*u (π/3)) 0 := by unfold S tri; grind
    rw [e]
    exact sector hw h3 h4 ⟨g,by linarith [hθ.2]⟩
  have e : S = tri w (w*u (π/3)) 0 w := by unfold S tri; grind
  have s := sector hw h5 h6 (θ := θ+π) ⟨by linarith,by linarith⟩
  rw [← e] at s
  have n (z : ℂ) : proj (θ+π) z = -proj θ z := by simp [proj,cos_add_pi,sin_add_pi]; ring
  obtain ⟨q,⟨x,hx,ex⟩,⟨y,hy,ey⟩,he⟩ := s
  rw [n] at ex ey
  refine ⟨-(q+w),⟨y,hy,by linarith⟩,⟨x,hx,by linarith⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have b := he _ ⟨z,hz,rfl⟩
  rw [n] at b
  constructor <;> linarith

end
end Arche.Lessons.Curves.Barbier
