import Mathlib
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.Conformal.Star

open Set Metric Filter Topology Complex Function
noncomputable section
namespace Arche.Lessons.Conformal.Annuli

def ringSet (l r : ℝ) := {z : ℂ | l < ‖z‖ ∧ ‖z‖ < r}
abbrev A (r : ℝ) := ringSet 1 r
def band (l r : ℝ) := {z : ℂ | l ≤ ‖z‖ ∧ ‖z‖ ≤ r}

variable {r s l t : ℝ} {f : ℂ → ℂ}

lemma opened (r : ℝ) : IsOpen (A r) :=
  (isOpen_lt (continuous_const (y := (1 : ℝ))) (continuous_norm (E := ℂ))).inter (isOpen_lt continuous_norm (continuous_const (y := r)))

lemma compact (l r : ℝ) : IsCompact (band l r) := by
  have eq : band l r = closedBall (0 : ℂ) r ∩ {z | l ≤ ‖z‖} := by
    ext z; simp [band,and_comm]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

lemma realMem (ht : 0 < t) (h : l < t) (k : t < r) : (t : ℂ) ∈ ringSet l r := by
  simpa [ringSet,abs_of_pos ht] using And.intro h k

lemma connected (hl : 0 < l) (r : ℝ) : IsPreconnected (ringSet l r) := by
  let p := fun w : ℝ × ℝ => (w.1 : ℂ) * exp (w.2 * I)
  have eq : ringSet l r = p '' (Ioo l r ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖,arg z),⟨hz,trivial⟩,norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨x,y⟩,⟨hx,_⟩,rfl⟩
      simpa [ringSet,p,norm_mul,norm_exp_ofReal_mul_I,abs_of_pos (hl.trans hx.1)] using hx
  rw [eq]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image p (by unfold p; fun_prop)

lemma nz {z : ℂ} (hz : z ∈ A r) : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.1)

lemma flip (hs : 1 < s) : BijOn (fun z : ℂ => (s : ℂ)/z) (A s) (A s) := by
  have sp := zero_lt_one.trans hs
  have maps : MapsTo (fun z : ℂ => (s : ℂ)/z) (A s) (A s) := by
    intro z hz
    change 1 < ‖(s : ℂ)/z‖ ∧ ‖(s : ℂ)/z‖ < s
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    exact ⟨(one_lt_div (zero_lt_one.trans hz.1)).mpr hz.2,div_lt_self sp hz.1⟩
  have inv : LeftInvOn (fun z : ℂ => (s : ℂ)/z) (fun z => (s : ℂ)/z) (A s) :=
    fun z _ => div_div_cancel₀ (by exact_mod_cast sp.ne')
  exact ⟨maps,inv.injOn,fun z hz => ⟨_,maps hz,inv hz⟩⟩

lemma core (d : DifferentiableOn ℂ f (A r)) (b : BijOn f (A r) (A s))
    {u v : ℝ} (hu : 1 < u) (hv : v < s) (le : u ≤ v) :
    ∃ x y : ℝ, 1 < x ∧ x ≤ y ∧ y < r ∧
      ∀ z ∈ A r, f z ∈ band u v → z ∈ band x y := by
  let g := invFunOn f (A r)
  have dg : DifferentiableOn ℂ g (A s) := by
    have := (Injective.injective (opened r) d b.injOn).2.2
    rwa [b.image_eq] at this
  have sub : band u v ⊆ A s := fun _ hz => ⟨hu.trans_le hz.1,hz.2.trans_lt hv⟩
  have K := (compact u v).image_of_continuousOn (dg.continuousOn.mono sub)
  have inc : g '' band u v ⊆ A r := (b.surjOn.mapsTo_invFunOn.mono_left sub).image_subset
  have ne : (g '' band u v).Nonempty :=
    ⟨_,(u : ℂ),by simp [band,abs_of_pos (zero_lt_one.trans hu),le],rfl⟩
  obtain ⟨x,hx,minx⟩ := K.exists_isMinOn ne continuous_norm.continuousOn
  obtain ⟨y,hy,maxy⟩ := K.exists_isMaxOn ne continuous_norm.continuousOn
  refine ⟨‖x‖,‖y‖,(inc hx).1,minx hy,(inc hy).2,?_⟩
  intro z hz he
  have mem : z ∈ g '' band u v := ⟨_,he,b.invOn_invFunOn.1 hz⟩
  exact ⟨minx mem,maxy mem⟩

lemma side (d : DifferentiableOn ℂ f (A r)) {K : Set ℂ} (c : IsPreconnected K)
    (sub : K ⊆ A r) {u v : ℝ} (le : u ≤ v) (avoid : ∀ z ∈ K, f z ∉ band u v) :
    (∀ z ∈ K, ‖f z‖ < u) ∨ ∀ z ∈ K, v < ‖f z‖ := by
  by_contra! h
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := h
  have yu : ‖f y‖ < u := lt_of_not_ge fun e => avoid y hy ⟨e,ey⟩
  obtain ⟨z,hz,ez⟩ := c.intermediate_value hy hx (d.continuousOn.norm.mono sub)
    (show u ∈ Icc ‖f y‖ ‖f x‖ from ⟨yu.le,ex⟩)
  exact avoid z hz ⟨ez.ge,ez.le.trans le⟩

def Oriented (f : ℂ → ℂ) (r s : ℝ) :=
  ∃ x, 1 < x ∧ x < r ∧ ∀ z ∈ A x, ‖f z‖ < Real.sqrt s

lemma orient (hs : 1 < s) (d : DifferentiableOn ℂ f (A r)) (b : BijOn f (A r) (A s)) :
    ∃ g, DifferentiableOn ℂ g (A r) ∧ BijOn g (A r) (A s) ∧ Oriented g r s := by
  have lo : 1 < Real.sqrt s := by nlinarith [Real.sq_sqrt (zero_lt_one.trans hs).le,Real.sqrt_nonneg s]
  have hi : Real.sqrt s < s := by nlinarith [Real.sq_sqrt (zero_lt_one.trans hs).le]
  obtain ⟨x,y,hx,le,hy,h⟩ := core d b lo hi le_rfl
  have sub : A x ⊆ A r := fun _ hz => ⟨hz.1,hz.2.trans (le.trans_lt hy)⟩
  rcases side d (connected zero_lt_one x) sub le_rfl
    (fun z hz e => hz.2.not_ge (h z (sub hz) e).1) with low|high
  · exact ⟨f,d,b,x,hx,le.trans_lt hy,low⟩
  refine ⟨fun z => (s : ℂ)/f z,(differentiableOn_const _).div d (fun _ hz => nz (b.mapsTo hz)),
    (flip hs).comp b,x,hx,le.trans_lt hy,?_⟩
  intro z hz
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hs),
    div_lt_iff₀ (norm_pos_iff.mpr (nz (b.mapsTo (sub hz))))]
  nlinarith [high z hz,Real.sq_sqrt (zero_lt_one.trans hs).le]

lemma collars (d : DifferentiableOn ℂ f (A r)) (b : BijOn f (A r) (A s))
    (ori : Oriented f r s) {u v : ℝ} (hu : 1 < u) (hv : v < s)
    (lu : u ≤ Real.sqrt s) (lv : Real.sqrt s ≤ v) :
    ∃ x y : ℝ, 1 < x ∧ x ≤ y ∧ y < r ∧
      (∀ z ∈ A x, ‖f z‖ < u) ∧ ∀ z ∈ ringSet y r, v < ‖f z‖ := by
  obtain ⟨a,ha,_,low⟩ := ori
  obtain ⟨x,y,hx,le,hy,h⟩ := core d b hu hv (lu.trans lv)
  let w := min x a
  have hw : 1 < w := lt_min hx ha
  have wy : w ≤ y := (min_le_left _ _).trans le
  have sub : A w ⊆ A r := fun _ hz => ⟨hz.1,hz.2.trans (wy.trans_lt hy)⟩
  have L (z) (hz : z ∈ A w) : ‖f z‖ < u := by
    by_contra! ge
    have small := low z ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
    exact (hz.2.trans_le (min_le_left _ _)).not_ge (h z (sub hz) ⟨ge,small.le.trans lv⟩).1
  refine ⟨w,y,hw,wy,hy,L,?_⟩
  have sub' : ringSet y r ⊆ A r := fun _ hz => ⟨hx.trans_le le |>.trans hz.1,hz.2⟩
  apply (side d (connected (zero_lt_one.trans (hw.trans_le wy)) r) sub' (lu.trans lv)
    (fun z hz e => hz.1.not_ge (h z (sub' hz) e).2)).resolve_left
  intro R
  have inc : band w y ⊆ A r := fun _ hz => ⟨hw.trans_le hz.1,hz.2.trans_lt hy⟩
  obtain ⟨p,hp,m⟩ := (compact w y).exists_isMaxOn
    ⟨(w : ℂ),by simp [band,abs_of_pos (zero_lt_one.trans hw),wy]⟩ (d.continuousOn.norm.mono inc)
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (lu.trans_lt (lv.trans_lt hv)) (b.mapsTo (inc hp)).2)
  obtain ⟨tu,tp⟩ := max_lt_iff.mp ht
  obtain ⟨z,hz,ez⟩ := b.surjOn (realMem (zero_lt_one.trans (hu.trans tu)) (hu.trans tu) ht')
  have et : ‖f z‖ = t := by rw [ez]; simp [abs_of_pos (zero_lt_one.trans (hu.trans tu))]
  rcases lt_or_ge ‖z‖ w with h1|h1
  · exact (L z ⟨hz.1,h1⟩).not_ge (tu.le.trans_eq et.symm)
  rcases lt_or_ge y ‖z‖ with h2|h2
  · exact (R z ⟨h2,hz.2⟩).not_ge (tu.le.trans_eq et.symm)
  exact tp.not_ge (et.ge.trans (m (show z ∈ band w y from ⟨h1,h2⟩)))

def error (α : ℝ) (f : ℂ → ℂ) (z : ℂ) := Real.log ‖f z‖ - α * Real.log ‖z‖

lemma nearEnd {α X Y ε : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (e : Real.log Y = α * Real.log X) (he : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, |‖z‖ - X| < δ → |‖f z‖ - Y| < δ → |error α f z| < ε := by
  let u := fun p : ℝ × ℝ => Real.log p.2 - α * Real.log p.1
  have c : ContinuousAt u (X,Y) := (continuousAt_snd.log hy.ne').sub
    (continuousAt_const.mul (continuousAt_fst.log hx.ne'))
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp c ε he
  refine ⟨δ,hδ,fun z hz hf => ?_⟩
  have h := H (x := (‖z‖,‖f z‖)) (by simpa [Prod.dist_eq,Real.dist_eq] using And.intro hz hf)
  simpa [u,e,Real.dist_eq,error] using h

lemma interior (hr : 1 < r) (hs : 1 < s) (d : DifferentiableOn ℂ f (A r))
    (b : BijOn f (A r) (A s)) (ori : Oriented f r s) {α ε : ℝ}
    (e : Real.log s = α * Real.log r) (he : 0 < ε) :
    ∃ x y, 1 < x ∧ y < r ∧ ∀ z ∈ A r, z ∉ band x y → |error α f z| < ε := by
  obtain ⟨δ,hd,L⟩ := nearEnd (f := f) (α := α) zero_lt_one zero_lt_one (by simp) he
  obtain ⟨η,hn,R⟩ := nearEnd (f := f) (zero_lt_one.trans hr) (zero_lt_one.trans hs) e he
  have lo : 1 < Real.sqrt s := by nlinarith [Real.sq_sqrt (zero_lt_one.trans hs).le,Real.sqrt_nonneg s]
  have hi : Real.sqrt s < s := by nlinarith [Real.sq_sqrt (zero_lt_one.trans hs).le]
  obtain ⟨x,y,hx,_,hy,hL,hR⟩ := collars d b ori
    (lt_min lo (show 1 < 1 + δ by linarith)) (max_lt hi (show s-η < s by linarith))
    (min_le_left _ _) (le_max_left _ _)
  refine ⟨min x (1+δ),max y (r-η),lt_min hx (by linarith),max_lt hy (by linarith),?_⟩
  intro z hz h
  have hz' := b.mapsTo hz
  change ¬ (_ ≤ ‖z‖ ∧ ‖z‖ ≤ _) at h
  by_cases lt : ‖z‖ < min x (1+δ)
  · obtain ⟨i,j⟩ := lt_min_iff.mp lt
    have H := (lt_min_iff.mp (hL z ⟨hz.1,i⟩)).2
    exact L z (abs_lt.mpr (by constructor <;> linarith [hz.1]))
      (abs_lt.mpr (by constructor <;> linarith [hz'.1]))
  obtain ⟨i,j⟩ := max_lt_iff.mp (lt_of_not_ge (fun k => h ⟨le_of_not_gt lt,k⟩))
  have H := (max_lt_iff.mp (hR z ⟨i,hz.2⟩)).2
  exact R z (abs_lt.mpr (by constructor <;> linarith [hz.2]))
    (abs_lt.mpr (by constructor <;> linarith [hz'.2]))

lemma localLogs (d : DifferentiableOn ℂ f (A r)) (m : MapsTo f (A r) (A s))
    {a : ℂ} (ha : a ∈ A r) (α : ℝ) :
    ∃ ρ > 0, ball a ρ ⊆ A r ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a ρ) ∧
      (∀ z ∈ ball a ρ, (g z).re = error α f z) ∧
      deriv g a = deriv f a / f a - (α : ℂ) / a := by
  obtain ⟨ρ,hρ,sub⟩ := Metric.isOpen_iff.mp (opened r) a ha
  have h := mem_ball_self (x := a) hρ
  have st := (convex_ball a ρ).starConvex h
  obtain ⟨p,dp,ep⟩ := Star.logarithm isOpen_ball h st (d.mono sub)
    (fun _ hz => nz (m (sub hz)))
  obtain ⟨q,dq,eq⟩ := Star.logarithm isOpen_ball h st (differentiableOn_id (𝕜 := ℂ))
    (fun _ hz => nz (sub hz))
  refine ⟨ρ,hρ,sub,fun z => p z - α * q z,dp.sub (dq.const_mul _),?_,?_⟩
  · intro z hz
    have hq : z = exp (q z) := eq z hz
    have hp : Real.log ‖f z‖ = (p z).re := by rw [ep z hz,norm_exp,Real.log_exp]
    have hq' : Real.log ‖z‖ = (q z).re := by rw [hq,norm_exp,Real.log_exp,← hq]
    simp [error,hp,hq']
  have P := (dp.differentiableAt (ball_mem_nhds _ hρ)).hasDerivAt
  have Q := (dq.differentiableAt (ball_mem_nhds _ hρ)).hasDerivAt
  have E := (P.cexp.congr_of_eventuallyEq (show f =ᶠ[𝓝 a] _ from
    (isOpen_ball.eventually_mem h).mono ep)).deriv
  have J := (Q.cexp.congr_of_eventuallyEq (show id =ᶠ[𝓝 a] _ from
    (isOpen_ball.eventually_mem h).mono eq)).deriv
  rw [deriv_id,← eq a h,id_eq] at J
  rw [← ep a h] at E
  rw [(P.fun_sub (Q.const_mul (α : ℂ))).deriv,E,mul_div_cancel_left₀ _ (nz (m ha))]
  have eqa : deriv q a = 1 / a := (eq_div_iff (nz ha)).mpr (by rw [mul_comm,← J])
  rw [eqa,mul_one_div]

lemma expMax {g : ℂ → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (dg : DifferentiableOn ℂ g (ball a ρ)) (h : ∀ z ∈ ball a ρ, (g z).re ≤ (g a).re) :
    ∀ z ∈ ball a ρ, g z = g a := by
  have eq := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball a ρ).isPreconnected
    isOpen_ball dg.cexp (mem_ball_self hρ) (fun z hz => by
      simpa [comp_apply,norm_exp] using h z hz)
  have zero : EqOn (deriv g) 0 (ball a ρ) := by
    intro z hz
    have H := ((dg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp)
    have E := (H.congr_of_eventuallyEq (show (fun _ => exp (g a)) =ᶠ[𝓝 z] _ from
      (isOpen_ball.eventually_mem hz).mono fun _ hy => (eq hy).symm)).deriv
    rw [deriv_const] at E
    exact (mul_eq_zero.mp E.symm).resolve_left (exp_ne_zero _)
  exact fun _ hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ρ).isPreconnected
    dg zero hz (mem_ball_self hρ)

lemma modulus (hr : 1 < r) (hs : 1 < s) (d : DifferentiableOn ℂ f (A r))
    (b : BijOn f (A r) (A s)) (ori : Oriented f r s) {α : ℝ}
    (e : Real.log s = α * Real.log r) : ∀ z ∈ A r, error α f z = 0 := by
  let u := error α f
  have cont : ContinuousOn u (A r) :=
    (d.continuousOn.norm.log fun _ hz => norm_ne_zero_iff.mpr (nz (b.mapsTo hz))).sub
      (continuousOn_const.mul (continuous_norm.continuousOn.log fun _ hz =>
        norm_ne_zero_iff.mpr (nz hz)))
  intro z hz
  by_contra hn
  have pos : 0 < |u z| := abs_pos.mpr hn
  obtain ⟨x,y,hx,hy,out⟩ := interior hr hs d b ori e pos
  have inc : band x y ⊆ A r := fun _ h => ⟨hx.trans_le h.1,h.2.trans_lt hy⟩
  have hzk : z ∈ band x y := by
    by_contra bad
    exact (lt_irrefl _ (out z hz bad))
  obtain ⟨a,ha,ma⟩ := (compact x y).exists_isMaxOn ⟨z,hzk⟩ (cont.abs.mono inc)
  have bound (w) (hw : w ∈ A r) : |u w| ≤ |u a| := by
    by_cases h : w ∈ band x y
    · exact ma h
    · exact (out w hw h).le.trans (ma hzk)
  have loc (v) (hv : v ∈ A r) : ∀ᶠ w in 𝓝[A r] v, |u v| = |u a| ↔ |u w| = |u a| := by
    by_cases he : |u v| = |u a|
    · obtain ⟨ρ,hρ,sub,g,dg,eg,_⟩ := localLogs d b.mapsTo hv α
      have vv := mem_ball_self (x := v) hρ
      have B (w) (hw : w ∈ ball v ρ) : |(g w).re| ≤ |(g v).re| := by
        rw [eg w hw,eg v vv]
        exact (bound w (sub hw)).trans_eq he.symm
      have C : ∀ w ∈ ball v ρ, g w = g v := by
        rcases le_total 0 (g v).re with hp|hp
        · exact expMax hρ dg (fun w hw => (le_abs_self _).trans
            ((B w hw).trans_eq (abs_of_nonneg hp)))
        · have N := expMax hρ dg.neg (fun w hw => by
            simp only [Pi.neg_apply,neg_re]
            exact (neg_le_abs _).trans ((B w hw).trans_eq (abs_of_nonpos hp)))
          exact fun w hw => neg_injective (N w hw)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hρ)] with w hw
      have eq : u w = u v := by unfold u; rw [← eg w hw,C w hw,eg v vv]
      rw [eq]
    · filter_upwards [(cont.abs v hv).eventually_ne he] with w hw
      exact iff_of_false he hw
  obtain ⟨t,ht,htx⟩ := exists_between hx
  have htA := realMem (zero_lt_one.trans ht) ht (htx.trans_le (hzk.1.trans (hzk.2.trans hy.le)))
  have htK : (t : ℂ) ∉ band x y := fun h =>
    htx.not_ge (by simpa [abs_of_pos (zero_lt_one.trans ht)] using h.1)
  have eq := (connected zero_lt_one r).induction₂
    (fun p q => |u p| = |u a| ↔ |u q| = |u a|) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (inc ha) htA
  exact (out _ htA htK).not_ge ((ma hzk).trans_eq (eq.mp rfl).symm)

lemma differential (d : DifferentiableOn ℂ f (A r)) (m : MapsTo f (A r) (A s))
    {α : ℝ} (h : ∀ z ∈ A r, error α f z = 0) (z) (hz : z ∈ A r) :
    deriv f z / f z = (α : ℂ) / z := by
  obtain ⟨ρ,hρ,sub,g,dg,eg,E⟩ := localLogs d m hz α
  have C := expMax hρ dg (fun w hw => by
    rw [eg w hw,eg z (mem_ball_self hρ),h w (sub hw),h z hz])
  have eq : g =ᶠ[𝓝 z] fun _ => g z := (isOpen_ball.eventually_mem (mem_ball_self hρ)).mono C
  rw [eq.deriv_eq,deriv_const] at E
  exact sub_eq_zero.mp E.symm

def path (ρ t : ℝ) : ℂ := ρ * exp (t * I)

lemma pathMem {ρ : ℝ} (lo : 1 < ρ) (hi : ρ < r) (t : ℝ) : path ρ t ∈ A r := by
  simpa [path,A,ringSet,norm_mul,norm_exp_ofReal_mul_I,abs_of_pos (zero_lt_one.trans lo)]
    using And.intro lo hi

lemma circle (d : DifferentiableOn ℂ f (A r)) (m : MapsTo f (A r) (A s))
    {α ρ : ℝ} (lo : 1 < ρ) (hi : ρ < r)
    (h : ∀ z ∈ A r, deriv f z / f z = (α : ℂ) / z) (t : ℝ) :
    f (path ρ t) = f (path ρ 0) * exp ((α*t : ℝ) * I) := by
  let F := fun w : ℂ => f (ρ * exp (w * I)) * exp (-(α * w * I))
  have D (u : ℝ) : HasDerivAt (fun v : ℝ => F v) 0 u := by
    have hu := pathMem lo hi u
    have e := (div_eq_div_iff (nz (m hu)) (nz hu)).mp (h _ hu)
    have P := (((hasDerivAt_id' (u : ℂ)).mul_const I).cexp.const_mul (ρ : ℂ))
    have Q := ((((hasDerivAt_id' (u : ℂ)).const_mul (α : ℂ)).mul_const I).neg.cexp)
    have H := (((d.differentiableAt ((opened r).mem_nhds hu)).hasDerivAt.comp (u : ℂ) P).mul Q)
    apply HasDerivAt.comp_ofReal (e := F)
    convert H using 1
    · rfl
    simp only [path,Pi.neg_apply,comp_apply]
    unfold path at e
    linear_combination -I * exp (-(α * (u : ℂ) * I)) * e
  have eq := is_const_of_deriv_eq_zero (fun u => (D u).differentiableAt)
    (fun u => (D u).deriv) t 0
  simp only [F,Complex.ofReal_zero, mul_zero,zero_mul,inv_one,exp_zero,mul_one,exp_neg] at eq
  rw [Complex.ofReal_mul]
  simpa [path,div_eq_mul_inv] using (div_eq_iff (exp_ne_zero _)).mp (by
    rw [div_eq_mul_inv]; exact eq : f (path ρ t) / exp (α * (t : ℂ) * I) = f ρ)

lemma turns {x : ℝ} (h : exp (x * I) = 1) : ∃ n : ℤ, x = n * (2 * Real.pi) := by
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp h
  exact ⟨n,by simpa using congrArg Complex.im e⟩

lemma winding (hr : 1 < r) (d : DifferentiableOn ℂ f (A r)) (b : BijOn f (A r) (A s))
    {α : ℝ} (pos : 0 < α) (h : ∀ z ∈ A r, deriv f z / f z = (α : ℂ) / z) :
    α = 1 := by
  obtain ⟨ρ,lo,hi⟩ := exists_between hr
  let T := 2 * Real.pi
  have ht : 0 < T := Real.two_pi_pos
  have period : exp ((T : ℂ) * I) = 1 := by simp [T]
  have repeatAt (x : ℝ) : path ρ x = path ρ 0 ↔ exp ((x : ℂ) * I) = 1 := by
    have ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans lo).ne'
    simp [path,ne]
  have first (x : ℝ) (hx : exp ((α*x : ℝ) * I) = 1) : exp ((x : ℂ) * I) = 1 := by
    apply (repeatAt x).mp
    apply b.injOn (pathMem lo hi x) (pathMem lo hi 0)
    rw [circle d b.mapsTo lo hi h x,hx,mul_one]
  have eq := circle d b.mapsTo lo hi h T
  rw [(repeatAt T).mpr period] at eq
  have ne := nz (b.mapsTo (pathMem lo hi 0))
  obtain ⟨n,en⟩ := turns (mul_left_cancel₀ ne
    (show f (path ρ 0) * exp ((α*T : ℝ) * I) = f (path ρ 0) * 1 by rw [← eq,mul_one]))
  have an : α = (n : ℝ) := mul_right_cancel₀ ht.ne' en
  have np : 0 < n := by exact_mod_cast pos.trans_eq an
  have low : 1 ≤ α := by rw [an]; exact_mod_cast (show 1 ≤ n by omega)
  apply le_antisymm _ low
  by_contra! gt
  obtain ⟨m,em⟩ := turns (first (T/α) (by rwa [mul_div_cancel₀ _ pos.ne']))
  have mp : 0 < (m : ℝ) * T := em ▸ div_pos ht pos
  have mp' : 0 < m := by exact_mod_cast pos_of_mul_pos_left mp ht.le
  have mm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact (div_lt_self ht gt).not_ge (by rw [em]; exact le_mul_of_one_le_left ht.le mm)

/-- ana.conformal.annuli.proof. A bijective holomorphic map of these rings preserves the radius. -/
theorem annuli (hr : 1 < r) (hs : 1 < s) (d : DifferentiableOn ℂ f (A r))
    (b : BijOn f (A r) (A s)) : r = s := by
  obtain ⟨g,dg,bg,ori⟩ := orient hs d b
  let α := Real.log s / Real.log r
  have pos : 0 < α := div_pos (Real.log_pos hs) (Real.log_pos hr)
  have e : Real.log s = α * Real.log r := (div_mul_cancel₀ _ (Real.log_pos hr).ne').symm
  have h := modulus hr hs dg bg ori e
  have one := winding hr dg bg pos (differential dg bg.mapsTo h)
  rw [one,one_mul] at e
  exact Real.log_injOn_pos (zero_lt_one.trans hr) (zero_lt_one.trans hs) e.symm

end Arche.Lessons.Conformal.Annuli
