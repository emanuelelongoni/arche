import Mathlib
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.Conformal.Montel
import Arche.Lessons.Conformal.Star

/- Disc computations adapted from ComplexAnalysis/Schwarz. -/
open Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.Conformal.Riemann

def D := ball (0 : ℂ) 1
variable {f g : ℂ → ℂ} {a z : ℂ}
private lemma mem : z ∈ D ↔ ‖z‖ < 1 := by simp [D]
private lemma center : (0 : ℂ) ∈ D := mem.mpr (by simp)

private lemma quotientBound (dg : DifferentiableOn ℂ g D) (maps : MapsTo f D D)
    (fact : ∀ z, z * g z = f z) (hz : z ∈ D) : ‖g z‖ ≤ 1 := by
  have bound (r : ℝ) (hzr : ‖z‖ < r) (hr : r < 1) : ‖g z‖ * r ≤ 1 := by
    have pos := (norm_nonneg z).trans_lt hzr
    have sub : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball hr
    have cg := dg.continuousOn.mono sub
    obtain ⟨x,hx,maxi⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      ⟨0,mem_closedBall_self pos.le⟩ cg.norm
    have boundary : ∃ w ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ ‖g w‖ := by
      have zx : ‖g z‖ ≤ ‖g x‖ := maxi (by simpa using hzr.le : z ∈ closedBall 0 r)
      rcases (mem_closedBall.mp hx).eq_or_lt with e|lt
      · exact ⟨x,mem_sphere.mpr e,zx⟩
      have constant := eqOn_closure_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) r).isPreconnected isOpen_ball (dg.diffContOnCl_ball sub)
        (mem_ball.mpr lt) (fun _ hy => maxi (ball_subset_closedBall hy))
      obtain ⟨w,hw⟩ := NormedSpace.sphere_nonempty (x := (0 : ℂ)) |>.mpr pos.le
      rw [closure_ball _ pos.ne'] at constant
      exact ⟨w,hw,by rw [constant (sphere_subset_closedBall hw)]; exact zx⟩
    obtain ⟨w,hw,le⟩ := boundary
    apply (mul_le_mul_of_nonneg_right le pos.le).trans
    have e : ‖w‖ = r := by simpa using mem_sphere.mp hw
    rw [mul_comm,← e,← norm_mul,fact]
    exact (mem.mp (maps (sub (sphere_subset_closedBall hw)))).le
  have t : Tendsto (fun r : ℝ => ‖g z‖ * r) (𝓝[<] 1) (𝓝 (‖g z‖ * 1)) :=
    tendsto_const_nhds.mul nhdsWithin_le_nhds
  simpa using le_of_tendsto t (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (mem.mp hz)),self_mem_nhdsWithin]
      with r hr h using bound r hr h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖g z‖ * r ≤ 1)

/-- ana.complex.schwarz.proof. Both equalities force the quotient to attain its maximum. -/
theorem schwarz (df : DifferentiableOn ℂ f D) (maps : MapsTo f D D) (zero : f 0 = 0) :
    (∀ z ∈ D, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 ∧
    ((∃ z ∈ D, z ≠ 0 ∧ ‖f z‖ = ‖z‖) ∨ ‖deriv f 0‖ = 1 →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, f z = c*z) := by
  let g := dslope f 0
  have dg : DifferentiableOn ℂ g D := fun z hz =>
    ((df.analyticAt (isOpen_ball.mem_nhds hz)).dslope 0).differentiableAt.differentiableWithinAt
  have fact (z) : z * g z = f z := by simpa [zero,smul_eq_mul,g] using sub_smul_dslope f 0 z
  have b := fun z (hz : z ∈ D) => quotientBound dg maps fact hz
  have atZero : g 0 = deriv f 0 := dslope_same _ _
  refine ⟨fun z hz => ?_,atZero ▸ b 0 center,fun e => ?_⟩
  · rw [← fact,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (b z hz)
  have attained : ∃ x ∈ D, ‖g x‖ = 1 := by
    rcases e with ⟨z,hz,nz,eq⟩|eq
    · rw [← fact,norm_mul] at eq
      exact ⟨z,hz,mul_left_cancel₀ (norm_ne_zero_iff.mpr nz) (by rwa [mul_one])⟩
    exact ⟨0,center,by rwa [atZero]⟩
  obtain ⟨x,hx,ex⟩ := attained
  have const := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
    isOpen_ball dg hx (fun y hy => (b y hy).trans_eq ex.symm)
  exact ⟨g x,ex,fun z hz => by rw [← fact,const hz,mul_comm]; rfl⟩

def phi (a z : ℂ) := (z-a)/(1-conj a*z)
def Sym (f : ℂ → ℂ) := DifferentiableOn ℂ f D ∧ MapsTo f D D ∧
  ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧ MapsTo h D D ∧ LeftInvOn h f D ∧ RightInvOn h f D

private lemma shift (ha : a ∈ D) (hz : z ∈ D) : ‖z-a‖ < ‖1-conj a*z‖ := by
  have eq : ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_one, one_mul, Complex.conj_re,Complex.mul_re,
      Complex.conj_im]
    ring
  have aux {x : ℂ} (h : x ∈ D) : 0 < 1-‖x‖^2 := by nlinarith [mem.mp h,norm_nonneg x]
  nlinarith [mul_pos (aux ha) (aux hz),norm_nonneg z, norm_nonneg (z-a),norm_nonneg (1-conj a*z)]

private lemma denom (ha : a ∈ D) (hz : z ∈ D) : 1-conj a*z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (shift ha hz))

private lemma moves (ha : a ∈ D) : MapsTo (phi a) D D := by
  intro z hz
  apply mem.mpr
  rw [phi,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (denom ha hz))).mpr (shift ha hz)

private lemma hol (ha : a ∈ D) : DifferentiableOn ℂ (phi a) D := by
  intro z hz
  unfold phi
  exact ((show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).sub_const a |>.div
    (differentiableAt_const (1 : ℂ) |>.sub
      ((show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).const_mul (conj a))) (denom ha hz)).differentiableWithinAt

private lemma negD (ha : a ∈ D) : -a ∈ D := mem.mpr (by simpa using mem.mp ha)

private lemma undo (ha : a ∈ D) (hz : z ∈ D) : phi (-a) (phi a z) = z := by
  rw [phi,div_eq_iff (denom (negD ha) (moves ha hz)),map_neg,phi]
  have e := div_mul_cancel₀ (z-a) (denom ha hz)
  linear_combination e

private lemma rotation (s : Sym g) (zero : g 0 = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, g z = c*z := by
  obtain ⟨dg,mg,h,dh,mh,left,_⟩ := s
  have sh := schwarz dg mg zero
  have inv := schwarz dh mh (by simpa [zero] using left center)
  obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x := (0 : ℂ)) (r := 1/2) |>.mpr (by norm_num)
  have e : ‖z‖ = 1/2 := by simpa using mem_sphere.mp hz
  have zd := mem.mpr (show ‖z‖ < 1 by linarith)
  apply sh.2.2
  exact Or.inl ⟨z,zd,norm_pos_iff.mp (by linarith),le_antisymm (sh.1 z zd)
    (by simpa only [left zd] using inv.1 _ (mg zd))⟩

private lemma redo (ha : a ∈ D) (hz : z ∈ D) : phi a (phi (-a) z) = z := by
  simpa only [neg_neg] using undo (negD ha) hz

variable {U : Set ℂ}

def Roots (U : Set ℂ) := ∀ u : ℂ → ℂ, DifferentiableOn ℂ u U → (∀ z ∈ U, u z ≠ 0) →
  ∃ v : ℂ → ℂ, DifferentiableOn ℂ v U ∧ ∀ z ∈ U, v z ^ 2 = u z

def Family (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) :=
  DifferentiableOn ℂ f U ∧ MapsTo f U D ∧ InjOn f U ∧ f a = 0

lemma shiftInj (ha : a ∈ D) : InjOn (phi a) D :=
  LeftInvOn.injOn (f₁' := phi (-a)) fun _ hz => undo ha hz

lemma normalize (ha : a ∈ U) (d : DifferentiableOn ℂ f U) (m : MapsTo f U D)
    (i : InjOn f U) : Family U a (phi (f a) ∘ f) :=
  ⟨(hol (m ha)).comp d m,(moves (m ha)).comp m,(shiftInj (m ha)).comp i m,by simp [phi]⟩

lemma initial (o : IsOpen U) (ha : a ∈ U) (proper : U ≠ univ) (root : Roots U) :
    ∃ f, Family U a f := by
  obtain ⟨c,hc⟩ := Set.nonempty_compl.mpr proper
  obtain ⟨g,d,e⟩ := root (fun z => z-c) (differentiableOn_id.sub_const _)
    (fun z hz => sub_ne_zero.mpr fun eq => hc (eq ▸ hz))
  have i : InjOn g U := fun x hx y hy eq =>
    sub_left_inj.mp ((e x hx).symm.trans ((congrArg (· ^ 2) eq).trans (e y hy)))
  have omitted (z) (hz : z ∈ U) : -g z ∉ g '' U := by
    rintro ⟨y,hy,ey⟩
    have yz : y = z := sub_left_inj.mp (by rw [← e y hy,ey,neg_sq,e z hz] : y-c = z-c)
    subst y
    have zero : g z = 0 := by linear_combination ey / 2
    exact hc ((sub_eq_zero.mp (show z-c = 0 by rw [← e z hz,zero]; ring)) ▸ hz)
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (Injective.injective o d i).2.1 _
    (mem_image_of_mem g ha)
  have bd (z) (hz : z ∈ U) : r ≤ ‖g z + g a‖ := by
    have l : r ≤ dist (-g z) (g a) := le_of_not_gt fun lt => omitted z hz (h (mem_ball.mpr lt))
    rwa [dist_eq_norm,show -g z - g a = -(g z + g a) by ring,norm_neg] at l
  let k := fun z => (r : ℂ) / (2 * (g z + g a))
  have nn (z) (hz : z ∈ U) := norm_pos_iff.mp (hr.trans_le (bd z hz))
  have dk : DifferentiableOn ℂ k U := (differentiableOn_const (r : ℂ)).div
    ((d.add_const (g a)).const_mul 2) fun z hz => mul_ne_zero two_ne_zero (nn z hz)
  have mk : MapsTo k U D := by
    intro z hz
    apply mem.mpr
    simp only [k,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      Complex.norm_ofNat]
    exact (div_lt_one (by linarith [bd z hz])).mpr (by linarith [bd z hz])
  have ik : InjOn k U := by
    intro x hx y hy eq
    have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [k,div_eq_mul_inv] at eq
    exact i hx hy (add_right_cancel (mul_left_cancel₀ two_ne_zero (inv_injective (mul_left_cancel₀ r0 eq))))
  exact ⟨_,normalize ha dk mk ik⟩

lemma extremal (o : IsOpen U) (conn : IsConnected U) (ha : a ∈ U)
    (init : ∃ f, Family U a f) :
    ∃ f, Family U a f ∧ ∀ g, Family U a g → ‖deriv g a‖ ≤ ‖deriv f a‖ := by
  let v := fun g : ℂ → ℂ => ENNReal.ofReal ‖deriv g a‖
  let S := v '' {g | Family U a g}
  obtain ⟨g,hg⟩ := init
  have pos := norm_pos_iff.mpr (Injective.nonzero o hg.1 hg.2.2.1 ha)
  obtain ⟨u,_,tu,memu⟩ := exists_seq_tendsto_sSup
    (show S.Nonempty from ⟨_,g,hg,rfl⟩) (OrderTop.bddAbove S)
  choose F hF e using (show ∀ n, ∃ h, Family U a h ∧ v h = u n from memu)
  obtain ⟨φ,f,mono,d,t⟩ := Montel.montel o (fun n => (hF n).1)
    (fun _ _ _ sub => ⟨1,fun n _ hz => (mem.mp ((hF n).2.1 (sub hz))).le⟩)
  have loc : TendstoLocallyUniformlyOn (F ∘ φ) f atTop U := by
    intro V hV z hz
    obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr),t z r h V hV⟩
  have td := (loc.deriv (Eventually.of_forall fun n => (hF (φ n)).1) o).tendsto_at ha
  have sup : sSup S = v f := tendsto_nhds_unique (tu.comp mono.tendsto_atTop)
    ((ENNReal.tendsto_ofReal td.norm).congr fun n => e (φ n))
  have best (k) (hk : Family U a k) : ‖deriv k a‖ ≤ ‖deriv f a‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    change v k ≤ v f
    rw [← sup]
    exact le_sSup (show v k ∈ S from ⟨k,hk,rfl⟩)
  have nc : ¬ ∃ c : ℂ, ∀ z ∈ U, f z = c := by
    rintro ⟨c,hc⟩
    have eq : f =ᶠ[𝓝 a] fun _ => c := (o.eventually_mem ha).mono hc
    have := pos.trans_le (best g hg)
    rw [eq.deriv_eq,deriv_const,norm_zero] at this
    exact lt_irrefl _ this
  have i := ((Hurwitz.hurwitz o conn (fun n => (hF (φ n)).1)
    (fun x r _ => t x r)).2 (fun n => (hF (φ n)).2.2.1)).resolve_right nc
  have b (z) (hz : z ∈ U) : ‖f z‖ ≤ 1 := le_of_tendsto (loc.tendsto_at hz).norm
    (Eventually.of_forall fun n => (mem.mp ((hF (φ n)).2.1 hz)).le)
  have m : MapsTo f U D := by
    intro z hz
    apply mem.mpr
    refine (b z hz).lt_of_ne fun eq => nc ⟨f z,fun x hx => ?_⟩
    exact eqOn_of_isPreconnected_of_isMaxOn_norm conn.isPreconnected o d hz
      (fun y hy => (b y hy).trans_eq eq.symm) hx
  have zero : f a = 0 := tendsto_nhds_unique (loc.tendsto_at ha)
    (tendsto_const_nhds.congr fun n => (hF (φ n)).2.2.2.symm)
  exact ⟨f,⟨d,m,i,zero⟩,best⟩

lemma square (hz : z ∈ D) : z^2 ∈ D := by
  apply mem.mpr
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem.mp hz) (by decide)

lemma fills (o : IsOpen U) (ha : a ∈ U) (root : Roots U) (hf : Family U a f)
    (best : ∀ g, Family U a g → ‖deriv g a‖ ≤ ‖deriv f a‖) : SurjOn f U D := by
  intro w hw
  by_contra miss
  obtain ⟨df,mf,inj,zero⟩ := hf
  obtain ⟨h,dh,eq⟩ := root (phi w ∘ f) ((hol hw).comp df mf) (by
    intro z hz
    exact div_ne_zero (sub_ne_zero.mpr (fun e => miss ⟨z,hz,e⟩)) (denom hw (mf hz)))
  have ih : InjOn h U := fun x hx y hy e => ((shiftInj hw).comp inj mf) hx hy
    ((eq x hx).symm.trans ((congrArg (· ^ 2) e).trans (eq y hy)))
  have mh : MapsTo h U D := by
    intro z hz
    have := mem.mp (moves hw (mf hz))
    rw [← comp_apply (g := f) (f := phi w),← eq z hz,norm_pow] at this
    exact mem.mpr (by nlinarith [norm_nonneg (h z)])
  let F := phi (h a) ∘ h
  have H : Family U a F := normalize ha dh mh ih
  let G := fun z => phi (-w) ((phi (-h a) z)^2)
  have dn := negD (mh ha)
  have dg : DifferentiableOn ℂ G D := (hol (negD hw)).comp ((hol dn).pow 2)
    (fun _ hz => square (moves dn hz))
  have mg : MapsTo G D D := fun _ hz => moves (negD hw) (square (moves dn hz))
  have relation (z) (hz : z ∈ U) : f z = G (F z) := by
    simp only [G,F,comp_apply,undo (mh ha) (mh hz),eq z hz,undo hw (mf hz)]
  have g0 : G 0 = 0 := by rw [← H.2.2.2,← relation a ha,zero,H.2.2.2]
  have strict : ‖deriv G 0‖ < 1 := by
    have S := schwarz dg mg g0
    refine S.2.1.lt_of_ne fun e => ?_
    obtain ⟨c,hc,rot⟩ := S.2.2 (.inr e)
    have cn := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero : ‖c‖ ≠ 0)
    let x : ℂ := 1/2
    have hx : x ∈ D := mem.mpr (by norm_num [x])
    have same : G (phi (h a) x) = G (phi (h a) (-x)) := by
      simp only [G,undo (mh ha) hx,undo (mh ha) (negD hx),neg_sq]
    rw [rot _ (moves (mh ha) hx),rot _ (moves (mh ha) (negD hx))] at same
    have bad := shiftInj (mh ha) hx (negD hx) (mul_left_cancel₀ cn same)
    norm_num [x] at bad
  have chain := ((dg.differentiableAt (isOpen_ball.mem_nhds center)).hasDerivAt.comp_of_eq a
    (H.1.differentiableAt (o.mem_nhds ha)).hasDerivAt H.2.2.2.symm).congr_of_eventuallyEq
      (show f =ᶠ[𝓝 a] G ∘ F from (o.eventually_mem ha).mono relation)
  have bad := best F H
  rw [chain.deriv,norm_mul] at bad
  exact bad.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr
    (Injective.nonzero o H.1 H.2.2.1 ha)) strict)

def Normal (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) :=
  DifferentiableOn ℂ f U ∧ BijOn f U D ∧ f a = 0 ∧ ∃ t : ℝ, 0 < t ∧ deriv f a = t

lemma turn (o : IsOpen U) (ha : a ∈ U) (hf : Family U a f) (sur : SurjOn f U D) :
    ∃ k, Normal U a k := by
  obtain ⟨d,m,i,z⟩ := hf
  have nz := Injective.nonzero o d i ha
  have pos := norm_pos_iff.mpr nz
  let c : ℂ := ↑‖deriv f a‖ / deriv f a
  have unit : ‖c‖ = 1 := by simp [c,div_self pos.ne']
  have cn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  refine ⟨fun x => c * f x,d.const_mul _,⟨?_,?_,?_⟩,by simp [z],‖deriv f a‖,pos,?_⟩
  · intro x hx
    exact mem.mpr (by simpa [norm_mul,unit] using mem.mp (m hx))
  · exact fun _ hx _ hy e => i hx hy (mul_left_cancel₀ cn e)
  · intro y hy
    obtain ⟨x,hx,e⟩ := sur (show y/c ∈ D from mem.mpr (by simpa [norm_div,unit] using mem.mp hy))
    exact ⟨x,hx,by dsimp; rw [e,mul_div_cancel₀ _ cn]⟩
  · rw [((d.differentiableAt (o.mem_nhds ha)).hasDerivAt.const_mul c).deriv]
    exact div_mul_cancel₀ _ nz

lemma inverse (o : IsOpen U) (d : DifferentiableOn ℂ f U) (b : BijOn f U D) :
    DifferentiableOn ℂ (invFunOn f U) D := by
  have H := (Injective.injective o d b.injOn).2.2
  rwa [b.image_eq] at H

lemma unique (o : IsOpen U) (ha : a ∈ U) (nf : Normal U a f) (ng : Normal U a g) :
    EqOn f g U := by
  obtain ⟨df,bf,zf,s,hs,es⟩ := nf
  obtain ⟨dg,bg,zg,t,ht,et⟩ := ng
  have mf := bf.surjOn.mapsTo_invFunOn
  have mg := bg.surjOn.mapsTo_invFunOn
  have sym : Sym (f ∘ invFunOn g U) := by
    refine ⟨df.comp (inverse o dg bg) mg,bf.mapsTo.comp mg,g ∘ invFunOn f U,
      dg.comp (inverse o df bf) mf,bg.mapsTo.comp mf,?_,?_⟩
    · intro z hz
      simp only [comp_apply,bf.invOn_invFunOn.1 (mg hz),bg.invOn_invFunOn.2 hz]
    · intro z hz
      simp only [comp_apply,bg.invOn_invFunOn.1 (mf hz),bf.invOn_invFunOn.2 hz]
  obtain ⟨c,hc,e⟩ := rotation sym (by rw [comp_apply,← zg,bg.invOn_invFunOn.1 ha,zf,zg])
  have eq (z) (hz : z ∈ U) : f z = c * g z := by
    simpa only [comp_apply,bg.invOn_invFunOn.1 hz] using e _ (bg.mapsTo hz)
  have h := ((dg.differentiableAt (o.mem_nhds ha)).hasDerivAt.const_mul c).congr_of_eventuallyEq
    (show f =ᶠ[𝓝 a] fun z => c * g z from (o.eventually_mem ha).mono eq)
  have E := h.deriv
  rw [es,et] at E
  have st : s = t := by simpa [norm_mul,hc,abs_of_pos hs,abs_of_pos ht] using congrArg norm E
  rw [st] at E
  have one : c = 1 := mul_right_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne')
    (by rw [← E,one_mul])
  exact fun z hz => by rw [eq z hz,one,one_mul]

/-- ana.conformal.riemann.proof. Uniqueness is equality on the domain. -/
theorem riemann (o : IsOpen U) (conn : IsConnected U) (proper : U ≠ univ) (root : Roots U)
    (ha : a ∈ U) : ∃ f, Normal U a f ∧ ∀ g, Normal U a g → EqOn g f U := by
  obtain ⟨f,hf,best⟩ := extremal o conn ha (initial o ha proper root)
  obtain ⟨k,hk⟩ := turn o ha hf (fills o ha root hf best)
  exact ⟨k,hk,fun _ hg => unique o ha hg hk⟩

/-- ana.conformal.riemann.proof. The square-root hypothesis on star-shaped domains. -/
theorem starRoots (o : IsOpen U) (ha : a ∈ U) (s : StarConvex ℝ a U) : Roots U := by
  intro f d nz
  obtain ⟨_,h,_,dh,e⟩ := (Star.star o ha s d).2 nz
  exact ⟨h,dh,fun z hz => (e z hz).2.symm⟩

end Arche.Lessons.Conformal.Riemann
