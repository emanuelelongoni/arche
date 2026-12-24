import Mathlib
import Arche.Lessons.ComplexAnalysis.OpenMapping
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.Conformal.Hurwitz
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.Conformal.Montel
import Arche.Lessons.Univalent.Distortion
import Arche.Lessons.Univalent.Quarter
import Arche.Lessons.Univalent.SharedB

open Set Filter Metric Topology Function
noncomputable section
namespace Arche.Lessons.Univalent.Kernel
open Defs SharedB Arche.Lessons.Conformal

variable {U : ℕ → Set ℂ} {V W C : Set ℂ} {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {ρ : ℝ}

/-- A domain `V` with `0 ∈ V` such that every compact subset of `V` is contained in `U n` for all
sufficiently large `n`. -/
structure Inner (U : ℕ → Set ℂ) (V : Set ℂ) : Prop where
  op : IsOpen V
  conn : IsConnected V
  zero : (0:ℂ) ∈ V
  comp : ∀ C ⊆ V, IsCompact C → ∀ᶠ n in atTop, C ⊆ U n

/-- The kernel: the union of all these domains. -/
def kernel (U : ℕ → Set ℂ) : Set ℂ := ⋃₀ {V | Inner U V}

/-- Convergence to the kernel `W`: every subsequence has the kernel `W`. -/
def ConvergesTo (U : ℕ → Set ℂ) (W : Set ℂ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → kernel (U ∘ φ) = W

/-- Uniform convergence on every closed disc in `D`. -/
def Uniform (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ c r, closedBall c r ⊆ D → TendstoUniformlyOn f F atTop (closedBall c r)

/-- The normalised bijections. -/
structure Riemann (f : ℂ → ℂ) (V : Set ℂ) : Prop where
  diff : DifferentiableOn ℂ f D
  bij : BijOn f D V
  zero : f 0 = 0
  re : 0 < (deriv f 0).re
  im : (deriv f 0).im = 0

lemma Uniform.sub (h : Uniform f F) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Uniform (f ∘ φ) F :=
  fun c r s v hv => hφ.tendsto_atTop.eventually (h c r s v hv)

lemma locally {V : Set ℂ} {f : ℕ → ℂ → ℂ} (o : IsOpen V)
    (h : ∀ c r, closedBall c r ⊆ V → TendstoUniformlyOn f F atTop (closedBall c r)) :
    TendstoLocallyUniformlyOn f F atTop V := by
  intro u hu x hx
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr),h x r sub u hu⟩

/-! ### Step 1 -/

lemma Inner.disc (h : ∀ n, ball (0:ℂ) ρ ⊆ U n) (hρ : 0 < ρ) : Inner U (ball 0 ρ) :=
  ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨0,mem_ball_self hρ⟩,mem_ball_self hρ,
    fun _ s _ => Eventually.of_forall fun n => s.trans (h n)⟩

/-- The kernel is a domain with the defining property. -/
lemma step1 (h : ∀ n, ball (0:ℂ) ρ ⊆ U n) (hρ : 0 < ρ) : Inner U (kernel U) := by
  have z : (0:ℂ) ∈ kernel U := ⟨_,Inner.disc h hρ,mem_ball_self hρ⟩
  refine ⟨isOpen_sUnion fun V hV => hV.op,⟨⟨0,z⟩,
    isPreconnected_sUnion 0 _ (fun V hV => hV.zero) fun V hV => hV.conn.isPreconnected⟩,z,?_⟩
  intro C sub cC
  -- finitely many closed discs, each in one of the domains, cover `C`
  have pt (x : C) : ∃ r > 0, ∀ᶠ n in atTop, closedBall (x:ℂ) r ⊆ U n := by
    obtain ⟨V,hV,hx⟩ := sub x.2
    obtain ⟨r,hr,s⟩ := nhds_basis_closedBall.mem_iff.mp (hV.op.mem_nhds hx)
    exact ⟨r,hr,hV.comp _ s (isCompact_closedBall _ _)⟩
  choose r r0 hr using pt
  obtain ⟨t,ht⟩ := cC.elim_finite_subcover (fun x : C => ball (x:ℂ) (r x)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (r0 _)⟩
  have all : ∀ᶠ n in atTop, ∀ x ∈ t, closedBall (x:ℂ) (r x) ⊆ U n :=
    (Finset.eventually_all t).mpr fun x _ => hr x
  filter_upwards [all] with n hn x hx
  obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (ht hx)
  exact hn y hy (ball_subset_closedBall m)

lemma Inner.le (h : Inner U V) : V ⊆ kernel U := subset_sUnion_of_mem h

/-! ### Step 2 -/

/-- A zero of a function that has only finitely many zeros is counted. -/
lemma counted {g : ℂ → ℂ} {r : ℝ} (r0 : 0 ≤ r) (d : AnalyticOnNhd ℂ g (closedBall 0 r))
    (nz : ∀ z ∈ sphere (0:ℂ) r, g z ≠ 0) {a : ℂ} (ha : a ∈ closedBall (0:ℂ) r) (e : g a = 0) :
    Hurwitz.Argument.count g (closedBall 0 r) ≠ 0 := by
  have fin := Hurwitz.Argument.finiteZeros r0 d nz
  rw [Hurwitz.Argument.count,dite_eq_left fin]
  apply ne_of_gt
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,fin.mem_toFinset.mpr ⟨ha,e⟩,?_⟩
  have nt : analyticOrderAt g a ≠ ⊤ := fun t => by
    have := d.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      ha (analyticOrderAt_eq_top.mp t)
    have hw := circleMap_mem_sphere (0:ℂ) r0 0
    exact nz _ hw (this (sphere_subset_closedBall hw))
  refine Nat.pos_of_ne_zero fun z => ?_
  have c := Nat.cast_analyticOrderNatAt nt
  rw [z,Nat.cast_zero] at c
  exact (analyticOrderAt_eq_zero.mp c.symm).elim (fun no => no (d a ha)) fun ne => ne e

/-- Compact subsets of the image of the limit lie in the images of the functions. -/
lemma step2 (df : ∀ n, DifferentiableOn ℂ (f n) D) (u : Uniform f F)
    (dF : DifferentiableOn ℂ F D) (iF : InjOn F D) (sub : C ⊆ F '' D) (cC : IsCompact C) :
    ∀ᶠ n in atTop, C ⊆ f n '' D := by
  obtain ⟨-,o,di⟩ := Injective.injective open_D dF iF
  have cK : IsCompact (invFunOn F D '' C) := cC.image_of_continuousOn (di.continuousOn.mono sub)
  obtain ⟨r,rp,r1,hr⟩ : ∃ r, 0 < r ∧ r < 1 ∧ invFunOn F D '' C ⊆ ball 0 r := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact ⟨1/2,by norm_num,by norm_num,by simp⟩
    · obtain ⟨x,hx,mx⟩ := cK.exists_isMaxOn (ne.image _) continuous_norm.continuousOn
      have xD : x ∈ D := by
        obtain ⟨w,hw,rfl⟩ := hx; exact invFunOn_mem (sub hw)
      obtain ⟨r,h1,h2⟩ := exists_between (mem_D.mp xD)
      exact ⟨r,(norm_nonneg _).trans_lt h1,h2,fun y hy => by simpa using (mx hy).trans_lt h1⟩
  have cb : closedBall (0:ℂ) r ⊆ D := closedBall_subset_ball r1
  obtain ⟨m,m0,hm⟩ : ∃ m > 0, ∀ z ∈ sphere (0:ℂ) r, ∀ w ∈ C, m ≤ ‖F z - w‖ := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact ⟨1,one_pos,by simp⟩
    · have cont : ContinuousOn (fun p : ℂ × ℂ => ‖F p.1 - p.2‖) (sphere 0 r ×ˢ C) :=
        ((dF.continuousOn.comp (s := sphere (0:ℂ) r ×ˢ C) continuousOn_fst fun p hp =>
          cb (sphere_subset_closedBall hp.1)).sub continuousOn_snd).norm
      obtain ⟨p,hp,mp⟩ := ((isCompact_sphere (0:ℂ) r).prod cC).exists_isMinOn
        ((NormedSpace.sphere_nonempty.mpr rp.le).prod ne) cont
      refine ⟨‖F p.1 - p.2‖,norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ?_),
        fun z hz w hw => mp (mk_mem_prod hz hw)⟩
      have h1 := hr (mem_image_of_mem _ hp.2)
      rw [← e,iF.leftInvOn_invFunOn (cb (sphere_subset_closedBall hp.1))] at h1
      have h2 := mem_sphere_zero_iff_norm.mp hp.1
      rw [mem_ball_zero_iff] at h1
      linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (u 0 r cb) m m0] with n hn w hw
  have an (g : ℂ → ℂ) (d : DifferentiableOn ℂ g D) :
      AnalyticOnNhd ℂ (fun z => g z - w) (closedBall 0 r) :=
    ((d.sub_const w).analyticOnNhd open_D).mono cb
  have eq := Hurwitz.compare rp (an F dF) (an (f n) (df n)) (fun z hz => by
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,dist_comm]
    exact (hn z (sphere_subset_closedBall hz)).trans_le (hm z hz w hw))
  have pos := counted rp.le (an F dF) (fun z hz => norm_pos_iff.mp (m0.trans_le (hm z hz w hw)))
    (ball_subset_closedBall (hr (mem_image_of_mem _ hw)))
    (sub_eq_zero.mpr (invFunOn_eq (sub hw)))
  rw [eq] at pos
  obtain ⟨z,hz,e⟩ := Hurwitz.hasZero pos
  exact ⟨z,cb hz,sub_eq_zero.mp e⟩

/-! ### Step 3 -/

/-- Small discs along a path from `0` to `w`. -/
lemma corridor (o : IsOpen V) (c : IsConnected V) (z : (0:ℂ) ∈ V) {w : ℂ} (hw : w ∈ V) :
    ∃ W, IsOpen W ∧ IsConnected W ∧ (0:ℂ) ∈ W ∧ w ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ V := by
  obtain ⟨γ,hγ⟩ := (o.isConnected_iff_isPathConnected.mp c).joinedIn 0 z w hw
  have cK : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨δ,δ0,hδ⟩ := cK.exists_cthickening_subset_open o (range_subset_iff.mpr hγ)
  have m0 : (0:ℂ) ∈ range γ := ⟨0,γ.source⟩
  have K : range γ ⊆ thickening δ (range γ) := self_subset_thickening δ0 _
  have cl : closure (thickening δ (range γ)) ⊆ cthickening δ (range γ) :=
    closure_thickening_subset_cthickening _ _
  refine ⟨thickening δ (range γ),isOpen_thickening,⟨⟨0,K m0⟩,?_⟩,K m0,K ⟨1,γ.target⟩,
    cK.cthickening.of_isClosed_subset isClosed_closure cl,cl.trans hδ⟩
  apply isPreconnected_of_forall 0
  intro x hx
  obtain ⟨y,hy,d⟩ := mem_thickening_iff.mp hx
  refine ⟨range γ ∪ ball y δ,union_subset K fun v hv => mem_thickening_iff.mpr ⟨y,hy,hv⟩,
    Or.inl m0,Or.inr d,?_⟩
  exact (isPreconnected_range γ.continuous).union y hy (mem_ball_self δ0)
    (convex_ball y δ).isPreconnected

/-- The derivatives at the centre converge. -/
lemma derivs {V : Set ℂ} {f : ℕ → ℂ → ℂ} (o : IsOpen V) (z : (0:ℂ) ∈ V)
    (d : ∀ n, DifferentiableOn ℂ (f n) V) (t : TendstoLocallyUniformlyOn f F atTop V) :
    Tendsto (fun n => deriv (f n) 0) atTop (𝓝 (deriv F 0)) :=
  (t.deriv (Eventually.of_forall d) o).tendsto_at z

/-- Every domain that belongs to the kernel lies in the image of the limit. -/
lemma step3 (df : ∀ n, DifferentiableOn ℂ (f n) D) (bf : ∀ n, InjOn (f n) D)
    (zf : ∀ n, f n 0 = 0) (u : Uniform f F) (dF : DifferentiableOn ℂ F D)
    (hV : Inner (fun n => f n '' D) V) : V ⊆ F '' D := by
  intro w hw
  obtain ⟨W,oW,cW,zW,wW,kW,sW⟩ := corridor hV.op hV.conn hV.zero hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hV.comp _ sW kW)
  let φ := fun n => N + n
  have mφ : StrictMono φ := fun a b h => Nat.add_lt_add_left h N
  have sub (n) : W ⊆ f (φ n) '' D := subset_closure.trans (hN _ (Nat.le_add_right _ _))
  let g := fun n => invFunOn (f (φ n)) D
  have dg (n) : DifferentiableOn ℂ (g n) W :=
    (Injective.injective open_D (df _) (bf _)).2.2.mono (sub n)
  have mg (n) : MapsTo (g n) W D := fun x hx => invFunOn_mem (sub n hx)
  obtain ⟨ψ,G,mψ,dG,uG⟩ := Montel.montel oW dg fun c r _ hs =>
    ⟨1,fun n z hz => (mem_D.mp (mg n (hs hz))).le⟩
  have lG : TendstoLocallyUniformlyOn (g ∘ ψ) G atTop W := locally oW uG
  have le1 (x) (hx : x ∈ W) : ‖G x‖ ≤ 1 := le_of_tendsto (lG.tendsto_at hx).norm
    (Eventually.of_forall fun n => (mem_D.mp (mg _ hx)).le)
  -- the limit of the inverse functions is not constant
  have lf := locally open_D (u.sub (mφ.comp mψ))
  have one : deriv G 0 * deriv F 0 = 1 := by
    have a := (derivs oW zW (fun n => dg (ψ n)) lG).mul
      (derivs open_D zero_mem (fun n => df (φ (ψ n))) lf)
    refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ?_)
    exact (inverse_deriv (df _) (bf _) (zf _)).2.symm
  have nc : ¬ ∃ b, EqOn G (fun _ => b) W := by
    rintro ⟨b,hb⟩
    have : G =ᶠ[𝓝 0] fun _ => b := hb.eventuallyEq_of_mem (oW.mem_nhds zW)
    rw [this.deriv_eq,deriv_const,zero_mul] at one
    exact zero_ne_one one
  obtain ⟨x,hx,lt⟩ := (Arche.Lessons.ComplexAnalysis.OpenMapping.openImage oW cW dG nc).2 w wW
  have GD : G w ∈ D := mem_D.mpr (lt.trans_le (le1 x hx))
  refine ⟨G w,GD,?_⟩
  have lim := lf.tendsto_comp (dF.continuousOn _ GD) GD
    (tendsto_nhdsWithin_iff.mpr ⟨lG.tendsto_at wW,Eventually.of_forall fun n => mg _ wW⟩)
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => ?_)
  exact (invFunOn_eq (sub (ψ n) wW)).symm

/-- Part (a). -/
lemma partA (hf : ∀ n, Riemann (f n) (U n)) (u : Uniform f F)
    (nc : ¬ ∃ c, ∀ z ∈ D, F z = c) :
    DifferentiableOn ℂ F D ∧ InjOn F D ∧ ConvergesTo U (F '' D) := by
  have l := locally open_D u
  have dF := l.differentiableOn (Eventually.of_forall fun n => (hf n).diff) open_D
  have iF : InjOn F D := ((Hurwitz.hurwitz open_D ((convex_ball _ _).isConnected ⟨0,zero_mem⟩)
    (fun n => (hf n).diff) (fun c r _ s => u c r s)).2 fun n => (hf n).bij.injOn).resolve_right nc
  have F0 : F 0 = 0 := tendsto_nhds_unique (l.tendsto_at zero_mem)
    (tendsto_const_nhds.congr fun n => (hf n).zero.symm)
  refine ⟨dF,iF,fun φ mφ => ?_⟩
  have im : U ∘ φ = fun n => (f ∘ φ) n '' D := funext fun n => (hf (φ n)).bij.image_eq.symm
  rw [im]
  apply Subset.antisymm
  · exact sUnion_subset fun V hV => step3 (fun n => (hf _).diff) (fun n => (hf _).bij.injOn)
      (fun n => (hf _).zero) (u.sub mφ) dF hV
  · apply Inner.le
    exact ⟨(Injective.injective open_D dF iF).2.1,
      ((convex_ball _ _).isConnected ⟨0,zero_mem⟩).image _ dF.continuousOn,⟨0,zero_mem,F0⟩,
      fun C sub cC => step2 (fun n => (hf _).diff) (u.sub mφ) dF iF sub cC⟩

/-! ### Step 4 -/

lemma Riemann.norm {f : ℂ → ℂ} (h : Riemann f V) :
    ‖deriv f 0‖ = (deriv f 0).re ∧ deriv f 0 = ((deriv f 0).re : ℂ) := by
  have e : deriv f 0 = ((deriv f 0).re : ℂ) := Complex.ext (by simp) (by simp [h.im])
  refine ⟨?_,e⟩
  nth_rw 1 [e]
  rw [Complex.norm_real,Real.norm_of_nonneg h.re.le]

/-- The derivatives at the centre are bounded from both sides. -/
lemma step4 (hf : ∀ n, Riemann (f n) (U n)) (hρ : 0 < ρ) (disc : ∀ n, ball (0:ℂ) ρ ⊆ U n)
    (cv : ConvergesTo U W) (ne : W ≠ univ) :
    ∃ M, ∀ n, ρ ≤ (deriv (f n) 0).re ∧ (deriv (f n) 0).re ≤ M := by
  have low (n) : ρ ≤ (deriv (f n) 0).re := by
    rw [← (hf n).norm.1]
    exact schwarz_inverse (hf n).diff (hf n).bij.injOn (hf n).zero hρ
      (by rw [(hf n).bij.image_eq]; exact disc n)
  by_cases b : ∃ M, ∀ n, (deriv (f n) 0).re ≤ M
  · obtain ⟨M,hM⟩ := b
    exact ⟨M,fun n => ⟨low n,hM n⟩⟩
  exfalso
  have fr (k : ℕ) : ∃ᶠ n in atTop, (k:ℝ) ≤ (deriv (f n) 0).re := by
    intro no
    have : IsBoundedUnder (· ≤ ·) atTop fun n => (deriv (f n) 0).re :=
      ⟨k,eventually_map.mpr (no.mono fun n hn => (not_le.mp hn).le)⟩
    obtain ⟨M,hM⟩ := this.bddAbove_range
    exact b ⟨M,fun n => hM (mem_range_self n)⟩
  obtain ⟨φ,mφ,hφ⟩ := extraction_forall_of_frequently fr
  apply ne
  rw [← cv φ mφ]
  refine eq_univ_of_univ_subset (Inner.le ⟨isOpen_univ,isConnected_univ,mem_univ _,fun C _ cC => ?_⟩)
  obtain ⟨R,hR⟩ := cC.isBounded.subset_ball 0
  obtain ⟨N,hN⟩ := exists_nat_ge (4*R)
  filter_upwards [eventually_ge_atTop N] with k hk
  have q := (Quarter.quarter.2.2.2 (f (φ k)) (hf _).diff (hf _).bij.injOn).trans
    (hf (φ k)).bij.image_eq.subset
  rw [(hf _).zero,(hf _).norm.1] at q
  refine hR.trans ((ball_subset_ball ?_).trans q)
  have h1 := hφ k
  have h2 : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
  linarith

/-! ### Step 5 -/

/-- The growth theorem for the normalised bijections. -/
lemma growth {f : ℂ → ℂ} (h : Riemann f V) {z : ℂ} (hz : z ∈ D) :
    ‖f z‖ ≤ (deriv f 0).re * (‖z‖/(1-‖z‖)^2) := by
  have n0 : deriv f 0 ≠ 0 := norm_pos_iff.mp (by rw [h.norm.1]; exact h.re)
  have s : S (fun z => (deriv f 0)⁻¹ * f z) := by
    refine ⟨h.diff.const_mul _,fun z hz w hw e =>
      h.bij.injOn hz hw (mul_left_cancel₀ (inv_ne_zero n0) e),by simp [h.zero],?_⟩
    rw [((h.diff.differentiableAt (nhds_D zero_mem)).hasDerivAt.const_mul _).deriv,
      inv_mul_cancel₀ n0]
  have b := (Distortion.distortion.1 _ s z hz).2.2.2
  rwa [norm_mul,norm_inv,h.norm.1,inv_mul_le_iff₀ h.re] at b

/-- There is only one normalised bijection onto a domain. -/
lemma unique {F G : ℂ → ℂ} (hF : Riemann F W) (hG : Riemann G W) : EqOn F G D := by
  -- the comparison of two such functions
  have compare {F G : ℂ → ℂ} (hF : Riemann F W) (hG : Riemann G W) :
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H D ∧ MapsTo H D D ∧ H 0 = 0 ∧ (∀ z ∈ D, G (H z) = F z) ∧
        deriv G 0 * deriv H 0 = deriv F 0 := by
    have sub (z) (hz : z ∈ D) : F z ∈ G '' D := by
      rw [hG.bij.image_eq]; exact hF.bij.mapsTo hz
    have dH := (Injective.injective open_D hG.diff hG.bij.injOn).2.2.comp hF.diff sub
    have H0 : (invFunOn G D ∘ F) 0 = 0 := by
      simpa [hF.zero] using (inverse_deriv hG.diff hG.bij.injOn hG.zero).1
    have e (z) (hz : z ∈ D) : G ((invFunOn G D ∘ F) z) = F z := invFunOn_eq (sub z hz)
    refine ⟨_,dH,fun z hz => invFunOn_mem (sub z hz),H0,e,?_⟩
    have c := HasDerivAt.comp (0:ℂ) (h₂ := G) (h := invFunOn G D ∘ F)
      (by rw [H0]; exact (hG.diff.differentiableAt (nhds_D zero_mem)).hasDerivAt)
      (dH.differentiableAt (nhds_D zero_mem)).hasDerivAt
    have ev : G ∘ (invFunOn G D ∘ F) =ᶠ[𝓝 0] F := by
      filter_upwards [nhds_D zero_mem] with z hz using e z hz
    exact c.unique ((hF.diff.differentiableAt (nhds_D zero_mem)).hasDerivAt.congr_of_eventuallyEq ev)
  obtain ⟨H,dH,mH,H0,eH,cH⟩ := compare hF hG
  obtain ⟨K,dK,mK,K0,-,cK⟩ := compare hG hF
  have s := Arche.Lessons.ComplexAnalysis.Schwarz.schwarz dH mH H0
  have s' := Arche.Lessons.ComplexAnalysis.Schwarz.schwarz dK mK K0
  have a := congrArg norm cH
  have b := congrArg norm cK
  rw [norm_mul,hF.norm.1,hG.norm.1] at a b
  have eq : (deriv F 0).re = (deriv G 0).re := by
    apply le_antisymm
    · rw [← a]; exact mul_le_of_le_one_right hG.re.le s.2.1
    · rw [← b]; exact mul_le_of_le_one_right hF.re.le s'.2.1
  have n0 : deriv G 0 ≠ 0 := norm_pos_iff.mp (by rw [hG.norm.1]; exact hG.re)
  have H1 : deriv H 0 = 1 := by
    rw [hF.norm.2,eq,← hG.norm.2] at cH
    exact mul_left_cancel₀ n0 (by rw [cH,mul_one])
  obtain ⟨c,-,hc⟩ := s.2.2 (Or.inr (by rw [H1,norm_one]))
  have c1 : c = 1 := by
    have ev : H =ᶠ[𝓝 0] fun z => c * z := by
      filter_upwards [nhds_D zero_mem] with z hz using hc z hz
    rw [ev.deriv_eq] at H1
    simpa using H1
  intro z hz
  rw [← eH z hz,hc z hz,c1,one_mul]

/-- Every subsequence has a subsequence that converges to a normalised bijection onto `W`. -/
lemma select (hf : ∀ n, Riemann (f n) (U n)) (hρ : 0 < ρ) (disc : ∀ n, ball (0:ℂ) ρ ⊆ U n)
    (cv : ConvergesTo U W) (ne : W ≠ univ) {φ : ℕ → ℕ} (mφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (F : ℂ → ℂ), StrictMono ψ ∧ Uniform (f ∘ φ ∘ ψ) F ∧ Riemann F W := by
  obtain ⟨M,hM⟩ := step4 hf hρ disc cv ne
  obtain ⟨ψ,F,mψ,dF,u⟩ := Montel.montel (f := f ∘ φ) open_D (fun n => (hf _).diff)
    fun c r r0 s => by
      obtain ⟨x,hx,mx⟩ := (isCompact_closedBall c r).exists_isMaxOn
        ⟨c,mem_closedBall_self r0.le⟩ continuous_norm.continuousOn
      have x1 := mem_D.mp (s hx)
      refine ⟨M*(1/(1-‖x‖)^2),fun n z hz => (growth (hf (φ n)) (s hz)).trans ?_⟩
      have zx : ‖z‖ ≤ ‖x‖ := mx hz
      have M0 := (hf (φ n)).re.le.trans (hM (φ n)).2
      refine mul_le_mul (hM _).2 ?_ (by positivity) M0
      exact div_le_div₀ zero_le_one (zx.trans x1.le) (pow_pos (by linarith) 2)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have u' : Uniform (f ∘ (φ ∘ ψ)) F := u
  have l := locally open_D u'
  have dl := derivs open_D zero_mem (fun n => (hf _).diff) l
  have re : ρ ≤ (deriv F 0).re := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp dl)
    (Eventually.of_forall fun n => (hM _).1)
  have im : (deriv F 0).im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp dl)
    (tendsto_const_nhds.congr fun n => (hf _).im.symm)
  have nc : ¬ ∃ c, ∀ z ∈ D, F z = c := by
    rintro ⟨c,hc⟩
    have : F =ᶠ[𝓝 0] fun _ => c := by filter_upwards [nhds_D zero_mem] with z hz using hc z hz
    rw [this.deriv_eq,deriv_const,Complex.zero_re] at re
    linarith
  have F0 : F 0 = 0 := tendsto_nhds_unique (l.tendsto_at zero_mem)
    (tendsto_const_nhds.congr fun n => (hf _).zero.symm)
  obtain ⟨-,iF,cF⟩ := partA (U := U ∘ (φ ∘ ψ)) (fun n => hf _) u' nc
  have im' : F '' D = W := (cF id strictMono_id).symm.trans (cv _ (mφ.comp mψ))
  exact ⟨ψ,F,mψ,u',dF,im' ▸ iF.bijOn_image,F0,hρ.trans_le re,im⟩

/-- Part (b). -/
lemma partB (hf : ∀ n, Riemann (f n) (U n)) (hρ : 0 < ρ) (disc : ∀ n, ball (0:ℂ) ρ ⊆ U n)
    (cv : ConvergesTo U W) (ne : W ≠ univ) : ∃ F, Riemann F W ∧ Uniform f F := by
  obtain ⟨-,F,-,-,hF⟩ := select hf hρ disc cv ne strictMono_id
  refine ⟨F,hF,fun c r s => ?_⟩
  by_contra no
  rw [Metric.tendstoUniformlyOn_iff] at no
  push Not at no
  obtain ⟨ε,e0,fr⟩ := no
  obtain ⟨φ,mφ,hφ⟩ := extraction_of_frequently_atTop fr
  obtain ⟨ψ,G,-,uG,hG⟩ := select hf hρ disc cv ne mφ
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (uG c r s) ε e0).exists
  obtain ⟨z,hz,le⟩ := hφ (ψ n)
  have := hn z hz
  rw [unique hG hF (s hz)] at this
  exact not_lt.mpr le this

/-! ### Step 6 -/

/-- Part (c): the inverse functions converge uniformly on compact subsets of the image. The second
step, applied on a small disc around `F⁻¹ w`, puts a neighbourhood of `w` into the image of this disc
under `f n`. So `(f n)⁻¹` and `F⁻¹` both map this neighbourhood into the small disc. -/
lemma partC (hf : ∀ n, Riemann (f n) (U n)) (hF : Riemann F W) (u : Uniform f F) (sub : C ⊆ W)
    (cC : IsCompact C) :
    TendstoUniformlyOn (fun n => invFunOn (f n) D) (invFunOn F D) atTop C := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact cC,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε e0 w hw
  obtain ⟨z,hz,rfl⟩ := hF.bij.surjOn (sub hw)
  obtain ⟨r,r0,hr⟩ := nhds_basis_closedBall.mem_iff.mp (nhds_D hz)
  obtain ⟨δ,δ0,hδ⟩ := exists_between (lt_min r0 (half_pos e0))
  have sD : closedBall z δ ⊆ D :=
    (closedBall_subset_closedBall (hδ.le.trans (min_le_left _ _))).trans hr
  -- the small disc as an image of `D`
  let A : ℂ → ℂ := fun x => z + δ * x
  have mA {x : ℂ} (hx : x ∈ D) : A x ∈ ball z δ := by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg δ0.le]
    exact mul_lt_of_lt_one_right δ0 (mem_D.mp hx)
  have AD : MapsTo A D D := fun x hx => sD (ball_subset_closedBall (mA hx))
  have dA : DifferentiableOn ℂ A D := by fun_prop
  have iA : InjOn A D := fun x _ y _ e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr δ0.ne') (add_left_cancel e)
  have dFA := hF.diff.comp dA AD
  have iFA := hF.bij.injOn.comp iA AD
  have uA : Uniform (fun n => f n ∘ A) (F ∘ A) := fun c s hs =>
    ((u z δ sD).comp A).mono fun x hx => ball_subset_closedBall (mA (hs hx))
  have m0 : F z ∈ (F ∘ A) '' D := ⟨0,zero_mem,by simp [A]⟩
  obtain ⟨η,η0,hη⟩ := nhds_basis_closedBall.mem_iff.mp
    ((Injective.injective open_D dFA iFA).2.1.mem_nhds m0)
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ η0),?_⟩
  -- both inverse functions have values in the small disc
  have val {g : ℂ → ℂ} (ig : InjOn g D) {v : ℂ} (hv : v ∈ (g ∘ A) '' D) :
      invFunOn g D v ∈ ball z δ := by
    obtain ⟨x,hx,rfl⟩ := hv
    rw [comp_apply,ig.leftInvOn_invFunOn (AD hx)]
    exact mA hx
  filter_upwards [step2 (fun n => (hf n).diff.comp dA AD) uA dFA iFA hη
    (isCompact_closedBall _ _)] with n hn v hv
  have a := mem_ball.mp (val hF.bij.injOn (hη hv))
  have b := mem_ball.mp (val (hf n).bij.injOn (hn hv))
  have h := hδ.trans_le (min_le_right _ _)
  linarith [dist_triangle_right (invFunOn F D v) (invFunOn (f n) D v) z]

/-- ana.univalent.caratheodory.proof. The kernel has the defining property. In (a) Rouché puts compact
parts of the limit image into the `U n`, and limits of the inverse functions show that nothing more
belongs to the kernel. In (b) the quarter theorem and the growth theorem give compactness, and
the limit is unique. In (c) the inverse functions are `Function.invFunOn _ D`, and Rouché on small discs
gives their convergence. -/
theorem caratheodory (hρ : 0 < ρ) (disc : ∀ n, ball (0:ℂ) ρ ⊆ U n) :
    Inner U (kernel U) ∧ ∀ f : ℕ → ℂ → ℂ, (∀ n, Riemann (f n) (U n)) →
      (∀ F, Uniform f F → (¬ ∃ c, ∀ z ∈ D, F z = c) → InjOn F D ∧ ConvergesTo U (F '' D)) ∧
      ∀ W, ConvergesTo U W → W ≠ univ → ∃ F, Riemann F W ∧ Uniform f F ∧
        ∀ C ⊆ W, IsCompact C → (∀ᶠ n in atTop, C ⊆ U n) ∧
          TendstoUniformlyOn (fun n => invFunOn (f n) D) (invFunOn F D) atTop C := by
  refine ⟨step1 disc hρ,fun f hf => ⟨fun F u nc => (partA hf u nc).2,fun W cv ne => ?_⟩⟩
  obtain ⟨F,hF,u⟩ := partB hf hρ disc cv ne
  refine ⟨F,hF,u,fun C sub cC => ⟨(step1 disc hρ).comp C ?_ cC,partC hf hF u sub cC⟩⟩
  exact sub.trans (cv id strictMono_id).symm.subset

end Arche.Lessons.Univalent.Kernel
