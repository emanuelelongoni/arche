import Mathlib
import Arche.Lessons.Potential.Ball
import Arche.Lessons.Potential.Subharmonic
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Arche.Lessons.Potential.MaximumPrinciple
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Subharmonic
variable {n : ℕ} {U : Set (E n)} {v : E n → EReal}

/-- Step 1. If the largest value is a real number `m`, the set where it is taken is open. -/
lemma plateau (op : IsOpen U) (hv : Sub U v) {x : E n} {m : ℝ} (hx : x ∈ U) (e : v x = m)
    (mx : ∀ y ∈ U, v y ≤ m) : ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ ∀ y ∈ ball x r, v y = m := by
  obtain ⟨ρ,p,s,a⟩ := hv.2.2 x hx
  have pr := half_pos p
  have inc : ball x (ρ/2) ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans s
  let _ := nbProb x pr
  have hm : AEMeasurable v (volume.restrict (ball x (ρ/2))) :=
    uscMeas measurableSet_ball (hv.2.1.mono inc)
  have hm' : AEMeasurable v (nb x (ρ/2)) := hm.smul_measure _
  have h : ∀ᵐ y ∂nb x (ρ/2), v y ≤ m :=
    ae_nb ((ae_restrict_mem measurableSet_ball).mono fun y hy => mx y (inc hy))
  have le := a _ pr (by linarith)
  rw [e] at le
  have z := (le_eint_iff hm' h le_rfl).mp le
  have mg : AEMeasurable (fun y => ((m:EReal) - v y).toENNReal) (nb x (ρ/2)) :=
    measurable_ereal_toENNReal.comp_aemeasurable (aemeasurable_const.sub hm')
  rw [sub_self,ENNReal.ofReal_zero,nonpos_iff_eq_zero,lintegral_eq_zero_iff' mg] at z
  have z' : ∀ᵐ y ∂volume.restrict (ball x (ρ/2)), (m:EReal) ≤ v y := by
    have c : volume.restrict (ball x (ρ/2)) ≪ nb x (ρ/2) :=
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
    filter_upwards [c.ae_le z] with y hy
    exact EReal.sub_nonpos.mp (EReal.toENNReal_eq_zero_iff.mp hy)
  refine ⟨ρ/2,pr,inc,fun y hy => le_antisymm (mx y (inc hy)) (not_lt.mp fun l => ?_)⟩
  have near : ∀ᶠ z in 𝓝 y, z ∈ ball x (ρ/2) ∧ v z < m := by
    have q := hv.2.1 y (inc hy) m l
    rw [op.nhdsWithin_eq (inc hy)] at q
    exact (isOpen_ball.eventually_mem hy).and q
  obtain ⟨δ,pd,hd⟩ := Metric.eventually_nhds_iff_ball.mp near
  have null : volume (ball y δ) = 0 := by
    rw [ae_restrict_iff' measurableSet_ball,ae_iff] at z'
    refine measure_mono_null (fun z hz => ?_) z'
    simp only [mem_ofPred_eq,not_imp,not_le]
    exact hd z hz
  exact (measure_ball_pos volume y pd).ne' null

/-- ana.potential.maximum.proof, step 1, part (a). -/
theorem partA (op : IsOpen U) (con : IsPreconnected U) (hv : Sub U v) {x : E n} (hx : x ∈ U)
    (mx : ∀ y ∈ U, v y ≤ v x) : ∀ y ∈ U, v y = v x := by
  by_cases bot : v x = ⊥
  · exact fun y hy => le_antisymm (mx y hy) (bot ▸ bot_le)
  have e : v x = ((v x).toReal : EReal) := (EReal.coe_toReal (hv.1 x hx) bot).symm
  let A := U ∩ {y | v y = v x}
  have oa : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro y hy
    obtain ⟨r,pr,s,h⟩ := plateau op hv hy.1 (hy.2.trans e) (fun z hz => e ▸ mx z hz)
    exact ⟨r,pr,fun z hz => ⟨s hz,(h z hz).trans e.symm⟩⟩
  have sub : U ⊆ A := con.subset_of_closure_inter_subset oa ⟨x,hx,hx,rfl⟩ fun y hy => by
    refine ⟨hy.2,le_antisymm (mx y hy.2) (not_lt.mp fun l => ?_)⟩
    have q := hv.2.1 y hy.2 _ l
    rw [op.nhdsWithin_eq hy.2] at q
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy.1 _ q
    exact (ne_of_lt hz) hz'.2
  exact fun y hy => (sub hy).2

/-- A component of a bounded open set touches the border of the set. -/
lemma touch [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U) {x : E n}
    (hx : x ∈ U) : ∃ p ∈ frontier U, p ∈ closure (connectedComponentIn U x) := by
  let W := connectedComponentIn U x
  have sub : W ⊆ U := connectedComponentIn_subset _ _
  have nw : W ≠ univ := fun h => NoncompactSpace.noncompact_univ
    (isCompact_of_isClosed_isBounded isClosed_univ (h ▸ bd.subset sub))
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨⟨x,mem_connectedComponentIn hx⟩,nw⟩
  have ow : IsOpen W := op.connectedComponentIn
  refine ⟨p,⟨closure_mono sub hp.1,fun i => ?_⟩,hp.1⟩
  have pu := interior_subset i
  have o' : IsOpen (connectedComponentIn U p) := op.connectedComponentIn
  obtain ⟨z,hz,hw⟩ := mem_closure_iff.mp hp.1 _ o' (mem_connectedComponentIn pu)
  refine hp.2 (ow.interior_eq ▸ ?_)
  change p ∈ connectedComponentIn U x
  rw [connectedComponentIn_eq hw,← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn pu

/-- The condition on the border in part (b). -/
def Border (U : Set (E n)) (v : E n → EReal) (M : ℝ) : Prop :=
  ∀ c ∈ frontier U, ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 c, ∀ x ∈ U ∩ W, v x ≤ ((M+ε : ℝ) : EReal)

/-- ana.potential.maximum.proof, step 2, part (b). -/
theorem partB [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U) (hv : Sub U v)
    {M : ℝ} (hb : Border U v M) : ∀ x ∈ U, v x ≤ M := by
  intro y hy
  by_contra! big
  let s := sSup (v '' U)
  have ls : (M:EReal) < s := big.trans_le (le_sSup ⟨y,hy,rfl⟩)
  obtain ⟨k,hk,l1,l2⟩ : ∃ k : ℝ, 0 < k ∧ M < M+k ∧ ((M+k:ℝ):EReal) < s := by
    obtain ⟨q,a,b⟩ := EReal.lt_iff_exists_real_btwn.mp ls
    have a : M < q := by exact_mod_cast a
    exact ⟨q-M,by linarith,by linarith,by simpa using b⟩
  obtain ⟨f,_,lim,hf⟩ := exists_seq_tendsto_sSup (S := v '' U) ⟨_,y,hy,rfl⟩ (OrderTop.bddAbove _)
  choose x hx ex using hf
  obtain ⟨c,hc,φ,mono,lc⟩ := bd.isCompact_closure.tendsto_subseq
    (fun k => subset_closure (hx k))
  have lv : Tendsto (fun k => v (x (φ k))) atTop (𝓝 s) := by
    simp_rw [ex]
    exact lim.comp mono.tendsto_atTop
  have cu : c ∈ U := by
    by_contra hn
    have fr : c ∈ frontier U := ⟨hc,fun i => hn (interior_subset i)⟩
    obtain ⟨W,hW,h⟩ := hb c fr k hk
    refine l2.not_ge (le_of_tendsto lv ?_)
    filter_upwards [lc.eventually hW] with j hj
    exact h _ ⟨hx _,hj⟩
  have top : s ≤ v c := by
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_of_tendsto lv ?_
    have q := hv.2.1 c cu a ha
    rw [op.nhdsWithin_eq cu] at q
    exact (lc.eventually q).mono fun _ h => le_of_lt h
  have mx : ∀ z ∈ U, v z ≤ v c := fun z hz => (le_sSup ⟨z,hz,rfl⟩ : v z ≤ s).trans top
  have es : v c = s := le_antisymm (le_sSup ⟨c,cu,rfl⟩) top
  obtain ⟨p,fp,cp⟩ := touch op bd cu
  have sub : connectedComponentIn U c ⊆ U := connectedComponentIn_subset _ _
  have const := partA op.connectedComponentIn isPreconnected_connectedComponentIn
    (hv.mono op.connectedComponentIn sub) (mem_connectedComponentIn cu) (fun z hz => mx z (sub hz))
  obtain ⟨W,hW,h⟩ := hb p fp k hk
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp cp W hW
  exact l2.not_ge ((es.symm.trans (const z hz').symm).trans_le (h z ⟨sub hz',hz⟩))

/-- In step 3: the difference with a continuous function that is equal to its averages. -/
lemma subHarm {B : Set (E n)} [Nonempty (Fin n)] (op : IsOpen B) (hv : Sub B v) {h : E n → ℝ}
    (hh : Harm B h) : Sub B (fun x => v x - h x) := by
  have ch : ContinuousOn h B := fun x hx => (hh x hx).1.continuousAt.continuousWithinAt
  refine ⟨fun x hx => ?_,?_,fun x hx => ?_⟩
  · have := hv.1 x hx
    change v x - (h x : EReal) ≠ ⊤
    generalize v x = a at *
    induction a with
    | bot => simp
    | top => exact absurd rfl this
    | coe a => exact EReal.coe_ne_top (a - h x)
  · simp_rw [sub_eq_add_neg,← EReal.coe_neg]
    refine hv.2.1.add' ?_ fun x hx => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _))
    exact (continuous_coe_real_ereal.comp_continuousOn ch.neg).upperSemicontinuousOn
  obtain ⟨ρ,p,s,a⟩ := hv.2.2 x hx
  refine ⟨ρ,p,s,fun r hr hs => ?_⟩
  by_cases bot : v x = ⊥
  · simp [bot]
  have inc : closedBall x r ⊆ B := (closedBall_subset_closedBall hs.le).trans s
  have inc' := ball_subset_closedBall.trans inc
  let _ := nbProb x hr
  obtain ⟨M,hM⟩ := upperBound (isCompact_closedBall x r) (hv.2.1.mono inc) fun z hz => hv.1 z (inc hz)
  have hm' : AEMeasurable v (nb x r) :=
    (uscMeas measurableSet_ball (hv.2.1.mono inc')).smul_measure _
  have bd : ∀ᵐ y ∂nb x r, v y ≤ M := ae_nb ((ae_restrict_mem measurableSet_ball).mono
    fun y hy => hM y (ball_subset_closedBall hy))
  have le := a r hr hs
  obtain ⟨i,nb',e⟩ := of_ne_bot hm' bd (fun z => bot (le_bot_iff.mp (z ▸ le)))
  have ih : IntegrableOn h (ball x r) := ((ch.mono inc).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have ih' : Integrable h (nb x r) := ih.smul_measure
    (ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ hr).ne')
  have mean : ∫ y, h y ∂nb x r = h x := nbHarm op hh hr inc
  have ev : eint (nb x r) (fun y => v y - h y) =
      ((∫ y, ((v y).toReal - h y) ∂nb x r : ℝ) : EReal) := by
    refine (eint_congr ?_).trans (eint_real (i.sub ih'))
    filter_upwards [nb',bd] with y c d
    rw [EReal.coe_sub,EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) d) c]
  change _ ≤ eint (nb x r) (fun y => v y - h y)
  rw [ev,integral_sub i ih',mean,EReal.coe_sub]
  change v x ≤ eint (nb x r) v at le
  rw [e] at le
  exact EReal.sub_le_sub le le_rfl

/-- ana.potential.maximum.proof, step 3, part (c). -/
theorem partC [Nonempty (Fin n)] (hv : Sub U v) {a : E n} {r : ℝ} (hr : 0 < r)
    (s : closedBall a r ⊆ U) {h : E n → ℝ} (ch : ContinuousOn h (closedBall a r))
    (hh : Harm (ball a r) h) (le : ∀ x ∈ sphere a r, v x ≤ h x) : ∀ x ∈ ball a r, v x ≤ h x := by
  have d := subHarm isOpen_ball (hv.mono isOpen_ball (ball_subset_closedBall.trans s)) hh
  have q := partB isOpen_ball isBounded_ball d (M := 0) ?_
  · intro x hx
    exact EReal.sub_nonpos.mp (by simpa using q x hx)
  intro c hc ε pe
  rw [frontier_ball _ hr.ne'] at hc
  have cc := sphere_subset_closedBall hc
  have usc : UpperSemicontinuousOn (fun x => v x - h x) (closedBall a r) := by
    simp_rw [sub_eq_add_neg,← EReal.coe_neg]
    refine (hv.2.1.mono s).add' ?_ fun x hx => EReal.continuousAt_add
      (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    exact (continuous_coe_real_ereal.comp_continuousOn ch.neg).upperSemicontinuousOn
  have lt : v c - h c < ((0+ε:ℝ):EReal) := (EReal.sub_nonpos.mpr (le c hc)).trans_lt
    (by exact_mod_cast (by linarith : (0:ℝ) < 0+ε))
  obtain ⟨W,hW,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (usc c cc _ lt)
  exact ⟨W,hW,fun x hx => (h' ⟨hx.2,ball_subset_closedBall hx.1⟩).le⟩

lemma nsInt [Nonempty (Fin n)] (f : S n → ℝ) :
    ∫ θ, f θ ∂ns n = (Pde.PoissonBall.area n)⁻¹ * ∫ θ, f θ ∂σ n := by
  rw [ns,integral_smul_measure,← Pde.PoissonBall.areaEq]
  simp [Measure.real]

/-- The value at the centre is the mean over the border sphere, for a function that is harmonic
inside and only continuous on the closed ball. -/
lemma sphereMean [Nonempty (Fin n)] {h : E n → ℝ} {a : E n} {r : ℝ} (hr : 0 < r)
    (ch : ContinuousOn h (closedBall a r)) (hh : Harm (ball a r) h) :
    ∫ θ : S n, h (a + r • θ.val) ∂ns n = h a := by
  have nθ (θ : S n) : ‖θ.val‖ = 1 := by simp
  have mem {t : ℝ} (h0 : 0 ≤ t) (θ : S n) {s : ℝ} (hs : t ≤ s) : a + t • θ.val ∈ closedBall a s := by
    simpa [dist_eq_norm,norm_smul,nθ,abs_of_nonneg h0] using hs
  let t := fun k : ℕ => r * (1 - 1/((k:ℝ)+2))
  have b (k : ℕ) : 0 < 1/((k:ℝ)+2) ∧ 1/((k:ℝ)+2) < 1 :=
    ⟨by positivity,by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have t0 (k) : 0 < t k := mul_pos hr (by linarith [(b k).2])
  have t1 (k) : t k < r := by unfold t; nlinarith [(b k).1]
  have lt : Tendsto t atTop (𝓝 r) := by
    have l : Tendsto (fun k : ℕ => 1/((k:ℝ)+2)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [t] using (tendsto_const_nhds (x := (1:ℝ))).sub l |>.const_mul r
  have inner (k) : ∫ θ : S n, h (a + t k • θ.val) ∂ns n = h a := by
    have m := (means isOpen_ball hh (t0 k) (closedBall_subset_ball (t1 k))).2
    unfold surface at m
    rw [nsInt,m]
    exact inv_mul_cancel_left₀ Pde.PoissonBall.areaPos.ne' _
  obtain ⟨M,hM⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn ch
  have lim := tendsto_integral_of_dominated_convergence (μ := ns n)
    (F := fun k => fun θ : S n => h (a + t k • θ.val)) (f := fun θ : S n => h (a + r • θ.val))
    (fun _ => M) (fun k => ?_) (integrable_const M)
    (fun k => ae_of_all _ fun θ => hM _ (mem (t0 k).le θ (t1 k).le)) (ae_of_all _ fun θ => ?_)
  · simp_rw [inner] at lim
    exact (tendsto_nhds_unique lim tendsto_const_nhds)
  · exact (ch.comp_continuous (by fun_prop) fun θ => mem (t0 k).le θ (t1 k).le).aestronglyMeasurable
  · have c := ch _ (mem hr.le θ le_rfl)
    refine c.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun k => mem (t0 k).le θ (t1 k).le⟩)
    exact tendsto_const_nhds.add (lt.smul_const _)

/-- In step 4: `sup_z (max (v z) (-k) - k|y-z|)` over the sphere. The cut at `-k` treats a function
that is `-∞` on the whole sphere together with the other ones: there it gives the constant `-k`. -/
def env (K : Set (E n)) (v : E n → EReal) (k : ℕ) (y : E n) : ℝ :=
  ⨆ z : K, ((max (v z) ((-(k:ℝ) : ℝ) : EReal)).toReal - k * dist y z)

section Envelope
variable {K : Set (E n)} {M : ℝ}
lemma cutCoe (hM : ∀ x ∈ K, v x ≤ M) (k : ℕ) (z : K) :
    ((max (v z) ((-(k:ℝ) : ℝ) : EReal)).toReal : EReal) = max (v z) ((-(k:ℝ) : ℝ) : EReal) := by
  refine EReal.coe_toReal ?_ ?_
  · exact (max_lt ((hM z z.2).trans_lt (EReal.coe_lt_top _)) (EReal.coe_lt_top _)).ne
  · exact ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'

lemma cutLe (pM : 0 ≤ M) (hM : ∀ x ∈ K, v x ≤ M) (k : ℕ) (z : K) :
    (max (v z) ((-(k:ℝ) : ℝ) : EReal)).toReal ≤ M := by
  rw [← EReal.coe_le_coe_iff,cutCoe hM]
  exact max_le (hM z z.2) (EReal.coe_le_coe_iff.mpr ((neg_nonpos.mpr k.cast_nonneg).trans pM))

lemma envBdd (pM : 0 ≤ M) (hM : ∀ x ∈ K, v x ≤ M) (k : ℕ) (y : E n) :
    BddAbove (range fun z : K => (max (v z) ((-(k:ℝ) : ℝ) : EReal)).toReal - k * dist y z) := by
  refine ⟨M,?_⟩
  rintro _ ⟨z,rfl⟩
  have : 0 ≤ (k:ℝ) * dist y z := by positivity
  linarith [cutLe pM hM k z]

lemma envCont (pM : 0 ≤ M) (hM : ∀ x ∈ K, v x ≤ M) (ne : K.Nonempty) (k : ℕ) :
    Continuous (env K v k) := by
  let _ : Nonempty K := ne.to_subtype
  refine (LipschitzWith.of_le_add_mul (k : NNReal) fun x y => ciSup_le fun z => ?_).continuous
  have a := le_ciSup (envBdd pM hM k y) z
  have t := mul_le_mul_of_nonneg_left (dist_triangle y x z) (Nat.cast_nonneg (α := ℝ) k)
  rw [dist_comm y x] at t
  simp only [NNReal.coe_natCast]
  change _ ≤ (⨆ z : K, _) + _
  linarith

lemma envGe (pM : 0 ≤ M) (hM : ∀ x ∈ K, v x ≤ M) (k : ℕ) {y : E n} (hy : y ∈ K) :
    v y ≤ env K v k y := by
  have a := le_ciSup (envBdd pM hM k y) ⟨y,hy⟩
  simp only [dist_self,mul_zero,sub_zero] at a
  refine (le_max_left _ _).trans ((cutCoe hM k ⟨y,hy⟩).symm.trans_le ?_)
  exact_mod_cast a

lemma envAnti (pM : 0 ≤ M) (hM : ∀ x ∈ K, v x ≤ M) (ne : K.Nonempty) (y : E n) :
    Antitone fun k => env K v k y := by
  let _ : Nonempty K := ne.to_subtype
  intro j k hj
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  refine ciSup_mono (envBdd pM hM j y) fun z => sub_le_sub ?_
    (mul_le_mul_of_nonneg_right hj' dist_nonneg)
  rw [← EReal.coe_le_coe_iff,cutCoe hM,cutCoe hM]
  exact max_le_max le_rfl (by exact_mod_cast neg_le_neg hj')

lemma envLim (pM : 0 ≤ M) (hM : ∀ x ∈ K, v x ≤ M) (usc : UpperSemicontinuousOn v K)
    {y : E n} (hy : y ∈ K) : Tendsto (fun k => (env K v k y : EReal)) atTop (𝓝 (v y)) := by
  let _ : Nonempty K := ⟨⟨y,hy⟩⟩
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun k => ha.trans_le (envGe pM hM k hy),
    fun a ha => ?_⟩
  obtain ⟨c,c1,c2⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  obtain ⟨δ,pd,hd⟩ := Metric.mem_nhdsWithin_iff.mp (usc y hy c c1)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (-c) ((M-c)/δ))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N:ℝ) ≤ k := by exact_mod_cast hk
  have k1 : -c < k := ((le_max_left _ _).trans_lt hN).trans_le hk'
  have k2 : M - c < k*δ := (div_lt_iff₀ pd).mp (((le_max_right _ _).trans_lt hN).trans_le hk')
  refine lt_of_le_of_lt ?_ c2
  rw [EReal.coe_le_coe_iff]
  refine ciSup_le fun z => ?_
  by_cases near : dist z.val y < δ
  · have q : (max (v z) ((-(k:ℝ) : ℝ) : EReal)).toReal ≤ c := by
      rw [← EReal.coe_le_coe_iff,cutCoe hM]
      exact max_le (le_of_lt (hd ⟨mem_ball.mpr near,z.2⟩)) (EReal.coe_le_coe_iff.mpr (by linarith))
    have : 0 ≤ (k:ℝ) * dist y z := by positivity
    linarith
  have far := mul_le_mul_of_nonneg_left (not_lt.mp near) (Nat.cast_nonneg (α := ℝ) k)
  rw [dist_comm] at far
  linarith [cutLe pM hM k z]
end Envelope

lemma contSub (M : ℝ) : Continuous fun a : EReal => (M:EReal) - a := by
  simp_rw [sub_eq_add_neg]
  rw [continuous_iff_continuousAt]
  intro a
  exact ContinuousAt.comp (f := fun a : EReal => ((M:EReal),-a)) (EReal.continuousAt_add
    (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _)))
    (continuousAt_const.prodMk continuous_neg.continuousAt)

/-- ana.potential.maximum.proof, step 4, the average over a sphere. -/
theorem partDsphere (hn : 2 ≤ n) (hv : Sub U v) {x : E n} {r : ℝ} (hr : 0 < r)
    (s : closedBall x r ⊆ U) : v x ≤ sphAvg v x r := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  by_cases bot : v x = ⊥
  · exact bot ▸ bot_le
  have xm : x ∈ closedBall x r := mem_closedBall_self hr.le
  have ex : v x = ((v x).toReal : EReal) := (EReal.coe_toReal (hv.1 x (s xm)) bot).symm
  let K := sphere x r
  have sK : K ⊆ U := sphere_subset_closedBall.trans s
  have onK (θ : S n) : x + r • θ.val ∈ K := by
    simp [K,norm_smul,abs_of_pos hr]
  have usc := hv.2.1.mono sK
  obtain ⟨M,pM,hx,hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ (v x).toReal ≤ M ∧ ∀ y ∈ K, v y ≤ M := by
    obtain ⟨M,h⟩ := upperBound (isCompact_sphere x r) usc fun y hy => hv.1 y (sK hy)
    exact ⟨max (max 0 (v x).toReal) M,(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      fun y hy => (h y hy).trans (by exact_mod_cast le_max_right _ _)⟩
  have ne : K.Nonempty := ⟨_,onK ⟨e ⟨0,by omega⟩,by simp [S,e]⟩⟩
  let g := fun (k : ℕ) (θ : S n) => env K v k (x + r • θ.val)
  have cg (k) : Continuous (g k) := (envCont pM hM ne k).comp (by fun_prop)
  have ig (k) : Integrable (g k) (ns n) := (cg k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have low (k) : (v x).toReal ≤ ∫ θ, g k θ ∂ns n := by
    obtain ⟨h,ch,hh,bh,_⟩ := Ball.dirichlet hn x hr (g := env K v k) (envCont pM hM ne k).continuousOn
    have c := partC hv hr s ch hh (fun y hy => (envGe pM hM k hy).trans_eq (by rw [bh hy])) x (mem_ball_self hr)
    rw [ex,EReal.coe_le_coe_iff,← sphereMean hr ch hh] at c
    refine c.trans_eq (integral_congr_ae (ae_of_all _ fun θ => bh (onK θ)))
  have uscS : UpperSemicontinuous (fun θ : S n => v (x + r • θ.val)) := by
    have c : Continuous (fun θ : S n => x + r • θ.val) := by fun_prop
    intro θ c' hc
    obtain ⟨W,hW,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (usc _ (onK θ) c' hc)
    exact (c.continuousAt.eventually hW).mono fun τ ht => h ⟨ht,onK τ⟩
  have bd : ∀ᵐ θ ∂ns n, v (x + r • θ.val) ≤ M := ae_of_all _ fun θ => hM _ (onK θ)
  rw [ex]
  refine (le_eint_iff uscS.measurable.aemeasurable bd hx).mpr ?_
  have mc := lintegral_tendsto_of_tendsto_of_monotone (μ := ns n)
    (f := fun k θ => ((M:EReal) - (g k θ : EReal)).toENNReal)
    (F := fun θ => ((M:EReal) - v (x + r • θ.val)).toENNReal) ?_ ?_ ?_
  · refine le_of_tendsto mc (.of_forall fun k => ?_)
    have e : ∫⁻ θ, ((M:EReal) - (g k θ : EReal)).toENNReal ∂ns n =
        ∫⁻ θ, ENNReal.ofReal (M - g k θ) ∂ns n := rfl
    have nn (θ) : 0 ≤ M - g k θ := by
      let _ : Nonempty K := ne.to_subtype
      refine sub_nonneg.mpr (ciSup_le fun z => ?_)
      have : 0 ≤ (k:ℝ) * dist (x + r • θ.val) z := by positivity
      linarith [cutLe pM hM k z]
    have q := ofReal_integral_eq_lintegral_ofReal (f := fun θ => M - g k θ)
      ((integrable_const M).sub (ig k)) (ae_of_all _ nn)
    rw [e,← q]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub (integrable_const M) (ig k)]
    have := low k
    simp only [integral_const,probReal_univ,one_smul]
    linarith
  · intro k
    exact ((measurable_const.sub (cg k).measurable).ennreal_ofReal).aemeasurable
  · refine ae_of_all _ fun θ i j h => EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl ?_)
    exact_mod_cast envAnti pM hM ne _ h
  · refine ae_of_all _ fun θ => ?_
    exact (EReal.continuous_toENNReal.tendsto _).comp
      (((contSub M).tendsto _).comp (envLim pM hM usc (onK θ)))

/-- Polar coordinates for the Lebesgue integral. -/
lemma polarL [Nonempty (Fin n)] {F : E n → ℝ≥0∞} {x : E n} {r : ℝ}
    (hF : AEMeasurable F (volume.restrict (ball x r))) :
    ∫⁻ y in ball x r, F y = ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t^(n-1)) *
      ∫⁻ θ : S n, F (x + t • θ.val) ∂σ n := by
  let g := (ball (0 : E n) r).indicator fun y => F (x + y)
  let H := homeomorphUnitSphereProd (E n)
  let G := fun p => g (H.symm p).val
  have mp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
  have sh : MeasurePreserving (fun y : E n => x + y) (volume.restrict (ball 0 r))
      (volume.restrict (ball x r)) := by
    have q := (measurePreserving_add_left (volume : Measure (E n)) x).restrict_preimage
      (s := ball x r) measurableSet_ball
    rwa [show (fun y : E n => x + y) ⁻¹' ball x r = ball 0 r by ext y; simp] at q
  have mg : AEMeasurable g volume := (aemeasurable_indicator_iff measurableSet_ball).mpr
    (hF.comp_quasiMeasurePreserving sh.quasiMeasurePreserving)
  have mG : AEMeasurable G ((σ n).prod (Measure.volumeIoiPow (Module.finrank ℝ (E n)-1))) := by
    have c : AEMeasurable (fun y : ({0}ᶜ : Set (E n)) => g y.val) (volume.comap Subtype.val) :=
      AEMeasurable.comp_measurable (by
        rw [map_comap_subtypeVal (measurableSet_singleton (0 : E n)).compl]
        exact mg.restrict) measurable_subtypeVal
    exact c.comp_quasiMeasurePreserving
      (MeasurePreserving.symm H.toMeasurableEquiv mp).quasiMeasurePreserving
  have a : ∫⁻ y in ball x r, F y = ∫⁻ y, g y := by
    rw [← sh.lintegral_comp_emb (measurableEmbedding_addLeft x),lintegral_indicator measurableSet_ball]
  have b : ∫⁻ y, g y = ∫⁻ p, G p ∂((σ n).prod (Measure.volumeIoiPow (Module.finrank ℝ (E n)-1))) := by
    rw [← mp.lintegral_comp_emb H.measurableEmbedding]
    have e : ∀ y, G (H y) = g y.val := fun y => by simp [G]
    refine Eq.trans ?_ (lintegral_congr fun y => (e y).symm)
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl g,restrict_compl_singleton]
  rw [a,b,lintegral_prod_symm _ mG]
  have fiber (t : Ioi (0:ℝ)) : ∫⁻ θ : S n, G (θ,t) ∂σ n =
      (Iio r).indicator (fun t => ∫⁻ θ : S n, F (x + t • θ.val) ∂σ n) t.val := by
    have e (θ : S n) : G (θ,t) = if t.val < r then F (x + t.val • θ.val) else 0 := by
      change g (t.val • θ.val) = _
      have h : ‖θ.val‖ = 1 := by simp
      simp [g,indicator,norm_smul,h,abs_of_pos (show 0 < t.val from t.property)]
    simp_rw [e]
    by_cases h : t.val < r <;> simp [indicator,h]
  simp_rw [fiber,finrank_euclideanSpace_fin,Measure.volumeIoiPow]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let k := fun t : ℝ => ENNReal.ofReal (t^(n-1)) *
    (Iio r).indicator (fun t => ∫⁻ θ : S n, F (x + t • θ.val) ∂σ n) t
  have z : ∫⁻ t : Ioi (0:ℝ), k t.val ∂(volume.comap Subtype.val) = ∫⁻ t in Ioi (0:ℝ), k t :=
    lintegral_subtype_comap measurableSet_Ioi k
  refine Eq.trans (b := ∫⁻ t in Ioi (0:ℝ), k t) z ?_
  rw [show Ioo 0 r = Iio r ∩ Ioi 0 by ext; simp [and_comm],← setLIntegral_indicator measurableSet_Iio]
  refine lintegral_congr fun t => ?_
  by_cases h : t < r <;> simp [k,indicator,h]

/-- ana.potential.maximum.proof, step 4, the average over a ball: integrate the bound for the
spheres over the radius. -/
theorem partDball (hn : 2 ≤ n) (hv : Sub U v) {x : E n} {r : ℝ} (hr : 0 < r)
    (s : closedBall x r ⊆ U) : v x ≤ ballAvg v x r := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let _ := nbProb x hr
  by_cases bot : v x = ⊥
  · exact bot ▸ bot_le
  have xm : x ∈ closedBall x r := mem_closedBall_self hr.le
  have ex : v x = ((v x).toReal : EReal) := (EReal.coe_toReal (hv.1 x (s xm)) bot).symm
  have usc := hv.2.1.mono s
  obtain ⟨M,hM⟩ := upperBound (isCompact_closedBall x r) usc fun y hy => hv.1 y (s hy)
  have hx : (v x).toReal ≤ M := by
    have := hM x xm
    rw [ex] at this
    exact_mod_cast this
  have hm : AEMeasurable v (volume.restrict (ball x r)) :=
    uscMeas measurableSet_ball (usc.mono ball_subset_closedBall)
  rw [ex]
  refine (le_eint_iff (μ := nb x r) (hm.smul_measure _) (ae_nb ((ae_restrict_mem measurableSet_ball).mono
    fun y hy => hM y (ball_subset_closedBall hy))) hx).mpr ?_
  let C := ENNReal.ofReal (M - (v x).toReal)
  have inner (t : ℝ) (ht : t ∈ Ioo 0 r) :
      ∫⁻ θ : S n, ((M:EReal) - v (x + t • θ.val)).toENNReal ∂σ n ≤ ∫⁻ _ : S n, C ∂σ n := by
    have inc : closedBall x t ⊆ closedBall x r := closedBall_subset_closedBall ht.2.le
    have onK (θ : S n) : x + t • θ.val ∈ closedBall x t := by
      simp [norm_smul,abs_of_pos ht.1]
    have uscS : UpperSemicontinuous (fun θ : S n => v (x + t • θ.val)) := by
      have c : Continuous (fun θ : S n => x + t • θ.val) := by fun_prop
      intro θ c' hc
      obtain ⟨W,hW,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (usc _ (inc (onK θ)) c' hc)
      exact (c.continuousAt.eventually hW).mono fun τ ht => h ⟨ht,inc (onK τ)⟩
    have d := partDsphere hn hv ht.1 (inc.trans s)
    rw [ex] at d
    have q := (le_eint_iff uscS.measurable.aemeasurable
      (ae_of_all _ fun θ => hM _ (inc (onK θ))) hx).mp d
    rw [ns,lintegral_smul_measure,smul_eq_mul] at q
    have z0 : σ n univ ≠ 0 := by
      intro z
      have := (nsProb (n := n)).measure_univ
      simp [ns,z] at this
    rw [lintegral_const,mul_comm]
    rwa [← ENNReal.div_eq_inv_mul,ENNReal.div_le_iff z0 (measure_ne_top _ _),mul_comm] at q
  have mg : AEMeasurable (fun y => ((M:EReal) - v y).toENNReal) (volume.restrict (ball x r)) :=
    measurable_ereal_toENNReal.comp_aemeasurable (aemeasurable_const.sub hm)
  have tot : ∫⁻ y in ball x r, ((M:EReal) - v y).toENNReal ≤ ∫⁻ _ in ball x r, C := by
    rw [polarL mg,polarL aemeasurable_const]
    exact setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_right (inner t ht) _
  rw [nb,lintegral_smul_measure,smul_eq_mul,← ENNReal.div_eq_inv_mul,
    ENNReal.div_le_iff (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne]
  simpa using tot

/-! ### Step 5: functions with continuous second derivatives -/

/-- Cut off outside a larger ball. -/
lemma extend (op : IsOpen U) {f : E n → ℝ} (hf : ContDiffOn ℝ 2 f U) {x : E n} {r : ℝ}
    (hr : 0 < r) (s : closedBall x r ⊆ U) :
    ∃ R : ℝ, r < R ∧ ball x R ⊆ U ∧ ∃ g : E n → ℝ, ContDiff ℝ 2 g ∧ EqOn g f (ball x R) := by
  obtain ⟨δ,hδ,sub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op s
  rw [cthickening_closedBall hδ.le hr.le] at sub
  let b : ContDiffBump x := ⟨δ/2+r,δ+r,by positivity,by linarith⟩
  refine ⟨δ/2+r,by linarith,(ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans sub,fun z => b z * f z,?_,fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ U
    · exact b.contDiffAt.mul (hf.contDiffAt (op.mem_nhds h))
    have d : δ+r < dist z x := lt_of_not_ge fun a => h (sub (mem_closedBall.mpr a))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_id.dist (continuous_const (y := x))).continuousAt.eventually
      (lt_mem_nhds d)] with y hy
    exact mul_eq_zero_of_left (b.zero_of_le_dist (le_of_lt hy)) _
  simp [b.one_of_mem_closedBall (ball_subset_closedBall hz : z ∈ closedBall x b.rIn)]

variable [Nonempty (Fin n)] {f : E n → ℝ}

/-- The divergence theorem in the ball for one coordinate field. The identity `MeanValue.ibp`
gives the integral of `z_i f` over the ball of radius `s` as the integral of
`(s² - |z|²)/2 · ∂_i f`. Differentiate it with respect to `s`. -/
lemma divergence (hf : ContDiff ℝ 1 f) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    t^(n-1) * ∫ θ : S n, θ.val i * f (t • θ.val) ∂σ n = ∫ y in ball 0 t, D f i y := by
  have c0 := hf.continuous
  have c1 : Continuous (D f i) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have id (s : ℝ) (hs : 0 < s) : ∫ z in ball (0 : E n) s, z i * f z =
      s^2/2 * (∫ z in ball (0 : E n) s, D f i z) - 1/2 * ∫ z in ball (0 : E n) s, ‖z‖^2 * D f i z := by
    have b := ibp (fun y => f (s • y)) (hf.comp (by fun_prop)) i
    have ch (y : E n) : D (fun y => f (s • y)) i y = s * D f i (s • y) := by
      have d := ((hf.differentiable one_ne_zero) (s • y)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul s)
      change fderiv ℝ (f ∘ fun z : E n => s • z) y (e i) = _
      erw [d.fderiv]
      simp [D]
    simp_rw [ch] at b
    rw [fixedScale _ 0 hs,fixedScale _ 0 hs,fixedScale _ 0 hs]
    simp only [zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    have l : ∫ y in B n, (s • y) i * f (s • y) = s * ∫ y in B n, y i * f (s • y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [mul_assoc]
    have k : ∫ y in B n, s * D f i (s • y) * w y = s/2 * (∫ y in B n, D f i (s • y)) -
        1/(2*s) * ∫ y in B n, (s * ‖y‖)^2 * D f i (s • y) := by
      rw [← integral_const_mul,← integral_const_mul,← integral_sub (intB (by fun_prop))
        (intB (by fun_prop))]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have : ‖y‖ ≤ 1 := by simpa using (mem_ball.mp hy).le
      simp only [w,min_eq_left this]
      field_simp
    rw [l,b,k]
    field_simp
  have dl := polarDerivative (fun z : E n => z i * f z) (by fun_prop) ht
  have d2 := polarDerivative (D f i) c1 ht
  have d3 := polarDerivative (fun z : E n => ‖z‖^2 * D f i z) (by fun_prop) ht
  have dq : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have dr := (dq.mul d2).sub (d3.const_mul (1/2))
  have u := dl.unique (dr.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun s hs => id s hs))
  have s3 : surface (fun z : E n => ‖z‖^2 * D f i z) t = t^2 * surface (D f i) t := by
    unfold surface
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp [norm_smul]
  have s1 : surface (fun z : E n => z i * f z) t = t * ∫ θ : S n, θ.val i * f (t • θ.val) ∂σ n := by
    unfold surface
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp [mul_assoc]
  rw [s1,s3] at u
  refine mul_left_cancel₀ ht.ne' ?_
  linear_combination u

/-- Step 5: the derivative of the spherical integral with respect to the radius. -/
lemma surfaceDeriv (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (surface f) ((t^(n-1))⁻¹ * ∫ y in ball 0 t, ∑ i, D (D f i) i y) t := by
  let F := fun (s : ℝ) (θ : S n) => f (s • θ.val)
  have du := hf.differentiable (by decide)
  have cu := hf.continuous_fderiv (by decide)
  have df (s : ℝ) (θ : S n) : HasDerivAt (fun s => F s θ) (fderiv ℝ f (s • θ.val) θ.val) s :=
    (du _).hasFDerivAt.comp_hasDerivAt s (by simpa using (hasDerivAt_id' s).smul_const θ.val)
  have cf : Continuous (fun p : ℝ × S n => fderiv ℝ (fun s => F s p.2) p.1) := by
    simp_rw [fun p : ℝ × S n => (df p.1 p.2).hasFDerivAt.fderiv]
    change Continuous (fun p : ℝ × S n =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (fderiv ℝ f (p.1 • p.2.val) p.2.val))
    fun_prop
  have cF : Continuous (Function.uncurry F) := by
    have := hf.continuous
    unfold Function.uncurry F
    fun_prop
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := σ n) (𝕜 := ℝ)
    (F := F) (univ_mem : univ ∈ 𝓝 t) (isCompact_univ (X := S n))
    MeasurableSet.univ (measure_ne_top _ _) Subset.rfl cF.continuousOn
    (fun θ _ s _ => (df s θ).differentiableAt.differentiableWithinAt) cf.continuousOn
  simp only [Measure.restrict_univ] at h
  have cc : Continuous (fun θ : S n => fderiv ℝ (fun s => F s θ) t) :=
    cf.comp (continuous_const.prodMk continuous_id)
  have ic := cc.integrable_of_hasCompactSupport (μ := σ n) (HasCompactSupport.of_compactSpace _)
  have a := h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply ic 1] at a
  simp only [fun θ => (df t θ).hasFDerivAt.fderiv,ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at a
  have cd (i) : ContDiff ℝ 1 (D f i) := smoothD hf i
  have eq : ∫ θ : S n, fderiv ℝ f (t • θ.val) θ.val ∂σ n =
      (t^(n-1))⁻¹ * ∫ y in ball 0 t, ∑ i, D (D f i) i y := by
    have c (i) := (cd i).continuous
    have c' (i) : Continuous (D (D f i) i) :=
      ((cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    simp_rw [fun θ : S n => expandD (fderiv ℝ f (t • θ.val)) θ.val]
    rw [integral_finsetSum _ (fun i _ => (Continuous.integrable_of_hasCompactSupport
        (show Continuous fun θ : S n => θ.val i * fderiv ℝ f (t • θ.val) (e i) by fun_prop)
        (HasCompactSupport.of_compactSpace _))),
      integral_finsetSum _ (fun i _ => ((c' i).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 t)).mono_set ball_subset_closedBall),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← divergence (cd i) i ht,inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]
    rfl
  rw [← eq]
  exact a

/-- Step 5: the spherical averages of a function with `Δ f ≥ 0` increase with the radius. -/
lemma surfaceMono (hf : ContDiff ℝ 2 f) {R : ℝ}
    (pos : ∀ y ∈ ball (0 : E n) R, 0 ≤ ∑ i, D (D f i) i y) : MonotoneOn (surface f) (Ico 0 R) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 R)
    (surfaceContinuous f hf.continuous).continuousOn ?_ ?_ <;> rw [interior_Ico]
  · exact fun t ht => (surfaceDeriv hf ht.1).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(surfaceDeriv hf ht.1).deriv]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.1.le _))
    (setIntegral_nonneg measurableSet_ball fun y hy => pos y (ball_subset_ball ht.2.le hy))

lemma surfaceAnti (hf : ContDiff ℝ 2 f) {R : ℝ}
    (neg : ∀ y ∈ ball (0 : E n) R, ∑ i, D (D f i) i y < 0) :
    StrictAntiOn (surface f) (Ico 0 R) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 R)
    (surfaceContinuous f hf.continuous).continuousOn ?_
  rw [interior_Ico]
  intro t ht
  rw [(surfaceDeriv hf ht.1).deriv]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr (pow_pos ht.1 _)) ?_
  have cd (i) : Continuous (D (D f i) i) :=
    ((smoothD hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c : Continuous fun y => - ∑ i, D (D f i) i y := by fun_prop
  have p : 0 < ∫ y in ball (0 : E n) t, - ∑ i, D (D f i) i y := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
    · exact (ae_restrict_mem measurableSet_ball).mono fun y hy =>
        (neg_pos.mpr (neg y (ball_subset_ball ht.2.le hy))).le
    · exact (c.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 t)).mono_set ball_subset_closedBall
    refine (measure_ball_pos volume (0 : E n) ht.1).trans_le (measure_mono fun y hy => ⟨?_,hy⟩)
    exact (neg_pos.mpr (neg y (ball_subset_ball ht.2.le hy))).ne'
  rw [integral_neg] at p
  linarith

omit [Nonempty (Fin n)] in
lemma lapShift (f : E n → ℝ) (x y : E n) :
    ∑ i, D (D (fun z => f (x + z)) i) i y = ∑ i, D (D f i) i (x + y) := by
  have a (g : E n → ℝ) (i : Fin n) : D (fun z => g (x + z)) i = fun z => D g i (x + z) := by
    funext z
    simp [D,fderiv_comp_add_left]
  simp_rw [a]

omit [Nonempty (Fin n)] in
lemma ballShift (f : E n → ℝ) (x : E n) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball x r, f y = ∫ y in ball 0 r, f (x + y) := by
  rw [fixedScale f x hr,fixedScale (fun y => f (x + y)) 0 hr]
  simp

/-- ana.potential.maximum.proof, step 5, part (e). -/
theorem partE (op : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Sub U (fun x => (f x : EReal)) ↔ ∀ x ∈ U, 0 ≤ ∑ i, D (D f i) i x := by
  -- Replace `f` near `x` by a function on the whole space, and move `x` to the origin.
  have loc (x : E n) (hx : x ∈ U) : ∃ R : ℝ, 0 < R ∧ ball x R ⊆ U ∧ ∃ g : E n → ℝ, ContDiff ℝ 2 g ∧
      (∀ y ∈ ball (0 : E n) R, g y = f (x + y)) ∧
      ∀ y ∈ ball (0 : E n) R, ∑ i, D (D g i) i y = ∑ i, D (D f i) i (x + y) := by
    obtain ⟨r,hr,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
    obtain ⟨R,hR,sR,g,cg,eg⟩ := extend op hf hr s
    have m (y : E n) (hy : y ∈ ball (0 : E n) R) : x + y ∈ ball x R := by simpa using hy
    refine ⟨R,hr.trans hR,sR,fun y => g (x + y),cg.comp (by fun_prop),fun y hy => eg (m y hy),
      fun y hy => ?_⟩
    rw [lapShift]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ev : g =ᶠ[𝓝 (x + y)] f := eg.eventuallyEq_of_mem (isOpen_ball.mem_nhds (m y hy))
    have d : D g i =ᶠ[𝓝 (x + y)] D f i :=
      (ev.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg (· (e i)) h
    exact congrArg (· (e i)) (d.fderiv_eq (𝕜 := ℝ))
  rw [subReal hf.continuousOn]
  have vol {x : E n} {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  constructor
  · intro h x hx
    by_contra! neg
    obtain ⟨R,pR,sR,g,cg,eg,lg⟩ := loc x hx
    obtain ⟨ρ,pρ,_,a⟩ := h x hx
    have cl : Continuous fun y => ∑ i, D (D g i) i y := by
      have cd (i) : Continuous (D (D g i) i) :=
        ((smoothD cg i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      fun_prop
    have n0 : ∑ i, D (D g i) i 0 < 0 := by
      rw [lg 0 (mem_ball_self pR),add_zero]
      exact neg
    obtain ⟨δ,pδ,hδ⟩ := Metric.eventually_nhds_iff_ball.mp
      (cl.continuousAt.eventually (gt_mem_nhds n0))
    let r := min (min R ρ) δ / 2
    have pm : 0 < min (min R ρ) δ := lt_min (lt_min pR pρ) pδ
    have pr : 0 < r := half_pos pm
    have rm : r < min (min R ρ) δ := half_lt_self pm
    have rR : r < R := rm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have rρ : r < ρ := rm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have rδ : r < δ := rm.trans_le (min_le_right _ _)
    have an := surfaceAnti cg hδ
    have lt : ∫ y in ball (0 : E n) r, g y < ∫ _ in ball (0 : E n) r, g 0 := by
      rw [polar g cg.continuous pr,polar _ continuous_const pr]
      have cs := surfaceContinuous g cg.continuous
      have cs' := surfaceContinuous (fun _ : E n => g 0) continuous_const
      have s0 (t : ℝ) : surface (fun _ : E n => g 0) t = surface g 0 := by simp [surface]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pr
        (by fun_prop) (by fun_prop) (fun t ht => ?_) ⟨r,right_mem_Icc.mpr pr.le,?_⟩
      · rw [s0]
        exact mul_le_mul_of_nonneg_left (an.antitoneOn ⟨le_rfl,pδ⟩ ⟨ht.1.le,ht.2.trans_lt rδ⟩ ht.1.le)
          (pow_nonneg ht.1.le _)
      · rw [s0]
        exact mul_lt_mul_of_pos_left (an ⟨le_rfl,pδ⟩ ⟨pr.le,rδ⟩ pr) (pow_pos pr _)
    have le := a r pr rρ
    have e1 : ∫ y in ball x r, f y = ∫ y in ball (0 : E n) r, g y := by
      rw [ballShift f x pr]
      exact setIntegral_congr_fun measurableSet_ball fun y hy => (eg y (ball_subset_ball rR.le hy)).symm
    have v0 : volume.real (ball x r) = volume.real (ball (0 : E n) r) := by
      rw [volBall x pr,volBall 0 pr]
    rw [nbInt,e1,v0,← div_eq_inv_mul,le_div_iff₀ (vol pr)] at le
    have g0 : g 0 = f x := by simpa using eg 0 (mem_ball_self pR)
    simp only [setIntegral_const,smul_eq_mul,g0] at lt
    linarith
  · intro h x hx
    obtain ⟨R,pR,sR,g,cg,eg,lg⟩ := loc x hx
    refine ⟨R/2,half_pos pR,(closedBall_subset_ball (half_lt_self pR)).trans sR,fun r pr hr => ?_⟩
    have rR : r < R := by linarith
    have mo := surfaceMono cg (R := R) fun y hy => (lg y hy).symm ▸ h _ (sR (by simpa using hy))
    have le : ∫ _ in ball (0 : E n) r, g 0 ≤ ∫ y in ball (0 : E n) r, g y := by
      rw [polar g cg.continuous pr,polar _ continuous_const pr]
      have cs := surfaceContinuous g cg.continuous
      have cs' := surfaceContinuous (fun _ : E n => g 0) continuous_const
      have s0 (t : ℝ) : surface (fun _ : E n => g 0) t = surface g 0 := by simp [surface]
      refine intervalIntegral.integral_mono_on pr.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      rw [s0]
      exact mul_le_mul_of_nonneg_left (mo ⟨le_rfl,pR⟩ ⟨ht.1,ht.2.trans_lt rR⟩ ht.1) (pow_nonneg ht.1 _)
    have e1 : ∫ y in ball x r, f y = ∫ y in ball (0 : E n) r, g y := by
      rw [ballShift f x pr]
      exact setIntegral_congr_fun measurableSet_ball fun y hy => (eg y (ball_subset_ball rR.le hy)).symm
    have v0 : volume.real (ball x r) = volume.real (ball (0 : E n) r) := by
      rw [volBall x pr,volBall 0 pr]
    rw [nbInt,e1,v0,← div_eq_inv_mul,le_div_iff₀ (vol pr)]
    have g0 : g 0 = f x := by simpa using eg 0 (mem_ball_self pR)
    simp only [setIntegral_const,smul_eq_mul,g0] at le
    linarith

omit [Nonempty (Fin n)] in
/-- ana.potential.maximum.proof. All five parts for `n ≥ 2`, an open set `U` and a subharmonic
function `v` in `U` with values in `[-∞,∞)`. -/
theorem maximum (hn : 2 ≤ n) (op : IsOpen U) :
    (∀ v, Sub U v →
      (IsConnected U → ∀ x ∈ U, (∀ y ∈ U, v y ≤ v x) → ∀ y ∈ U, v y = v x) ∧
      (Bornology.IsBounded U → ∀ M : ℝ,
        (∀ c ∈ frontier U, ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 c, ∀ x ∈ U ∩ W, v x ≤ ((M+ε : ℝ) : EReal)) →
        ∀ x ∈ U, v x ≤ M) ∧
      (∀ a r, 0 < r → closedBall a r ⊆ U → ∀ h : E n → ℝ, ContinuousOn h (closedBall a r) →
        Harm (ball a r) h → (∀ x ∈ sphere a r, v x ≤ h x) → ∀ x ∈ ball a r, v x ≤ h x) ∧
      ∀ x r, 0 < r → closedBall x r ⊆ U → v x ≤ sphAvg v x r ∧ v x ≤ ballAvg v x r) ∧
    ∀ f : E n → ℝ, ContDiffOn ℝ 2 f U →
      (Sub U (fun x => (f x : EReal)) ↔ ∀ x ∈ U, 0 ≤ ∑ i, D (D f i) i x) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact ⟨fun v hv => ⟨fun con x hx mx => partA op con.isPreconnected hv hx mx,
    fun bd M hb => partB op bd hv hb,fun a r hr s h ch hh le => partC hv hr s ch hh le,
    fun x r hr s => ⟨partDsphere hn hv hr s,partDball hn hv hr s⟩⟩,fun f hf => partE op hf⟩

end Arche.Lessons.Potential.MaximumPrinciple
