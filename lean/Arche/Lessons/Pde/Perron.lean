import Mathlib
import Arche.Lessons.Pde.PerronLift

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Pde.Perron
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.Shared Arche.Lessons.Pde.PerronLift
open Arche.Lessons.Pde.PoissonBall (pot potSmooth lapPot p)

/-- ana.pde.perron.proof, Step 4. The boundary estimate needs only compactness,
continuity and the strict positivity of the barrier off its contact point. -/
theorem boundaryEstimate {X : Type*} [TopologicalSpace X] {S : Set X}
    (k : IsCompact S) {b : X} (hb : b ∈ S) {g w : X → ℝ}
    (cg : ContinuousOn g S) (cw : ContinuousOn w S)
    (zero : w b = 0) (pos : ∀ x ∈ S, x ≠ b → 0 < w x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, |g x - g b| ≤ ε + K * w x := by
  let f := fun x => |g x - g b|
  have cf : ContinuousOn f S := (cg.sub continuousOn_const).abs
  obtain ⟨p,hp,m⟩ := k.exists_isMaxOn ⟨b,hb⟩ cf
  let A := S ∩ f ⁻¹' Ici ε
  have ka : IsCompact A := cf.upperSemicontinuousOn.isCompact_inter_preimage_Ici k ε
  by_cases h : A.Nonempty
  · obtain ⟨q,hq,l⟩ := ka.exists_isMinOn h (cw.mono inter_subset_left)
    have ne : q ≠ b := by
      intro eq
      have bad : ε ≤ f q := hq.2
      simp [f,eq,he.not_ge] at bad
    have d := pos q hq.1 ne
    have kp : 0 ≤ f p / w q := div_nonneg (abs_nonneg _) d.le
    refine ⟨_,kp,fun x hx => ?_⟩
    by_cases small : f x < ε
    · have nn : 0 ≤ w x := by
        by_cases e : x = b
        · simp [e,zero]
        exact (pos x hx e).le
      exact small.le.trans (le_add_of_nonneg_right (mul_nonneg kp nn))
    have low : w q ≤ w x := l (show x ∈ A from ⟨hx,show ε ≤ f x from le_of_not_gt small⟩)
    have upper : f p ≤ f p / w q * w x := by
      calc
        f p = f p / w q * w q := (div_mul_cancel₀ _ d.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left low kp
    exact (m hx).trans (upper.trans (le_add_of_nonneg_left he.le))
  · refine ⟨0,le_rfl,fun x hx => ?_⟩
    have small : f x < ε := lt_of_not_ge fun H => h ⟨x,hx,H⟩
    simpa [f] using small.le

variable {n : ℕ} {U : Set (E n)} {g v w : E n → ℝ} {a b c x : E n} {R M : ℝ}

/-- A barrier at `b`: continuous on the closure, zero at `b`, positive elsewhere,
and at least its average over each small sphere around a point of `U`. -/
structure Barrier (U : Set (E n)) (b : E n) (w : E n → ℝ) : Prop where
  cont : ContinuousOn w (closure U)
  zero : w b = 0
  pos : ∀ x ∈ closure U, x ≠ b → 0 < w x
  le : ∀ x ∈ U, ∀ᶠ r in 𝓝[>] 0, mean w x r ≤ w x

/-- The set `𝒮` of the subharmonic functions that are at most `g` on the border. -/
def Below (U : Set (E n)) (g v : E n → ℝ) := Sub U v ∧ ∀ z ∈ frontier U, v z ≤ g z

/-- The least upper bound of `𝒮`. -/
def top (U : Set (E n)) (g : E n → ℝ) (x : E n) := sSup {t | ∃ v, Below U g v ∧ v x = t}

variable [Nonempty (Fin n)]

lemma belowLe (op : IsOpen U) (bd : Bornology.IsBounded U) (hv : Below U g v)
    (hM : ∀ z ∈ frontier U, g z ≤ M) (hx : x ∈ closure U) : v x ≤ M :=
  maximum op bd hv.1 (fun z hz => (hv.2 z hz).trans (hM z hz)) x hx

lemma leTop (op : IsOpen U) (bd : Bornology.IsBounded U) (hv : Below U g v)
    (hM : ∀ z ∈ frontier U, g z ≤ M) (hx : x ∈ closure U) : v x ≤ top U g x :=
  le_csSup ⟨M,by rintro _ ⟨w,hw,rfl⟩; exact belowLe op bd hw hM hx⟩ ⟨v,hv,rfl⟩

lemma approach (op : IsOpen U) (bd : Bornology.IsBounded U) (hv : Below U g v)
    (hM : ∀ z ∈ frontier U, g z ≤ M) (hx : x ∈ closure U) :
    ∃ s : ℕ → E n → ℝ, (∀ k, Below U g (s k)) ∧ Tendsto (fun k => s k x) atTop (𝓝 (top U g x)) := by
  obtain ⟨t,_,lim,mem⟩ := exists_seq_tendsto_sSup
    (S := {t | ∃ v, Below U g v ∧ v x = t}) ⟨_,v,hv,rfl⟩
    ⟨M,by rintro _ ⟨w,hw,rfl⟩; exact belowLe op bd hw hM hx⟩
  choose s hs eq using mem
  exact ⟨s,hs,by simp only [eq]; exact lim⟩

/-- ana.pde.perron.proof, Step 3. Replace a sequence in `𝒮` by the lifts of its
running maxima. It then increases and is harmonic in the ball. -/
lemma improve (hn : 2 ≤ n) (op : IsOpen U) (hR : 0 < R) (sub : closedBall a R ⊆ U)
    {s : ℕ → E n → ℝ} (hs : ∀ k, Below U g (s k)) :
    ∃ V : ℕ → E n → ℝ, (∀ k, Below U g (V k)) ∧ (∀ k, Harm (ball a R) (V k)) ∧
      (∀ x ∈ closure U, Monotone fun k => V k x) ∧ ∀ k x, s k x ≤ V k x := by
  let m : ℕ → E n → ℝ := fun k => Nat.rec (s 0) (fun k f z => max (f z) (s (k+1) z)) k
  have hm (k) : Below U g (m k) := by
    induction k with
    | zero => exact hs 0
    | succ k ih => exact ⟨maxSub op ih.1 (hs (k+1)).1,
        fun z hz => max_le (ih.2 z hz) ((hs (k+1)).2 z hz)⟩
  have sm (k) (x) : s k x ≤ m k x := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  choose V hV using fun k => liftExists hn (hm k).1.cont hR sub
  refine ⟨V,fun k => ⟨(hV k).sub op (hm k).1 hR sub,fun z hz => ?_⟩,fun k => (hV k).harm,
    fun x hx => monotone_nat_of_le_succ fun k => ?_,
    fun k x => (sm k x).trans ((hV k).above (hm k).1 hR sub x)⟩
  · rw [(hV k).off z fun h => ?_]
    · exact (hm k).2 z hz
    rw [op.frontier_eq] at hz
    exact hz.2 (sub (ball_subset_closedBall h))
  exact (hV k).mono (hV (k+1)) hR sub (fun _ _ => le_max_left _ _) x hx

/-- ana.pde.perron.proof, Step 3. The least upper bound is harmonic. -/
theorem topHarm (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U) (hv : Below U g v)
    (hM : ∀ z ∈ frontier U, g z ≤ M) : Harm U (top U g) := by
  intro a ha
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds ha)
  have ca := mem_ball_self (x := a) hR
  have cl {x} (hx : x ∈ ball a R) : x ∈ closure U :=
    subset_closure (sub (ball_subset_closedBall hx))
  -- the limit of an improved sequence
  have run {s : ℕ → E n → ℝ} (hs : ∀ k, Below U g (s k)) :
      ∃ (V : ℕ → E n → ℝ) (h : E n → ℝ), (∀ k, Below U g (V k)) ∧ (∀ k x, s k x ≤ V k x) ∧
        Harm (ball a R) h ∧ (∀ x ∈ ball a R, Tendsto (fun k => V k x) atTop (𝓝 (h x))) ∧
        ∀ x ∈ ball a R, h x ≤ top U g x := by
    obtain ⟨V,bV,harm,mono,above⟩ := improve hn op hR sub hs
    obtain ⟨h,hh,lim⟩ := increasing hn hR harm (fun x hx => mono x (cl hx)) (M := M)
      (fun x hx k => belowLe op bd (bV k) hM (cl hx))
    exact ⟨V,h,bV,above,hh,lim,fun x hx => le_of_tendsto' (lim x hx) fun k =>
      leTop op bd (bV k) hM (cl hx)⟩
  obtain ⟨s,hs,ls⟩ := approach op bd hv hM (cl ca)
  obtain ⟨V,h,bV,sV,hh,lim,low⟩ := run hs
  have ea : h a = top U g a :=
    le_antisymm (low a ca) (le_of_tendsto_of_tendsto' ls (lim a ca) fun k => sV k a)
  refine harmCongr isOpen_ball hh (fun y hy => ?_) a ca
  obtain ⟨t,ht,lt⟩ := approach op bd hv hM (cl hy)
  obtain ⟨V',h',_,sV',hh',lim',low'⟩ := run (s := fun k z => max (V k z) (t k z))
    fun k => ⟨maxSub op (bV k).1 (ht k).1,fun z hz => max_le ((bV k).2 z hz) ((ht k).2 z hz)⟩
  have le (x) (hx : x ∈ ball a R) : h x ≤ h' x :=
    le_of_tendsto_of_tendsto' (lim x hx) (lim' x hx) fun k => (le_max_left _ _).trans (sV' k x)
  have ey : h' y = top U g y := le_antisymm (low' y hy)
    (le_of_tendsto_of_tendsto' lt (lim' y hy) fun k => (le_max_right _ _).trans (sV' k y))
  have za : h' a - h a = 0 :=
    sub_eq_zero.mpr (le_antisymm ((low' a ca).trans_eq ea.symm) (le a ca))
  have q := ((Harnack.harnack hn).1 a R (h'-h) (Maximum.harmSub hh' hh isOpen_ball)
    (fun z hz => sub_nonneg.mpr (le z hz)) y hy).2
  rw [show (h'-h) a = 0 from za,mul_zero] at q
  rw [← ey]
  exact le_antisymm (sub_nonpos.mp q) (le y hy)

/-- ana.pde.perron.proof, Step 4. The estimate by the barrier. -/
lemma squeeze (op : IsOpen U) (bd : Bornology.IsBounded U) (hw : Barrier U b w)
    (hM : ∀ z ∈ frontier U, g z ≤ M) {ε K : ℝ} (pK : 0 ≤ K)
    (est : ∀ z ∈ frontier U, |g z - g b| ≤ ε + K * w z) (hx : x ∈ U) :
    |top U g x - g b| ≤ ε + K * w x := by
  have minus {v : E n → ℝ} (hv : Sub U v) : Sub U (fun z => v z - K * w z) := by
    have cK : ContinuousOn (fun z => K * w z) (closure U) := continuousOn_const.mul hw.cont
    refine ⟨hv.cont.sub cK,fun x hx => ?_⟩
    filter_upwards [near op hx,hv.le x hx,hw.le x hx] with r h l k
    rw [meanSub h.1.le (restr hv.cont h.2) (restr cK h.2),meanMul]
    exact sub_le_sub l (mul_le_mul_of_nonneg_left k pK)
  have low : Below U g (fun z => (g b - ε) - K * w z) :=
    ⟨minus (constSub _),fun z hz => by linarith [(abs_le.mp (est z hz)).1]⟩
  have l := leTop op bd low hM (subset_closure hx)
  have u : top U g x ≤ g b + ε + K * w x := by
    refine csSup_le ⟨_,_,low,rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    have m := maximum op bd (minus hv.1) (m := g b + ε) (fun z hz => by
      linarith [(abs_le.mp (est z hz)).2,hv.2 z hz]) x (subset_closure hx)
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- ana.pde.perron.proof, Step 4. Existence of the solution. -/
theorem existence (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (bar : ∀ b ∈ frontier U, ∃ w, Barrier U b w) (cg : ContinuousOn g (frontier U)) :
    ∃ u : E n → ℝ, ContinuousOn u (closure U) ∧ Harm U u ∧ EqOn u g (frontier U) := by
  classical
  have kF : IsCompact (frontier U) :=
    bd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M,hM⟩ := kF.exists_bound_of_continuousOn cg
  have up (z) (hz : z ∈ frontier U) : g z ≤ M := (le_abs_self _).trans (hM z hz)
  have lo : Below U g (fun _ => -M) :=
    ⟨constSub _,fun z hz => (abs_le.mp (hM z hz)).1⟩
  let u := fun x => if x ∈ U then top U g x else g x
  have on : EqOn u (top U g) U := fun x hx => ite_eq_left hx
  have off (x) (hx : x ∉ U) : u x = g x := ite_eq_right hx
  have hu : Harm U u := harmCongr op (topHarm hn op bd lo up) on
  refine ⟨u,fun b hb => ?_,hu,fun z hz => off z (by
    rw [op.frontier_eq] at hz
    exact hz.2)⟩
  by_cases bU : b ∈ U
  · exact (hu b bU).1.continuousAt.continuousWithinAt
  have bF : b ∈ frontier U := by
    rw [op.frontier_eq]
    exact ⟨hb,bU⟩
  obtain ⟨w,hw⟩ := bar b bF
  rw [Metric.continuousWithinAt_iff']
  intro ε pe
  obtain ⟨K,pK,est⟩ := boundaryEstimate kF bF cg (hw.cont.mono frontier_subset_closure) hw.zero
    (fun x hx => hw.pos x (frontier_subset_closure hx)) (half_pos pe)
  have lim : Tendsto (fun x => ε/2 + K * w x) (𝓝[closure U] b) (𝓝 (ε/2)) := by
    simpa [hw.zero] using ((hw.cont b hb).tendsto.const_mul K).const_add (ε/2)
  filter_upwards [lim.eventually (gt_mem_nhds (half_lt_self pe)),self_mem_nhdsWithin] with x hx cx
  rw [Real.dist_eq,off b bU]
  refine lt_of_le_of_lt ?_ hx
  by_cases xU : x ∈ U
  · rw [on xU]
    exact squeeze op bd hw up pK est xU
  rw [off x xU]
  exact est x (by rw [op.frontier_eq]; exact ⟨cx,xU⟩)

omit [Nonempty (Fin n)] in
/-- ana.pde.perron.proof, Step 5. The radial potential increases with the distance. -/
lemma potLt (hn : 2 ≤ n) (hb : 0 < ‖b-c‖) (h : ‖b-c‖ < ‖x-c‖) : pot c b < pot c x := by
  have s : ‖b-c‖^2 < ‖x-c‖^2 := pow_lt_pow_left₀ h hb.le two_ne_zero
  have q : 0 < ‖b-c‖^2 := by positivity
  unfold pot
  split_ifs with z
  · exact Real.log_lt_log q s
  have ng : p n + 1 < 0 := by
    refine lt_of_le_of_ne ?_ z
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold p
    linarith
  exact (div_lt_div_right_of_neg ng).mpr (Real.rpow_lt_rpow_of_neg q s ng)

/-- ana.pde.perron.proof, Step 5. A ball outside gives a barrier. -/
theorem outside (hn : 2 ≤ n) (op : IsOpen U) (hb : b ∈ frontier U) (hR : 0 < R)
    (touch : closedBall c R ∩ closure U = {b}) : ∃ w, Barrier U b w := by
  have bB : b ∈ closedBall c R ∩ closure U := touch ▸ mem_singleton b
  have db : ‖b-c‖ = R := by
    rw [← dist_eq_norm]
    refine le_antisymm bB.1 (le_of_not_gt fun lt => ?_)
    obtain ⟨y,yB,yU⟩ := mem_closure_iff_nhds.mp bB.2 _ (isOpen_ball.mem_nhds (mem_ball.mpr lt))
    have e : y = b := by
      have : y ∈ closedBall c R ∩ closure U := ⟨ball_subset_closedBall yB,subset_closure yU⟩
      rwa [touch] at this
    rw [op.frontier_eq] at hb
    exact hb.2 (e ▸ yU)
  have far (x) (hx : x ∈ closure U) (ne : x ≠ b) : R < ‖x-c‖ := by
    rw [← dist_eq_norm]
    refine lt_of_not_ge fun le => ne ?_
    have : x ∈ closedBall c R ∩ closure U := ⟨le,hx⟩
    rwa [touch] at this
  have nc (x) (hx : x ∈ closure U) : x ≠ c := by
    rintro rfl
    by_cases e : x = b
    · rw [← e,sub_self,norm_zero] at db
      exact hR.ne db
    have := far x hx e
    rw [sub_self,norm_zero] at this
    exact this.not_gt hR
  have cp : ContinuousOn (pot c) (closure U) :=
    fun x hx => (potSmooth (nc x hx)).continuousAt.continuousWithinAt
  have hp : Harm U (pot c) := fun x hx =>
    ⟨(potSmooth (nc x (subset_closure hx))).of_le (by decide),lapPot (nc x (subset_closure hx))⟩
  refine ⟨fun x => pot c x - pot c b,cp.sub continuousOn_const,sub_self _,
    fun x hx ne => sub_pos.mpr (potLt hn (db ▸ hR) (db ▸ far x hx ne)),fun x hx => ?_⟩
  filter_upwards [near op hx] with r h
  rw [meanSub h.1.le (restr cp h.2) continuousOn_const,meanConst,meanHarm op hp h.1 h.2]

omit [Nonempty (Fin n)] in
/-- ana.pde.perron.proof. Dirichlet's problem: (a) barriers at all points of the
border give exactly one solution, (b) a ball outside gives a barrier. -/
theorem perron (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    ((∀ b ∈ frontier U, ∃ w, Barrier U b w) → ∀ g : E n → ℝ, ContinuousOn g (frontier U) →
      ∃ u : E n → ℝ, (ContinuousOn u (closure U) ∧ Harm U u ∧ EqOn u g (frontier U)) ∧
        ∀ u', ContinuousOn u' (closure U) → Harm U u' → EqOn u' g (frontier U) →
          EqOn u' u (closure U)) ∧
    (∀ b ∈ frontier U, ∀ (c : E n) (R : ℝ), 0 < R → closedBall c R ∩ closure U = {b} →
      ∃ w, Barrier U b w) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine ⟨fun bar g cg => ?_,fun b hb c R hR touch => outside hn op hb hR touch⟩
  obtain ⟨u,cu,hu,eu⟩ := existence hn op bd bar cg
  exact ⟨u,⟨cu,hu,eu⟩,fun u' cu' hu' eu' => (Maximum.uniqueness op bd ne).1 u' u cu' cu hu' hu
    fun z hz => (eu' hz).trans (eu hz).symm⟩

end Arche.Lessons.Pde.Perron
