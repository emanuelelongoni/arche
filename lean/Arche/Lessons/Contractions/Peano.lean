import Mathlib
import Arche.Lessons.Contractions.Picard
import Arche.Lessons.Contractions.ArzelaAscoli
noncomputable section
open Set Filter MeasureTheory Metric Function Topology
namespace Arche.Lessons.Contractions.Peano

open Gronwall Picard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b d r M : ℝ} {p : E} {F : ℝ × E → E}

def past (a d t : ℝ) := max (t-d) a

lemma earlier (hd : 0 < d) {t : ℝ} (ht : t ∈ Icc a b) :
    past a d t ∈ Icc a b ∧ past a d t ≤ t :=
  have h := max_le (sub_le_self t hd.le) ht.1
  ⟨⟨le_max_right _ _,h.trans ht.2⟩,h⟩

def good (a b : ℝ) (p : E) (r : ℝ) (x : ℝ → E) :=
  ContinuousOn x (Icc a b) ∧ MapsTo x (Icc a b) (closedBall p r)

def update (a : ℝ) (p : E) (F : ℝ × E → E) (x : ℝ → E) (t : ℝ) :=
  p + ∫ s in a..t, F (s,x s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma integrand (cf : ContinuousOn F (Icc a b ×ˢ closedBall p r))
    {x : ℝ → E} (hx : good a b p r x) :
    ContinuousOn (fun s => F (s,x s)) (Icc a b) :=
  cf.comp (continuousOn_id.prodMk hx.1) (fun _ hs => ⟨hs,hx.2 hs⟩)

omit [CompleteSpace E] in
lemma variation (cf : ContinuousOn F (Icc a b ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a b, ∀ z ∈ closedBall p r, ‖F (t,z)‖ ≤ M)
    {x : ℝ → E} (hx : good a b p r x) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    dist (update a p F x u) (update a p F x v) ≤ M * |u-v| := by
  have i := integ (integrand cf hx) hu
  have j := integ (integrand cf hx) hv
  unfold update
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_add_adjacent_intervals j
    (j.symm.trans i), add_sub_cancel_left]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have h : s ∈ Icc a b :=
    ⟨(le_min hv.1 hu.1).trans hs.1.le, hs.2.trans (max_le hv.2 hu.2)⟩
  exact bd _ h _ (hx.2 h)

-- Extend the validity of the delayed equation by one time strip at each update.
lemma delayed (hab : a ≤ b) (hr : 0 < r) (hm : 0 < M) (size : M*(b-a) ≤ r)
    (cf : ContinuousOn F (Icc a b ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a b, ∀ z ∈ closedBall p r, ‖F (t,z)‖ ≤ M) (hd : 0 < d) :
    ∃ x, good a b p r x ∧ ∀ t ∈ Icc a b, x t = update a p F x (past a d t) := by
  have strips : ∀ n : ℕ, ∃ x, good a b p r x ∧
      ∀ t ∈ Icc a b, t ≤ a + (n+1 : ℝ)*d → x t = update a p F x (past a d t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => p, ⟨continuousOn_const,fun _ _ => mem_closedBall_self hr.le⟩, ?_⟩
      intro t _ h
      simp [past, max_eq_right (show t-d ≤ a by push_cast at h; linarith),update]
    | succ n ih =>
      obtain ⟨x,hx,eq⟩ := ih
      let y := fun t => update a p F x (past a d t)
      have cu : ContinuousOn (update a p F x) (Icc a b) := fun t ht =>
        ((primitive (integrand cf hx) ht).const_add p).continuousWithinAt
      have cy : ContinuousOn y (Icc a b) :=
        cu.comp (show Continuous (past a d) by unfold past; fun_prop).continuousOn
          (fun _ ht => (earlier hd ht).1)
      have my : MapsTo y (Icc a b) (closedBall p r) := by
        intro t ht
        have h := (earlier hd ht).1
        have v := variation cf bd hx h (left_mem_Icc.mpr hab)
        rw [show update a p F x a = p by simp [update], abs_of_nonneg (sub_nonneg.mpr h.1)] at v
        exact v.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 a) hm.le).trans size)
      refine ⟨y,⟨cy,my⟩,?_⟩
      intro t ht h
      change update a p F x _ = _
      apply congrArg (p + ·)
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (earlier hd ht).1.1]
      intro s hs
      have hst := hs.2.trans (earlier hd ht).2
      have old : s ≤ a + (n+1 : ℝ)*d := by
        apply hs.2.trans
        apply max_le
        · push_cast at h
          linarith
        · exact le_add_of_nonneg_right (by positivity)
      change F (s,x s) = F (s,y s)
      rw [show x s = y s from eq s ⟨hs.1,hst.trans ht.2⟩ old]
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  obtain ⟨x,hx,h⟩ := strips n
  exact ⟨x,hx,fun t ht => h t ht (ht.2.trans (by linarith [(div_lt_iff₀ hd).mp hn]))⟩

omit [CompleteSpace E] in
lemma passIntegral (uc : UniformContinuousOn F (Icc a b ×ˢ closedBall p r))
    {x : ℝ → E} {y : ℕ → ℝ → E} (hx : good a b p r x) (hy : ∀ n, good a b p r (y n))
    (lim : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc a b, dist (x s) (y n s) < ε)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n => update a p F (y n) t) atTop (𝓝 (update a p F x t)) := by
  have speeds : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc a b,
      dist (F (s,x s)) (F (s,y n s)) < ε := by
    intro ε he
    obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
    filter_upwards [lim δ hd] with n hn s hs
    exact h _ ⟨hs,hx.2 hs⟩ _ ⟨hs,(hy n).2 hs⟩
      (by simpa [Prod.dist_eq, max_lt_iff, hd] using hn s hs)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := ε / (|t-a|+1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [speeds d hd] with n hn
  unfold update
  rw [dist_comm, dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
    (integ (integrand uc.continuousOn hx) ht) (integ (integrand uc.continuousOn (hy n)) ht)]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := d) ?_)
  · calc
      _ < d * (|t-a| + 1) := by nlinarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · rw [uIoc_of_le ht.1]
    intro s hs
    rw [← dist_eq_norm]
    exact (hn s ⟨hs.1.le,hs.2.trans ht.2⟩).le

/-- ana.contract.peano.proof. Delayed integrals on the full prescribed interval. -/
theorem peano [ProperSpace E] {c : ℝ} (hc : 0 < c) (hr : 0 < r) (hm : 0 < M)
    (cf : ContinuousOn F (Icc a (a+c) ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a (a+c), ∀ z ∈ closedBall p r, ‖F (t,z)‖ ≤ M) :
    ∃ x, motion a (a + min c (r/M)) p r F x := by
  let b := a + min c (r/M)
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have size : M*(b-a) ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hm]
    unfold b
    rw [add_sub_cancel_left]
    exact min_le_right _ _
  have sub : Icc a b ⊆ Icc a (a+c) := Icc_subset_Icc le_rfl (by unfold b; gcongr; exact min_le_left _ _)
  have cg := cf.mono (Set.prod_mono sub (Subset.refl _))
  have bound := fun t (ht : t ∈ Icc a b) => bd t (sub ht)
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  choose y hy eq using fun n => delayed hab hr hm size cg bound (hd n)
  let Y := fun n (s : Icc a b) => y n s
  have lip (n : ℕ) (s t : Icc a b) : dist (Y n s) (Y n t) ≤ M * dist s t := by
    unfold Y
    rw [eq n s s.property,eq n t t.property]
    apply (variation cg bound (hy n) (earlier (hd n) s.property).1
      (earlier (hd n) t.property).1).trans
    apply mul_le_mul_of_nonneg_left _ hm.le
    change _ ≤ dist s.val t.val
    rw [Real.dist_eq]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [sub_sub_sub_cancel_right])
  let _ : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab⟩⟩
  have all : ∀ n (s : Icc a b), dist (Y n s) p ≤ r := fun n s => (hy n).2 s.property
  obtain ⟨φ,g,hφ,hg⟩ := ArzelaAscoli.extract Y all (by
    intro ε he
    refine ⟨ε/M, div_pos he hm, fun n s t h => (lip n s t).trans ?_⟩
    rw [mul_comm]
    exact ((lt_div_iff₀ hm).mp h).le)
  let x := fun t => g (projIcc a b hab t)
  have val (t) (ht : t ∈ Icc a b) : x t = g ⟨t,ht⟩ := by simp [x,projIcc_of_mem hab ht]
  have hx : good a b p r x := by
    refine ⟨(g.continuous.comp continuous_projIcc).continuousOn,?_⟩
    intro t ht
    rw [val t ht]
    exact isClosed_closedBall.mem_of_tendsto (hg.tendsto_at ⟨t,ht⟩)
      (Eventually.of_forall fun n => (hy (φ n)).2 ht)
  have lim : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc a b, dist (x s) (y (φ n) s) < ε := by
    intro ε he
    filter_upwards [Metric.tendstoUniformly_iff.mp hg ε he] with n hn s hs
    rw [val s hs]
    exact hn ⟨s,hs⟩
  have gap (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖y n t - update a p F (y n) t‖ ≤ M*d n := by
    rw [← dist_eq_norm,eq n t ht]
    obtain ⟨hp,hpt⟩ := earlier (hd n) ht
    apply (variation cg bound (hy n) hp ht).trans
    rw [abs_of_nonpos (sub_nonpos.mpr hpt)]
    apply mul_le_mul_of_nonneg_left _ hm.le
    linarith [show t-d n ≤ past a (d n) t from le_max_left _ _]
  have uc := (isCompact_Icc.prod (isCompact_closedBall p r)).uniformContinuousOn_of_continuous cg
  refine ⟨x,(equation hab cg hx.2).mpr ⟨hx.1,?_⟩⟩
  intro t ht
  have a1 : Tendsto (fun n => y (φ n) t) atTop (𝓝 (x t)) := by
    rw [val t ht]
    exact hg.tendsto_at ⟨t,ht⟩
  have a2 := passIntegral uc hx (fun n => hy (φ n)) lim ht
  have zero : Tendsto (fun n => M*d (φ n)) atTop (𝓝 0) := by
    simpa [d,Function.comp_def] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul M)
  exact sub_eq_zero.mp (tendsto_nhds_unique (a1.sub a2)
    (squeeze_zero_norm (fun n => gap (φ n) t ht) zero))

end Arche.Lessons.Contractions.Peano
