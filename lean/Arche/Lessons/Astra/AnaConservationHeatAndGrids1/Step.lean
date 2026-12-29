import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

lemma split_state (f : State) (L a : ℝ) : P f L a + N f L a = a := by
  unfold P N; ring

lemma order (H : Speed f M L) {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (h : a ≤ b) :
    P f L a ≤ P f L b ∧ N f L a ≤ N f L b := by
  have t := Doubling.f_lip H.diff H.bound (abs_le.mp hb) (abs_le.mp ha)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at t
  have t' : |f b / L - f a / L| ≤ b-a := by
    rw [← sub_div,abs_div,abs_of_pos H.pos,div_le_iff₀ H.pos,mul_comm]
    exact t
  unfold P N
  constructor <;> linarith [(abs_le.mp t').1,(abs_le.mp t').2]

lemma equal_dist (H : Speed f M L) {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |P f L a - P f L b| + |N f L a - N f L b| = |a-b| := by
  rcases le_total a b with h|h
  · obtain ⟨hp,hn⟩ := order H ha hb h
    rw [abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (sub_nonpos.mpr hn),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [split_state f L a,split_state f L b]
  obtain ⟨hp,hn⟩ := order H hb ha h
  rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hn),
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [split_state f L a,split_state f L b]

lemma step_bounds (H : Speed f M L) {a b c d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (h : c ≤ a ∧ a ≤ d) (k : c ≤ b ∧ b ≤ d) :
    c ≤ P f L a + N f L b ∧ P f L a + N f L b ≤ d := by
  rcases le_total a b with h'|h'
  · obtain ⟨hp,hn⟩ := order H ha hb h'
    constructor <;> linarith [split_state f L a,split_state f L b]
  obtain ⟨hp,hn⟩ := order H hb ha h'
  constructor <;> linarith [split_state f L a,split_state f L b]

lemma run_data (H : Speed f M L) (hw : Data M w) (τ : ℝ) (n : ℕ) :
    Data M (run f L τ w n) := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [run]
    constructor
    · have hp : Continuous (P f L) := (continuous_id.add (H.diff.continuous.div_const L)).div_const _
      have hn : Continuous (N f L) := (continuous_id.sub (H.diff.continuous.div_const L)).div_const _
      exact (hp.measurable.comp (ih.shift _).meas).add (hn.measurable.comp (ih.shift _).meas)
    · intro x
      exact abs_le.mpr (step_bounds H (ih.bd _) (ih.bd _) (ih.mem _) (ih.mem _))

theorem game_data (H : Speed f M L) (hw : Data M w) (τ : ℝ) :
    Data M (game f L w τ) := by
  have hm : Measurable (fun z : ℝ × ℕ => run f L τ w z.2 z.1) :=
    measurable_from_prod_countable_left fun n => (run_data H hw τ n).meas
  exact ⟨hm.comp (measurable_fst.prodMk (measurable_snd.div_const τ).nat_floor),
    fun _ => (run_data H hw τ _).bd _⟩

lemma monotone (H : Speed f M L) (hw : Data M w) (hz : Data M z) (e : w ≤ᵐ[volume] z)
    (τ : ℝ) (n : ℕ) : run f L τ w n ≤ᵐ[volume] run f L τ z n := by
  induction n with
  | zero => exact e
  | succ n ih =>
    have hu := run_data H hw τ n
    have hv := run_data H hz τ n
    have sh (d : ℝ) := (measurePreserving_add_right volume d).quasiMeasurePreserving.ae ih
    filter_upwards [sh (-(L*τ)),sh (L*τ)] with x a b
    exact add_le_add (order H (hu.bd _) (hv.bd _) a).1 (order H (hu.bd _) (hv.bd _) b).2

lemma game_order (H : Speed f M L) (hw : Data M w) (hz : Data M z) (e : w ≤ᵐ[volume] z)
    (τ : ℝ) : game f L w τ ≤ᵐ[volume] game f L z τ := by
  have he : ∀ᵐ x, ∀ n : ℕ, run f L τ w n x ≤ run f L τ z n x :=
    ae_all_iff.mpr (monotone H hw hz e τ)
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
  exact hp _

lemma shift_le {g : State} {h d : ℝ} (hg : Data B g) (g0 : ∀ x, 0 ≤ g x)
    (hR : 0 ≤ R) (hd : |d| ≤ h) :
    (∫ x in I R, g (x+d)) ≤ ∫ x in I (R+h), g x := by
  have a : -R ≤ R := by linarith
  rw [I,← intervalIntegral.integral_of_le a,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_mono_set (hg.intI _) (ae_of_all _ g0) (ae_of_all _ fun x hx => ?_)
  exact Ioc_subset_Ioc (by linarith [(abs_le.mp hd).1] : -(R+h) ≤ -R+d)
    (by linarith [(abs_le.mp hd).2]) hx

/-- Step 1, local contraction by shifting the two parts back to their origins. -/
theorem one (H : Speed f M L) (hw : Data M w) (hz : Data M z) (hτ : 0 < τ) (hR : 0 ≤ R) :
    D R (step f L τ w) (step f L τ z) ≤ D (R + L*τ) w z := by
  have hp : Continuous (P f L) := (continuous_id.add (H.diff.continuous.div_const L)).div_const _
  have hn : Continuous (N f L) := (continuous_id.sub (H.diff.continuous.div_const L)).div_const _
  obtain ⟨_,pw⟩ := hw.comp hp
  obtain ⟨_,pz⟩ := hz.comp hp
  obtain ⟨_,nw⟩ := hw.comp hn
  obtain ⟨_,nz⟩ := hz.comp hn
  let A := fun x => |P f L (w x) - P f L (z x)|
  let B := fun x => |N f L (w x) - N f L (z x)|
  have a := pw.gap pz
  have b := nw.gap nz
  have sign : 0 ≤ L*τ := mul_nonneg H.pos.le hτ.le
  calc
    _ ≤ (∫ x in I R, A (x + -(L*τ))) + ∫ x in I R, B (x + L*τ) := by
      rw [← integral_add ((a.shift _).intI _) ((b.shift _).intI _)]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (((a.shift _).intI _).add ((b.shift _).intI _)) (ae_of_all _ fun x => ?_)
      simp only [step]
      rw [add_sub_add_comm]
      exact abs_add_le _ _
    _ ≤ (∫ x in I (R+L*τ), A x) + ∫ x in I (R+L*τ), B x :=
      add_le_add (shift_le a (fun _ => abs_nonneg _) hR (by rw [abs_neg,abs_of_nonneg sign]))
        (shift_le b (fun _ => abs_nonneg _) hR (abs_of_nonneg sign).le)
    _ = _ := by
      rw [← integral_add (a.intI _) (b.intI _)]
      exact integral_congr_ae (ae_of_all _ fun x => equal_dist H (hw.bd x) (hz.bd x))

lemma many (H : Speed f M L) (hw : Data M w) (hz : Data M z) (hτ : 0 < τ) (n : ℕ) (hR : 0 ≤ R) :
    D R (run f L τ w n) (run f L τ z n) ≤ D (R + L * (n * τ)) w z := by
  induction n generalizing R with
  | zero => simp [run]
  | succ n ih =>
    rw [run,run, Nat.cast_succ, show R+L*((n+1:ℝ)*τ) = R+L*τ+L*(n*τ) by ring]
    exact (one H (run_data H hw τ n) (run_data H hz τ n) hτ hR).trans
      (ih (add_nonneg hR (mul_nonneg H.pos.le hτ.le)))

theorem contraction (H : Speed f M L) (hw : Data M w) (hz : Data M z) (hτ : 0 < τ)
    (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) :
    D R (slice (game f L w τ) t) (slice (game f L z τ) t) ≤ D (R+L*T) w z :=
  (many H hw hz hτ (count τ t) hR).trans (D_mono hw hz (by
    gcongr; exact H.pos.le; exact (count_le hτ ht).trans ht'))

def right (f : State) (L k a : ℝ) := (|a-k| + q f a k / L)/2
def left (f : State) (L k a : ℝ) := (|a-k| - q f a k / L)/2

/-- Step 2. When the states straddle k it too is in the speed interval.
On the other two branches use preservation of the interval between a and b. -/
theorem entropy (H : Speed f M L) {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℝ) :
    |P f L a + N f L b - k| ≤ right f L k a + left f L k b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have e : P f L a + N f L b - k = (P f L a - P f L k) + (N f L b - N f L k) := by
    linarith [split_state f L k]
  unfold right left
  rcases le_total a k with x|x <;> rcases le_total b k with y|y
  · have t := (step_bounds H ha hb ⟨ha'.1,x⟩ ⟨hb'.1,y⟩).2
    rw [abs_of_nonpos (sub_nonpos.mpr t),abs_of_nonpos (sub_nonpos.mpr x),
      abs_of_nonpos (sub_nonpos.mpr y), q_of_le x,q_of_le y]
    unfold P N; exact le_of_eq (by ring)
  · have hk := abs_le.mpr ⟨ha'.1.trans x,y.trans hb'.2⟩
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonpos (sub_nonpos.mpr (order H ha hk x).1),
      abs_of_nonneg (sub_nonneg.mpr (order H hk hb y).2),
      abs_of_nonpos (sub_nonpos.mpr x),abs_of_nonneg (sub_nonneg.mpr y), q_of_le x,q_of_ge y]
    unfold P N; exact le_of_eq (by ring)
  · have hk := abs_le.mpr ⟨hb'.1.trans y,x.trans ha'.2⟩
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (order H hk ha x).1),
      abs_of_nonpos (sub_nonpos.mpr (order H hb hk y).2),
      abs_of_nonneg (sub_nonneg.mpr x),abs_of_nonpos (sub_nonpos.mpr y), q_of_ge x,q_of_le y]
    unfold P N; exact le_of_eq (by ring)
  · have t := (step_bounds H ha hb ⟨x,ha'.2⟩ ⟨y,hb'.2⟩).1
    rw [abs_of_nonneg (sub_nonneg.mpr t),abs_of_nonneg (sub_nonneg.mpr x),
      abs_of_nonneg (sub_nonneg.mpr y), q_of_ge x,q_of_ge y]
    unfold P N; exact le_of_eq (by ring)

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step
