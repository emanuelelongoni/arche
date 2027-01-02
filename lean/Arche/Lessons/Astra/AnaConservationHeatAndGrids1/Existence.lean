import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Order

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Existence
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Passage Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Bounded
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

/-- The game in the notation of the statement. -/
def S (f : State) (L τ : ℝ) (w : State) : State :=
  fun x => (w (x-L*τ) + w (x+L*τ))/2 + (f (w (x-L*τ)) - f (w (x+L*τ)))/(2*L)

def approx (f : State) (L : ℝ) (w : State) (τ x t : ℝ) :=
  ((S f L τ)^[⌊t/τ⌋₊] w) x

lemma same (f : State) (L τ : ℝ) (w : State) (x t : ℝ) :
    approx f L w τ x t = game f L w τ (x,t) := by
  have e : S f L τ = step f L τ := funext fun v => funext fun y => (step_eq f L τ v y).symm
  have j (n : ℕ) : (S f L τ)^[n] w = run f L τ w n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, e, run]
  exact congrFun (j _) x

lemma cell (f : State) (L : ℝ) (w : State) {j : ℕ} (hτ : 0 < τ) (x t : ℝ)
    (a : j*τ ≤ t) (b : t < (j+1)*τ) : approx f L w τ x t = (S f L τ)^[j] w x := by
  have he : ⌊t/τ⌋₊ = j :=
    (Nat.floor_eq_iff (div_nonneg ((show 0 ≤ (j:ℝ)*τ by positivity).trans a) hτ.le)).mpr
      ⟨(le_div_iff₀ hτ).mpr a,(div_lt_iff₀ hτ).mpr b⟩
  rw [approx,he]

lemma iterated (H : Speed f M L) (hw : Data M w) (eu : IsEntropySolution f w u)
    (τ : ℝ) (hR : 0 < R) (hT : 0 < T) :
    (∫ t in (0:ℝ)..T, ∫ x in -R..R, |approx f L w τ x t-u (x,t)|) =
      distBox R T (game f L w τ) u := by
  obtain ⟨B,hB⟩ := eu.bdd
  have hg := game_data H hw τ
  have hi : IntegrableOn (fun p => |game f L w τ p-u p|) (box R T) := by
    apply (integrableOn_const (C := M+B) (fin_box R T)).mono'
      (hg.meas.sub eu.meas).abs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (meas_box R T)] with p hp
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hg.bd p) (hB p hp.2.1))
  rw [IntegrableOn,box,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [distBox,box,Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod_symm _ hi,intervalIntegral.integral_of_le hT.le]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [intervalIntegral.integral_of_le (show -R ≤ R by linarith),same,I]

/-- Existence, bounds, comparison with every bounded measurable start,
convergence of the game for every speed in the statement, and uniqueness.
The last four conclusions are for any representative that is an entropy solution. -/
theorem certificate (hf : ContDiff ℝ 1 f) (hw : Measurable w) (bw : ∀ x, |w x| ≤ M)
    (hl : 0 < L) (bl : ∀ x ∈ Icc (-M) M, |deriv f x| ≤ L) :
    (∃ u, IsEntropySolution f w u) ∧
    ∀ u, IsEntropySolution f w u →
      (∀ a b : ℝ, (∀ᵐ x : ℝ, a ≤ w x ∧ w x ≤ b) →
        ∀ᵐ p ∂volume.restrict Upper, a ≤ u p ∧ u p ≤ b) ∧
      (∀ z : ℝ → ℝ, Measurable z → (∃ B, ∀ x, |z x| ≤ B) → w ≤ᵐ[volume] z →
        ∀ v, IsEntropySolution f z v → u ≤ᵐ[volume.restrict Upper] v) ∧
      (∀ R > 0, ∀ T > 0, Tendsto
        (fun τ => ∫ t in (0:ℝ)..T, ∫ x in -R..R, |approx f L w τ x t-u (x,t)|)
        (𝓝[>] 0) (𝓝 0)) ∧
      (∀ v, IsEntropySolution f w v → u =ᵐ[volume.restrict Upper] v) := by
  have H : Speed f M L := ⟨hf,hl,bl⟩
  have d : Data M w := ⟨hw,bw⟩
  obtain ⟨r,_,er,bd,lim⟩ := existence H d
  refine ⟨⟨r,er⟩,fun u eu => ?_⟩
  have eq := Kruzhkov.unique hf hw ⟨M,bw⟩ er eu
  refine ⟨fun a b e => ?_,?_,fun R hR T hT => ?_,
    fun _ => Kruzhkov.unique hf hw ⟨M,bw⟩ eu⟩
  · filter_upwards [eq,bd a b e] with p hp h using hp ▸ h
  · rintro z hz ⟨B,bz⟩ le v ev
    exact Order.order hf d (show Data B z from ⟨hz,bz⟩) le eu ev
  · exact (lim R hR T hT).congr fun τ =>
      (box_congr eq _ _ _).trans (iterated H d eu τ hR hT).symm

-- At the two limiting transport speeds only one crowd moves.
example (τ : ℝ) (w : State) (x : ℝ) : S id 1 τ w x = w (x-τ) := by
  simp [S]; ring
example (τ : ℝ) (w : State) (x : ℝ) : S (fun a => -a) 1 τ w x = w (x+τ) := by
  simp [S]; ring
example (w : State) (x : ℝ) : approx id 1 w 1 x 1 = w (x-1) := by
  rw [cell id _ _ (j := 1) (by norm_num) _ _ (by norm_num) (by norm_num)]
  simp [S]; ring

/-- Why the closing remark singles out one jump. With interacting jumps
the faster step can leave the data intact. Alternate zero and one on unit intervals. -/
def stripes (x : ℝ) : ℝ := if ⌊x⌋ % 2 = 0 then 1 else 0

lemma stripes_data : Data 1 stripes := by
  have m : Measurable fun n : ℤ => if n % 2 = 0 then (1:ℝ) else 0 :=
    measurable_of_countable _
  exact ⟨m.comp Int.measurable_floor, fun x => by unfold stripes; split <;> norm_num⟩

lemma flip (x : ℝ) : stripes (x+1) = 1-stripes x := by
  unfold stripes
  rw [Int.floor_add_one]
  split_ifs <;> first | norm_num1; done | omega

lemma repeat_two (x : ℝ) : stripes (x+2) = stripes x := by
  rw [show x+2=x+1+1 by ring,flip,flip]
  ring

theorem blur :
    Speed (fun _ => 0) 1 (1/2) ∧ Speed (fun _ => 0) 1 2 ∧
    (∀ x, S (fun _ => 0) (1/2) 1 stripes x = 1/2) ∧
    (∀ x, S (fun _ => 0) 2 1 stripes x = stripes x) := by
  refine ⟨⟨contDiff_const,by norm_num,fun _ _ => by norm_num⟩,
    ⟨contDiff_const,by norm_num,fun _ _ => by norm_num⟩,fun x => ?_,fun x => ?_⟩
  · have e := flip (x-1/2)
    rw [show x-1/2+1=x+1/2 by ring] at e
    unfold S
    rw [mul_one,e]
    ring
  · have e := repeat_two (x-2)
    rw [sub_add_cancel] at e
    unfold S
    rw [mul_one,repeat_two,← e]
    ring

/-- For a single initial jump the width of the intermediate region
really does increase with L. -/
lemma single_jump (f : State) (L τ a b x : ℝ) (h : - (L*τ) ≤ x) (h' : x < L*τ) :
    S f L τ (fun z => if z < 0 then a else b) x = P f L a + N f L b := by
  unfold S
  simp only [ite_eq_left (by linarith : x-L*τ < 0),ite_eq_right (by linarith : ¬ x+L*τ < 0)]
  unfold P N
  ring

/-- The complete first step in the corrected remark. The initial value
at zero is b, which fixes the values at both endpoints. -/
theorem jump_step (f : State) (L τ a b x : ℝ) (hl : 0 < L) (ht : 0 < τ) :
    S f L τ (fun z => if z < 0 then a else b) x =
      if x < -(L*τ) then a else if x < L*τ then P f L a + N f L b else b := by
  have pos := mul_pos hl ht
  split
  · next hx =>
      simp only [S,ite_eq_left (show x-L*τ < 0 by linarith),ite_eq_left (show x+L*τ < 0 by linarith)]
      ring
  · next hx =>
      split
      · next h => exact single_jump f L τ a b x (le_of_not_gt hx) h
      · next h =>
          simp only [S,ite_eq_right (show ¬ x-L*τ < 0 by linarith),ite_eq_right (show ¬ x+L*τ < 0 by linarith)]
          ring

theorem jump_width {L' : ℝ} (hl : 0 < L) (lt : L < L') (ht : 0 < τ) :
    volume.real (Ico (-(L*τ)) (L*τ)) < volume.real (Ico (-(L'*τ)) (L'*τ)) := by
  have h := mul_pos hl ht
  have h' := mul_lt_mul_of_pos_right lt ht
  rw [Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Ico_of_le (by linarith)]
  linarith

/-- One common entropy solution for all admissible positive speeds,
even if the bound on the same initial state is changed. -/
theorem same_limit (H : Speed f M L) (hw : Data M w) :
    ∃ u, IsEntropySolution f w u ∧
      ∀ B L' : ℝ, (∀ x, |w x| ≤ B) → Speed f B L' →
        ∀ R > 0, ∀ T > 0, Tendsto
          (fun τ => ∫ t in (0:ℝ)..T, ∫ x in -R..R, |approx f L' w τ x t-u (x,t)|)
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u, hu⟩ := (certificate H.diff hw.meas hw.bd H.pos H.bound).1
  refine ⟨u, hu, fun B L' b H' => ?_⟩
  exact ((certificate H'.diff hw.meas b H'.pos H'.bound).2 u hu).2.2.1

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Existence
