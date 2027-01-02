import Mathlib
import Arche.Lessons.ConservationLaws.Kruzhkov

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal

abbrev State := ℝ → ℝ
abbrev Field := ℝ × ℝ → ℝ

structure Speed (f : State) (M L : ℝ) : Prop where
  diff : ContDiff ℝ 1 f
  pos : 0 < L
  bound : ∀ a ∈ Icc (-M) M, |deriv f a| ≤ L

structure Data {α : Type} [MeasurableSpace α] (M : ℝ) (u : α → ℝ) : Prop where
  meas : Measurable u
  bd : ∀ p, |u p| ≤ M

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {M B L : ℝ}
variable {u v : α → ℝ}

lemma Data.nonneg [Nonempty α] (h : Data M u) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bd (Classical.arbitrary α))

lemma Data.mem (h : Data M u) (x : α) : u x ∈ Icc (-M) M := abs_le.mp (h.bd x)

lemma Data.weaken (h : Data M u) (e : M ≤ B) : Data B u :=
  ⟨h.meas, fun p => (h.bd p).trans e⟩

lemma Data.pre (h : Data M u) {g : β → α} (e : Measurable g) : Data M (fun x => u (g x)) :=
  ⟨h.meas.comp e,fun _ => h.bd _⟩

lemma Data.comp (h : Data M u) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C, Data C (fun x => g (u x)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C,hg.measurable.comp h.meas,fun x => hC _ (h.mem x)⟩

lemma Data.sub (h : Data M u) (k : Data B v) : Data (M+B) (fun x => u x - v x) :=
  ⟨h.meas.sub k.meas, fun x => (abs_sub _ _).trans (add_le_add (h.bd x) (k.bd x))⟩

lemma Data.gap (h : Data M u) (k : Data B v) : Data (M+B) (fun x => |u x - v x|) :=
  ⟨(h.sub k).meas.abs, fun x => by rw [abs_abs]; exact (h.sub k).bd x⟩

lemma Data.int (h : Data M u) {μ : Measure α} {s : Set α} (fin : μ s ≠ ⊤) : IntegrableOn u s μ :=
  (integrableOn_const (C := M) fin).mono' h.meas.aestronglyMeasurable (ae_of_all _ h.bd)

variable {w z r f : State} {U V : Field} {R T τ : ℝ}

def slice (U : Field) (t : ℝ) := fun x : ℝ => U (x,t)
def I (R : ℝ) := Ioc (-R) R
def box (R T : ℝ) := I R ×ˢ Ioc (0:ℝ) T
def D (R : ℝ) (w z : State) := ∫ x in I R, |w x - z x|
def distBox (R T : ℝ) (U V : Field) := ∫ p in box R T, |U p - V p|

lemma Data.slice (h : Data M U) (t : ℝ) : Data M (slice U t) :=
  h.pre (measurable_id.prodMk measurable_const)

lemma Data.shift (h : Data M w) (y : ℝ) : Data M (fun x => w (x+y)) :=
  h.pre (measurable_id.add_const y)

lemma Data.interval (h : Data M w) (a b : ℝ) : IntervalIntegrable w volume a b :=
  (h.int (s := uIcc a b) (μ := volume) (by simp [uIcc])).intervalIntegrable

lemma Data.intI (h : Data M w) (R : ℝ) : IntegrableOn w (I R) := h.int (by simp [I])

lemma fin_box (R T : ℝ) : volume (box R T) ≠ ⊤ := by
  rw [Measure.volume_eq_prod,box,Measure.prod_prod]
  apply ENNReal.mul_ne_top <;> simp [I]

lemma meas_box (R T : ℝ) : MeasurableSet (box R T) := measurableSet_Ioc.prod measurableSet_Ioc

lemma meas_upper : MeasurableSet Upper := measurableSet_lt measurable_const measurable_snd

lemma D_eq (hR : 0 ≤ R) (w z : State) :
    D R w z = ∫ x in -R..R, |w x-z x| := (intervalIntegral.integral_of_le (by linarith)).symm

lemma D_nn (R : ℝ) (w z : State) : 0 ≤ D R w z := integral_nonneg fun _ => abs_nonneg _

lemma D_symm (R : ℝ) (w z : State) : D R w z = D R z w := by
  unfold D; simp_rw [abs_sub_comm (w _) (z _)]

lemma D_mono (hw : Data M w) (hz : Data B z) {S : ℝ} (e : R ≤ S) : D R w z ≤ D S w z :=
  setIntegral_mono_set ((hw.gap hz).intI _) (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ h => Ioc_subset_Ioc (neg_le_neg e) e h)

lemma D_tri {A : ℝ} (hw : Data M w) (hz : Data B z) (hr : Data A r) (R : ℝ) :
    D R w r ≤ D R w z + D R z r := by
  unfold D
  rw [← integral_add ((hw.gap hz).intI _) ((hz.gap hr).intI _)]
  exact integral_mono ((hw.gap hr).intI _) (((hw.gap hz).intI _).add ((hz.gap hr).intI _))
    (fun x => abs_sub_le _ _ _)

lemma D_bound (hR : 0 ≤ R) {K : ℝ} (h : ∀ x, |w x - z x| ≤ K) :
    D R w z ≤ 2*R*K := by
  apply (le_abs_self _).trans
  apply (norm_setIntegral_le_of_norm_le_const (s := I R) (μ := volume)
    (f := fun x => |w x-z x|) (C := K) (by simp [I]) (fun x _ => by simpa using h x)).trans
  rw [I,Real.volume_real_Ioc_of_le (by linarith)]
  exact le_of_eq (by ring)

lemma distBox_eq (hu : Data M U) (hv : Data B V) (R T : ℝ) :
    distBox R T U V = ∫ t in Ioc (0:ℝ) T, D R (slice U t) (slice V t) := by
  have hi := (hu.gap hv).int (fin_box R T)
  rw [IntegrableOn,box,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [distBox,box,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hi]
  rfl

lemma distBox_nn (R T : ℝ) (U V : Field) : 0 ≤ distBox R T U V :=
  integral_nonneg fun _ => abs_nonneg _

/-- Right and left parts of a state, and the explicit time step. -/
def P (f : State) (L a : ℝ) := (a + f a / L) / 2
def N (f : State) (L a : ℝ) := (a - f a / L) / 2
def step (f : State) (L τ : ℝ) (w : State) : State :=
  fun x => P f L (w (x + -(L*τ))) + N f L (w (x + L*τ))

lemma step_eq (f : State) (L τ : ℝ) (w : State) (x : ℝ) :
    step f L τ w x = (w (x-L*τ) + w (x+L*τ))/2 +
      (f (w (x-L*τ)) - f (w (x+L*τ)))/(2*L) := by
  simp only [step,P,N,sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev]
  ring

def run (f : State) (L τ : ℝ) (w : State) : ℕ → State
  | 0 => w
  | n+1 => step f L τ (run f L τ w n)

def count (τ t : ℝ) := ⌊t / τ⌋₊
def game (f : State) (L : ℝ) (w : State) (τ : ℝ) : Field :=
  fun p => run f L τ w (count τ p.2) p.1

lemma count_le (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) : (count τ t:ℝ)*τ ≤ t :=
  (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le))

lemma count_lt (hτ : 0 < τ) (t : ℝ) : t < (count τ t + 1:ℝ)*τ :=
  (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)

lemma game_step (f : State) (L : ℝ) (w : State) (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    game f L w τ (x,t+τ) = step f L τ (slice (game f L w τ) t) x := by
  have e : count τ (t+τ) = count τ t + 1 := by
    rw [count,add_div,div_self hτ.ne',Nat.floor_add_one (div_nonneg ht hτ.le)]
    rfl
  simp only [game,e,run]
  rfl

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
