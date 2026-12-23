import Mathlib
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.ContinuousDense

open Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞}

omit [MeasurableSpace X] [BorelSpace X] in
private lemma cutoff {F U : Set X} (hf : IsClosed F) (hu : IsOpen U) (sub : F ⊆ U) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ F, g x = 1) ∧ ∀ x ∉ U, g x = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | nf
  · exact ⟨fun _ => 0,continuous_const,by simp,by simp,by simp⟩
  rcases Uᶜ.eq_empty_or_nonempty with e | nu
  · have : U = univ := by simpa using congrArg (fun s : Set X => sᶜ) e
    exact ⟨fun _ => 1,continuous_const,by simp,by simp,by simp [this]⟩
  have pos (x : X) : 0 < infDist x Uᶜ + infDist x F := by
    by_cases h : x ∈ F
    · exact add_pos_of_pos_of_nonneg ((hu.isClosed_compl.notMem_iff_infDist_pos nu).mp
        (not_not.mpr (sub h))) infDist_nonneg
    exact add_pos_of_nonneg_of_pos infDist_nonneg ((hf.notMem_iff_infDist_pos nf).mp h)
  refine ⟨fun x => infDist x Uᶜ / (infDist x Uᶜ + infDist x F),
    (continuous_infDist_pt _).div ((continuous_infDist_pt _).add (continuous_infDist_pt _))
      (fun x => (pos x).ne'), fun x => ⟨div_nonneg infDist_nonneg (pos x).le,
    (div_le_one (pos x)).mpr (le_add_of_nonneg_right infDist_nonneg)⟩, ?_, ?_⟩
  · intro x hx
    rw [div_eq_iff (pos x).ne',infDist_zero_of_mem hx,add_zero,one_mul]
  · intro x hx
    dsimp only; rw [infDist_zero_of_mem (show x ∈ Uᶜ from hx),zero_div]

private lemma indicatorApprox (hp : p ≠ ∞) (c : ℂ) {A : Set X} (ha : MeasurableSet A)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ g : X → ℂ, eLpNorm (g - A.indicator fun _ => c) p μ ≤ ε ∧
      Continuous g ∧ ∃ b, ∀ x, ‖g x‖ ≤ b := by
  obtain ⟨η,hη,small⟩ := exists_eLpNorm_indicator_le (μ := μ) hp c he
  have hn : (η:ℝ≥0∞)/2 ≠ 0 := (ENNReal.half_pos (ENNReal.coe_pos.mpr hη).ne').ne'
  obtain ⟨F,fa,hf,ef⟩ := ha.exists_isClosed_sdiff_lt (measure_ne_top μ _) hn
  obtain ⟨U,au,hu,_,eu⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top μ _) hn
  have err : μ (U \ F) ≤ η := by
    calc
      _ ≤ μ ((U \ A) ∪ (A \ F)) := measure_mono (by grind)
      _ ≤ _ := (measure_union_le _ _).trans ((add_le_add eu.le ef.le).trans_eq
        (ENNReal.add_halves _))
  obtain ⟨g,hg,r,one,zero⟩ := cutoff hf hu (fa.trans au)
  have bd (x) : ‖g x • c‖ ≤ ‖c‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (r x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (r x).2
  refine ⟨fun x => g x • c,?_,hg.smul continuous_const,‖c‖,bd⟩
  refine le_trans (eLpNorm_mono
    ((hg.smul (continuous_const (y := c))).aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator ha)) ?_)
    (small _ err (hu.measurableSet.diff hf.measurableSet).nullMeasurableSet)
  intro x
  simp only [Pi.sub_apply]
  by_cases a : x ∈ A
  · by_cases f : x ∈ F
    · simp [a,one x f]
    simp only [indicator_of_mem a,indicator_of_mem (show x ∈ U \ F from ⟨au a,f⟩)]
    rw [show g x • c - c = (g x-1) • c by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith [(r x).2] : g x-1 ≤ 0)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(r x).1])
  · by_cases u : x ∈ U
    · simpa [a,u,show x ∉ F from mt (@fa x) a] using bd x
    simp [a,zero x u]

/-- ana.measure.continuous-dense.proof, bounded continuous approximation. -/
theorem approximate (hp : p ≠ ∞) (_hp1 : 1 ≤ p) {f : X → ℂ} (hf : MemLp f p μ)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ g : X → ℂ, eLpNorm (f-g) p μ < ε ∧ Continuous g ∧ ∃ b, ∀ x, ‖g x‖ ≤ b := by
  obtain ⟨δ,hd,de⟩ := exists_between he
  obtain ⟨g,hg,h⟩ := hf.induction_dense hp
    (fun g => Continuous g ∧ ∃ b, ∀ x, ‖g x‖ ≤ b)
    (fun c _ ha _ _ e => indicatorApprox hp c ha e)
    (by
      rintro u v ⟨hu,b,hb⟩ ⟨hv,d,hd'⟩
      exact ⟨hu.add hv,b+d,fun x => (norm_add_le _ _).trans (add_le_add (hb x) (hd' x))⟩)
    hd.ne'
  exact ⟨g,hg.trans_lt de,h⟩

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
local notation "T" => AddCircle (1:ℝ)
local notation "P" => @AddCircle.haarAddCircle 1 (Fact.mk one_pos)

/-- ana.measure.continuous-dense.proof, finite wave sums on the circle. -/
theorem waves (hp : p ≠ ∞) (hp1 : 1 ≤ p) {f : T → ℂ} (hf : MemLp f p P)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ w ∈ Submodule.span ℂ (range (@AddCircle.fourier 1)), eLpNorm (f - ⇑w) p P < ε := by
  obtain ⟨δ,_,hd,de⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have d := ENNReal.ofReal_pos.mp hd
  obtain ⟨g,hg,hc,_⟩ := approximate hp hp1 hf
    (ENNReal.ofReal_pos.mpr (half_pos d))
  let G : C(T,ℂ) := ⟨g,hc⟩
  let V := Submodule.span ℂ (range (@AddCircle.fourier 1))
  have mem : G ∈ closure (↑V : Set C(T,ℂ)) := by
    change G ∈ V.topologicalClosure
    rw [show V.topologicalClosure = ⊤ from AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨w,hw,dist⟩ := Metric.mem_closure_iff.mp mem _ (half_pos d)
  rw [dist_eq_norm] at dist
  have bound : eLpNorm (g - ⇑w) p P ≤ ENNReal.ofReal (δ/2) := by
    simpa using eLpNorm_le_of_ae_bound (p := p) (μ := P)
      (hc.sub w.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ((G-w).norm_coe_le_norm x).trans dist.le)
  refine ⟨w,hw,?_⟩
  rw [← sub_add_sub_cancel f g ⇑w]
  refine (eLpNorm_add_le hp1).trans_lt ((add_le_add hg.le bound).trans_lt ?_)
  rw [← ENNReal.ofReal_add (half_pos d).le (half_pos d).le, add_halves]
  exact de
