import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def Tail (P : Measure Ω) (X : Ω → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → P.real {ω | k ≤ X ω} = 1 / k

def cap (b n : ℕ) : ℝ := ↑(min n b : ℕ)

lemma mc (b : ℕ) : Measurable (cap b) := measurable_of_countable _
lemma lp {X : Ω → ℕ} (h : Measurable X) (b : ℕ) : MemLp (cap b ∘ X) 2 P :=
  memLp_of_bounded (a := 0) (b := b)
    (.of_forall fun ω => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (min_le_right ..)⟩)
    ((mc b).comp h).aestronglyMeasurable _

lemma mean {X : Ω → ℕ} (h : Measurable X) (t : Tail P X) (b : ℕ) :
    ∫ ω, cap b (X ω) ∂P = harmonic b := by
  induction b with
  | zero => simp [cap]
  | succ b ih =>
    let s := {ω | b+1 ≤ X ω}
    have ms : MeasurableSet s := measurableSet_le measurable_const h
    have eq (ω) : cap (b+1) (X ω) = cap b (X ω) + s.indicator (1 : Ω → ℝ) ω := by
      by_cases e : b+1 ≤ X ω
      · rw [indicator_of_mem (show ω ∈ s from e), cap, cap,min_eq_right e,min_eq_right (show b ≤ X ω by omega)]; simp
      · rw [indicator_of_notMem (show ω ∉ s from e),cap,cap,min_eq_left (show X ω ≤ b+1 by omega),min_eq_left (show X ω ≤ b by omega),add_zero]
    simp_rw [eq]
    rw [integral_add (f := fun ω => cap b (X ω)) (g := s.indicator (1 : Ω → ℝ))
      ((lp h b).integrable (by norm_num)) ((integrable_const (1 : ℝ)).indicator ms), integral_indicator_one ms, ih,
      t _ (by omega), harmonic_succ]
    simp [one_div]

lemma harm : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  intro n
  exact log_add_one_le_harmonic n

theorem friend {X : Ω → ℕ} (h : Measurable X) (t : Tail P X) :
    (∀ k : ℕ, 0 < k → P.real {ω | X ω = k} = 1 / ((k:ℝ)*(k+1))) ∧
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂P) = ∞ := by
  constructor
  · intro k hk
    have e : {ω | X ω = k} = {ω | k ≤ X ω} \ {ω | k+1 ≤ X ω} := by
      ext; simp; omega
    rw [e,measureReal_sdiff (fun ω hω => le_trans (Nat.le_succ _) hω)
      (measurableSet_le measurable_const h), t k hk, t _ (by omega)]
    push_cast
    field_simp
    ring
  · by_contra ne
    obtain ⟨b,hb⟩ := (harm.eventually_gt_atTop
      (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal).exists
    have e := ofReal_integral_eq_lintegral_ofReal ((lp (P := P) h b).integrable (by norm_num))
      (.of_forall (fun _ => Nat.cast_nonneg _))
    simp only [Function.comp_def,mean h t] at e
    have u : ENNReal.ofReal (harmonic b) ≤ ∫⁻ ω, (X ω : ℝ≥0∞) ∂P := by
      rw [e]
      exact lintegral_mono fun ω => by simp [cap]
    exact hb.not_ge ((ENNReal.ofReal_le_iff_le_toReal ne).mp u)

def avg (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := (∑ i ∈ Finset.range n, Y i ω) / n

def A (X : ℕ → Ω → ℕ) := avg (fun i ω => (X i ω : ℝ))

variable {X : ℕ → Ω → ℕ}

theorem friends_average (h : ∀ i, Measurable (X i)) (t : Tail P (X 0))
    (ind : iIndepFun X P) (id : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => A X n ω) atTop atTop := by
  have aux (b : ℕ) := strong_law_ae_real (fun i => cap b ∘ X i)
    ((lp (P := P) (h 0) b).integrable (by norm_num))
    (fun i j hij => (ind.indepFun hij).comp (mc b) (mc b)) (fun i => (id i).comp (mc b))
  simp only [Function.comp_def,mean (h 0) t] at aux
  filter_upwards [ae_all_iff.mpr aux] with ω hw
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨b,hb⟩ := (harm.eventually_gt_atTop r).exists
  filter_upwards [(hw b).eventually (lt_mem_nhds hb)] with n hn
  exact le_trans (le_of_lt hn) (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (min_le_left (X i ω) b)) (Nat.cast_nonneg _))
#check ENNReal.summable_toReal
#check summable_condensed_iff_of_nonneg
#check Real.not_summable_one_div_natCast
#check Real.not_summable_one_div_natCast_add_one
#check ENNReal.tsum_le_tsum
#check ENNReal.tsum_eq_iSup_nat
