import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Runs

variable {Ω : Type*}

/-- The tosses are numbered starting at zero. -/
def block (H : ℕ → Set Ω) (a l : ℕ) := ⋂ i ∈ Finset.Ico a (a+l), H i

def run (H : ℕ → Set Ω) (ω : Ω) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun l => ∃ a, a+l ≤ n ∧ ω ∈ block H a l) n

lemma occurs (H : ℕ → Set Ω) (ω : Ω) (n : ℕ) :
    ∃ a, a+run H ω n ≤ n ∧ ω ∈ block H a (run H ω n) := by
  classical
  unfold run
  exact Nat.findGreatest_spec (P := fun l => ∃ a, a+l ≤ n ∧ ω ∈ block H a l)
    (Nat.zero_le _) ⟨0,by simp,by simp [block]⟩

lemma lower {H : ℕ → Set Ω} {ω : Ω} {a n l : ℕ} (h : a+l ≤ n)
    (hω : ω ∈ block H a l) : l ≤ run H ω n := by
  classical
  unfold run
  exact Nat.le_findGreatest (by omega) ⟨a,h,hω⟩

lemma increasing (H : ℕ → Set Ω) (ω : Ω) : Monotone (run H ω) := by
  intro m n h
  obtain ⟨a,ha,hw⟩ := occurs H ω m
  exact lower (ha.trans h) hw

def miss (H : ℕ → Set Ω) (l : ℕ) : ℕ → Set Ω
  | 0 => univ
  | n+1 => miss H l n ∩ (block H (n*l) l)ᶜ

lemma found {H : ℕ → Set Ω} {ω : Ω} {l n : ℕ} (h : ω ∉ miss H l n) :
    l ≤ run H ω (n*l) := by
  induction n with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [Nat.succ_mul]
    by_cases e : ω ∈ miss H l n
    · exact lower le_rfl (by_contra fun ne => h ⟨e,ne⟩ : ω ∈ block H (n*l) l)
    exact (ih e).trans (increasing H ω (by omega))

private lemma meas_block [MeasurableSpace Ω] {H : ℕ → Set Ω} {a l : ℕ}
    (h : ∀ i ∈ Finset.Ico a (a+l), MeasurableSet (H i)) : MeasurableSet (block H a l) :=
  Finset.measurableSet_biInter _ h

private lemma meas_miss [MeasurableSpace Ω] {H : ℕ → Set Ω} {n l : ℕ}
    (h : ∀ i < n*l, MeasurableSet (H i)) : MeasurableSet (miss H l n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    rw [Nat.succ_mul] at h
    exact (ih (fun i hi => h i (by omega))).inter
      (meas_block (fun i hi => h i (Finset.mem_Ico.mp hi).2)).compl

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Set Ω}

lemma prob_block (ind : iIndepSet H P) (fair : ∀ i, P.real (H i) = 1/2) (a l : ℕ) :
    P.real (block H a l) = (1/2:ℝ)^l := by
  rw [measureReal_def,block,ind.meas_biInter,ENNReal.toReal_prod]
  simp [← measureReal_def,fair]

lemma prob_miss (ind : iIndepSet H P) (meas : ∀ i, MeasurableSet (H i))
    (fair : ∀ i, P.real (H i) = 1/2) (l n : ℕ) :
    P.real (miss H l n) = (1-(1/2:ℝ)^l)^n := by
  induction n with
  | zero => simp [miss]
  | succ n ih =>
    have indep := ind.indep_generateFrom_of_disjoint meas (Iio (n*l)) (Ici (n*l))
      (disjoint_left.mpr fun _ a b => (show _ < n*l from a).not_ge b)
    have eq := (indep.indepSet_of_measurableSet (s := miss H l n) (t := (block H (n*l) l)ᶜ)
      (meas_miss (fun i hi => MeasurableSpace.measurableSet_generateFrom ⟨i,hi,rfl⟩))
      (meas_block (fun i hi => MeasurableSpace.measurableSet_generateFrom
        ⟨i,(Finset.mem_Ico.mp hi).1,rfl⟩)).compl).measure_inter_eq_mul
    rw [miss, measureReal_def,eq,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
      ih,probReal_compl_eq_one_sub (meas_block (fun i _ => meas i)),prob_block ind fair,pow_succ]

private lemma bc (E : ℕ → Set Ω) (f : ℕ → ℝ) (hf : Summable f)
    (h : ∀ i, P.real (E i) ≤ f i) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top hf.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i => ?_)
  simpa [measureReal_def] using ENNReal.ofReal_le_ofReal (h i)
