import Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Rare
open Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def time (k : ℕ) := 2^(k+1)

lemma above (k : ℕ) : k < time k := (Nat.lt_two_pow_self).trans
  (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self k))

lemma growth : StrictMono time := fun _ _ h =>
  pow_lt_pow_right₀ (by decide) (Nat.add_lt_add_right h _)

/-- At time n the sum includes precisely the payoffs at dates 2,4,8,... up to n. -/
def total (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, if time k ≤ n then Y k ω else 0

def average (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := total Y n ω / n

omit [MeasurableSpace Ω] in
lemma jump (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    total Y (time k) ω = total Y (time k - 1) ω + Y k ω := by
  let n := time k
  have hn : k < n := above k
  have e : total Y (time k - 1) ω =
      ∑ j ∈ Finset.range n, if time j ≤ n-1 then Y j ω else 0 := by
    conv_rhs => rw [show n = n-1+1 by omega,Finset.sum_range_succ]
    have f := above (n-1)
    simp [Nat.sub_add_cancel (show 1 ≤ n by omega), f.not_ge,total,n]
  rw [e]
  have z : Y k ω = ∑ j ∈ Finset.range n, if k = j then Y j ω else 0 := by
    simp [Finset.mem_range.mpr hn]
  conv_rhs => rhs; rw [z]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with l|rfl|r
  · have h : time j ≤ n-1 := by have : time j < n := growth l; omega
    simp [l.ne',h, (growth l).le]
  · simp [show ¬time j ≤ n-1 by unfold n at *;omega]
  · have h : n < time j := growth r
    simp [r.ne, (growth r).not_ge, show ¬ time j ≤ n-1 by omega]

def weight (n k : ℕ) : ℝ := if time k ≤ n then time k else 0

lemma wnn (n k) : 0 ≤ weight n k := by unfold weight;split <;> positivity

lemma mass (n m : ℕ) : (∑ k ∈ Finset.range m, weight n k) ≤ 2*n ∧
    (∑ k ∈ Finset.range m, weight n k) ≤ time m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have q : (time (m+1) : ℝ) = 2*time m := by unfold time;push_cast;ring
    by_cases h : time m ≤ n
    · rw [show weight n m = time m by simp [weight,h]]
      have h' : (time m:ℝ) ≤ n := by exact_mod_cast h
      constructor <;> linarith
    · rw [show weight n m = 0 by simp [weight,h]]
      exact ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) (time m)]⟩

def expected (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, weight n k * (1/((k:ℝ)+1))

lemma limit : Tendsto (fun n : ℕ => expected n / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun ε he => ?_⟩
  · exact .of_forall fun n => ha.trans_le (div_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (wnn n i) (by positivity)) (by positivity))
  · obtain ⟨M,hM⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
    have l := tendsto_const_nhds (x := (time M:ℝ)) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,
      l.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with n hm hn h
    have up : expected n ≤ time M + (2*n:ℝ)*(ε/4) := by
      have aux (k : ℕ) : weight n k * (1/((k:ℝ)+1)) ≤
          (if k < M then weight n k else 0) + weight n k*(ε/4) := by
        split
        · exact le_add_of_le_of_nonneg
            (mul_le_of_le_one_right (wnn n k) (one_div_le_one_div_of_le (by norm_num)
              (by simp : (1:ℝ) ≤ k+1) |>.trans (by norm_num)))
            (mul_nonneg (wnn n k) (by positivity))
        · rename_i hk
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left
            ((one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ)+1)
              (by gcongr;omega)).trans hM.le) (wnn n k)
      refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => aux i)).trans ?_
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_mul]
      have eq : (Finset.range n).filter (· < M) = Finset.range M := by
        ext; simp; omega
      rw [eq]
      exact add_le_add (mass n M).2 (mul_le_mul_of_nonneg_right (mass n n).1 (by positivity))
    rw [div_lt_iff₀ (by positivity)] at h ⊢
    linarith

variable {Y : ℕ → Ω → ℝ}

lemma probable (h : ∀ i, Measurable (Y i))
    (chance : ∀ i, P.real {ω | |Y i ω| = time i} = 1/((i:ℝ)+1))
    (support : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ |Y i ω| = time i) :
    TendstoInMeasure P (average Y) atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε he
  have lim := limit.div_const ε
  rw [zero_div] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let s := fun k => {ω | |Y k ω| = time k}
  let Z := fun k ω => weight n k * (s k).indicator (1 : Ω → ℝ) ω
  have ms (k) : MeasurableSet (s k) := measurableSet_eq_fun (h k).abs measurable_const
  have iz (k) : Integrable (Z k) P :=
    ((integrable_const (1:ℝ)).indicator (ms k)).const_mul _
  have mn (k) : (∫ ω, Z k ω ∂P) = weight n k * (1/((k:ℝ)+1)) := by
    unfold Z
    rw [integral_const_mul,integral_indicator_one (ms k),chance k]
  have nn (ω : Ω) : 0 ≤ ∑ k ∈ Finset.range n, Z k ω :=
    Finset.sum_nonneg fun k _ => mul_nonneg (wnn _ _) (indicator_nonneg (fun _ _ => by simp) _)
  have u := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall nn)
    (integrable_finsetSum _ fun i _ => iz i) (ε*n)
  rw [integral_finsetSum _ (fun i _ => iz i)] at u
  simp_rw [mn] at u
  rw [le_div_iff₀ he,le_div_iff₀ (by positivity)]
  apply le_trans _ u
  rw [mul_assoc,mul_comm _ (ε * (n:ℝ))]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (by positivity)
  filter_upwards [ae_all_iff.mpr support] with ω hw hω
  change ε ≤ ‖average Y n ω - 0‖ at hω
  rw [sub_zero,Real.norm_eq_abs,average,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),
    le_div_iff₀ (by positivity)] at hω
  refine hω.trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  have e : |Y i ω| = (time i:ℝ) * (s i).indicator (1 : Ω → ℝ) ω := by
    rcases hw i with a|a
    · have k : 0 < time i := Nat.zero_lt_of_lt (above i)
      simp [s,a,k.ne']; exact_mod_cast k.ne
    · rw [indicator_of_mem (show ω ∈ s i from a),a];simp
  dsimp only [Z,weight]
  split <;> simp [e]

lemma unsettled (h : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (chance : ∀ i, P.real {ω | |Y i ω| = time i} = 1/((i:ℝ)+1)) :
    ∀ᵐ ω ∂P, ¬ ∃ l, Tendsto (fun n => average Y n ω) atTop (𝓝 l) := by
  let s := fun k => {x : ℝ | |x| = time k}
  have ms (i) : MeasurableSet (s i) := measurableSet_eq_fun measurable_id.abs measurable_const
  have d : ∑' i, P (Y i ⁻¹' s i) = ∞ := by
    by_contra ne
    apply Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff 1]
    apply (ENNReal.summable_toReal ne).congr
    intro i
    rw [Nat.cast_add,Nat.cast_one]
    exact chance i
  filter_upwards [bc h hi s ms d] with ω hw
  rintro ⟨l,hl⟩
  have t := growth.tendsto_atTop
  have r := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t)
  have q := (hl.comp t).sub ((hl.comp ((tendsto_sub_atTop_nat 1).comp t)).mul r)
  rw [sub_zero,mul_one,sub_self] at q
  obtain ⟨i,hx,he⟩ := (hw.and_eventually (q.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)))).exists
  have a : 1 < time i := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
  have b : (1:ℝ) < time i := by exact_mod_cast a
  have c : (time i:ℝ)-1 ≠ 0 := by linarith
  have f : (time i:ℝ) ≠ 0 := by linarith
  have e : average Y (time i) ω - average Y (time i-1) ω * (1-(time i:ℝ)⁻¹) =
      Y i ω / time i := by
    rw [average,average,jump,Nat.cast_sub a.le,Nat.cast_one]
    field_simp; ring
  change |average Y (time i) ω - average Y (time i-1) ω * (1-(time i:ℝ)⁻¹)| < 1 at he
  rw [e,abs_div,show |Y i ω| = time i from hx,abs_of_nonneg (Nat.cast_nonneg _),div_self f] at he
  exact lt_irrefl _ he

/-- The random variables are indexed by the active dates: Y 0 is the payoff
at time 2, Y 1 at time 4, and so on. Other times add zero to the sum. -/
theorem rare (h : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (win : ∀ i, P.real {ω | Y i ω = time i} = 1/(2*((i:ℝ)+1)))
    (loss : ∀ i, P.real {ω | Y i ω = -(time i:ℝ)} = 1/(2*((i:ℝ)+1)))
    (support : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = time i ∨ Y i ω = -(time i:ℝ)) :
    TendstoInMeasure P (average Y) atTop (fun _ => 0) ∧
    (∀ᵐ ω ∂P, ¬ ∃ l, Tendsto (fun n => average Y n ω) atTop (𝓝 l)) := by
  have e (i : ℕ) (ω : Ω) : |Y i ω| = time i ↔ Y i ω = time i ∨ Y i ω = -(time i:ℝ) :=
    abs_eq (Nat.cast_nonneg _)
  have chance (i : ℕ) : P.real {ω | |Y i ω| = time i} = 1/((i:ℝ)+1) := by
    have eq : {ω | |Y i ω| = time i} = {ω | Y i ω = time i} ∪ {ω | Y i ω = -(time i:ℝ)} :=
      Set.ext (e i)
    have pos : 0 < (time i:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (above i)
    rw [eq,measureReal_union _ (measurableSet_eq_fun (h i) measurable_const),win,loss]
    · field_simp;ring
    · exact Set.disjoint_left.mpr fun ω hw hl =>
        (show (time i:ℝ) ≠ -(time i:ℝ) by linarith) (Eq.trans (Eq.symm hw) hl)
  refine ⟨probable h chance ?_,unsettled h hi chance⟩
  intro i
  exact (support i).mono fun ω hw => hw.imp_right (e i ω).mpr

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Rare
