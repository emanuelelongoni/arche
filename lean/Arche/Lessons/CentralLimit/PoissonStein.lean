import Mathlib
import Arche.Lessons.LimitTheorems.PoissonCoupling

open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.LimitTheorems.PoissonCoupling (q normQ)
noncomputable section
namespace Arche.Lessons.CentralLimit.PoissonStein

/-! `q r j = e⁻ʳ rʲ / j!` is the Poisson probability `π(j)`. -/

def ind (A : Set ℕ) (j : ℕ) : ℝ := A.indicator 1 j

/-- `π(A)` -/
def piA (r : ℝ) (A : Set ℕ) := ∑' j, q r j * ind A j

/-- `F(j) = π(0) + … + π(j)` -/
def F (r : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), q r i

/-- The second formula of step 1 defines the solution; the value at `0` plays no role. -/
def g (r : ℝ) (A : Set ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (∑ i ∈ range (j+1), q r i * (ind A i - piA r A)) / (r * q r j)

lemma ind_mem (A : Set ℕ) (j : ℕ) : 0 ≤ ind A j ∧ ind A j ≤ 1 := by
  unfold ind Set.indicator; split_ifs <;> simp

section
variable {r : ℝ} (hr : 0 < r)
include hr

lemma q_pos (j : ℕ) : 0 < q r j := by unfold q; positivity

lemma q_step (j : ℕ) : (j+1) * q r (j+1) = r * q r j := by
  unfold q
  rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp

lemma sumA (A : Set ℕ) : Summable fun j => q r j * ind A j :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (q_pos hr j).le (ind_mem A j).1)
    (fun j => mul_le_of_le_one_right (q_pos hr j).le (ind_mem A j).2) (normQ r).summable

/-- Step 1: the equation. -/
lemma equation (A : Set ℕ) (j : ℕ) :
    r * g r A (j+1) - j * g r A j = ind A j - piA r A := by
  have h := q_pos hr j
  cases j with
  | zero => simp only [g]; simp; field_simp
  | succ j =>
    have h' := q_pos hr j
    have e := q_step hr j
    simp only [g]
    rw [sum_range_succ _ (j+1)]
    push_cast
    rw [← e]
    field_simp
    ring

omit hr in
lemma piA_single (k : ℕ) : piA r {k} = q r k := by
  rw [piA,tsum_eq_single k]
  · simp [ind]
  · intro i hi; simp [ind,hi]

/-- Step 2: the two formulas for a set with one element. -/
lemma single_low {j k : ℕ} (h : j < k) : g r {k} (j+1) = -q r k * (F r j / q r j) / r := by
  have e : ∑ i ∈ range (j+1), q r i * (ind {k} i - piA r {k}) = -q r k * F r j := by
    rw [F,mul_sum]
    apply sum_congr rfl
    intro i hi
    have : i ≠ k := by have := mem_range.mp hi; omega
    rw [piA_single]; simp [ind,this]; ring
  have := q_pos hr j
  rw [g,e]; field_simp

lemma single_high {j k : ℕ} (h : k ≤ j) :
    g r {k} (j+1) = q r k * ((1 - F r j) / q r j) / r := by
  have e : ∑ i ∈ range (j+1), q r i * (ind {k} i - piA r {k}) = q r k * (1 - F r j) := by
    simp_rw [piA_single,mul_sub]
    rw [sum_sub_distrib,← sum_mul,sum_eq_single k]
    · simp [ind,F]; ring
    · intro i _ hi; simp [ind,hi]
    · intro hk; exact absurd (mem_range.mpr (by omega)) hk
  have := q_pos hr j
  rw [g,e]; field_simp

/-- Step 2: `F(j)/π(j)` as a sum of increasing members. -/
lemma ratio_low (j : ℕ) : F r j / q r j = ∑ s ∈ range (j+1), (j.descFactorial s : ℝ) / r^s := by
  rw [F,← sum_range_reflect,sum_div]
  apply sum_congr rfl
  intro s hs
  have hs : s ≤ j := by have := mem_range.mp hs; omega
  rw [show j+1-1-s = j-s by omega]
  have f : ((j-s).factorial : ℝ) * j.descFactorial s = j.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hs
  have p : r^j = r^(j-s) * r^s := by rw [← pow_add]; congr 1; omega
  unfold q
  rw [← f,p]
  field_simp

lemma ratio_high (j : ℕ) :
    HasSum (fun s : ℕ => r^(s+1) / ((j+1).ascFactorial (s+1) : ℝ)) ((1 - F r j) / q r j) := by
  have h := ((hasSum_nat_add_iff' (j+1)).mpr (normQ r)).div_const (q r j)
  change HasSum _ ((1 - ∑ i ∈ range (j+1), q r i) / q r j)
  convert h using 1
  funext s
  have f : (j.factorial : ℝ) * (j+1).ascFactorial (s+1) = (j+(s+1)).factorial := by
    exact_mod_cast Nat.factorial_mul_ascFactorial j (s+1)
  unfold q
  rw [show s+(j+1) = j+(s+1) by omega,← f]
  field_simp
  ring

lemma low_mono (j : ℕ) : F r j / q r j ≤ F r (j+1) / q r (j+1) := by
  rw [ratio_low hr,ratio_low hr,sum_range_succ _ (j+1)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun s _ => ?_) (by positivity)
  gcongr
  exact Nat.le_succ j

lemma high_anti (j : ℕ) : (1 - F r (j+1)) / q r (j+1) ≤ (1 - F r j) / q r j := by
  refine hasSum_le (fun s => ?_) (ratio_high hr (j+1)) (ratio_high hr j)
  have : 0 < (j+1).ascFactorial (s+1) := Nat.ascFactorial_pos _ _
  gcongr
  exact Nat.le_succ _

/-- Step 2: the solution for one point decreases except at the point. -/
lemma single_anti {j k : ℕ} (hj : 1 ≤ j) (h : j ≠ k) : g r {k} (j+1) ≤ g r {k} j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have qk := q_pos hr k
  rcases lt_or_gt_of_ne h with h|h
  · rw [single_low hr h,single_low hr (by omega : i < k)]
    have := mul_le_mul_of_nonneg_left (low_mono hr i) qk.le
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  · rw [single_high hr h.le,single_high hr (by omega : k ≤ i)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (high_anti hr i) qk.le) hr.le

/-- Step 3: the one difference that can be positive. -/
lemma single_jump {j : ℕ} (hj : 1 ≤ j) : g r {j} (j+1) - g r {j} j ≤ (1 - Real.exp (-r))/r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [single_high hr le_rfl,single_low hr (Nat.lt_succ_self i)]
  have p := q_pos hr i
  have p' := q_pos hr (i+1)
  have e := q_step hr i
  have e0 : q r 0 = Real.exp (-r) := by simp [q]
  have b : q r (i+1) / q r i * F r i ≤ F r (i+1) - q r 0 := by
    rw [F,F,sum_range_succ' _ (i+1),add_sub_cancel_right,mul_sum]
    apply sum_le_sum
    intro s hs
    have hs : (s:ℝ)+1 ≤ i+1 := by exact_mod_cast mem_range.mp hs
    have es := q_step hr s
    have ps := q_pos hr (s+1)
    have t : q r (i+1) / q r i = r/(i+1) := by
      rw [div_eq_div_iff p.ne' (by positivity)]; linarith
    rw [t,div_mul_eq_mul_div,← es,div_le_iff₀ (by positivity)]
    nlinarith
  rw [e0] at b
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hr.le
  calc _ = 1 - F r (i+1) + q r (i+1) / q r i * F r i := by field_simp; ring
    _ ≤ _ := by linarith

/-- Step 3: the solution for `A` is the sum of the solutions for its points. -/
lemma g_sum (A : Set ℕ) (j : ℕ) : HasSum (fun k => ind A k * g r {k} j) (g r A j) := by
  cases j with
  | zero => simp [g]
  | succ j =>
    have one (i : ℕ) : HasSum (fun k => ind A k * (ind {k} i - piA r {k})) (ind A i - piA r A) := by
      have a : HasSum (fun k => ind A k * ind {k} i) (ind A i) := by
        convert hasSum_single i (f := fun k => ind A k * ind {k} i) ?_ using 1
        · simp [ind]
        · intro k hk; simp [ind,hk.symm]
      have b := a.sub (sumA hr A).hasSum
      change HasSum _ (ind A i - piA r A) at b
      convert b using 1
      funext k; rw [piA_single]; ring
    have h := (hasSum_sum fun i (_ : i ∈ range (j+1)) => (one i).mul_left (q r i)).div_const
      (r * q r j)
    change HasSum _ (g r A (j+1)) at h
    convert h using 1
    funext k
    rw [g,mul_div_assoc',mul_sum]
    congr 1
    apply sum_congr rfl
    intros; ring

lemma upper (A : Set ℕ) {j : ℕ} (hj : 1 ≤ j) :
    g r A (j+1) - g r A j ≤ (1 - Real.exp (-r))/r := by
  have B : 0 ≤ (1 - Real.exp (-r))/r :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hr.le
  refine hasSum_le (fun k => ?_) ((g_sum hr A (j+1)).sub (g_sum hr A j))
    (hasSum_ite_eq j ((1 - Real.exp (-r))/r))
  rw [← mul_sub]
  obtain ⟨a,b⟩ := ind_mem A k
  split_ifs with h
  · subst h
    have := single_jump hr hj
    nlinarith [mul_le_mul_of_nonneg_left this a,mul_le_mul_of_nonneg_right b B]
  · exact mul_nonpos_of_nonneg_of_nonpos a (sub_nonpos.mpr (single_anti hr hj (Ne.symm h)))

/-- Step 3: the solutions for a set and its complement add up to zero. -/
lemma compl (A : Set ℕ) (j : ℕ) : g r Aᶜ j = -g r A j := by
  have i (j) : ind Aᶜ j = 1 - ind A j := by
    by_cases h : j ∈ A <;> simp [ind,h]
  have p : piA r Aᶜ = 1 - piA r A := by
    have := (normQ r).sub (sumA hr A).hasSum
    change HasSum _ (1 - piA r A) at this
    rw [piA,← this.tsum_eq]
    congr 1; funext j; rw [i]; ring
  cases j with
  | zero => simp [g]
  | succ j =>
    simp only [g,i,p]
    rw [← neg_div,← sum_neg_distrib]
    congr 1; apply sum_congr rfl; intros; ring

/-- Step 3: small differences. -/
lemma small (A : Set ℕ) {j : ℕ} (hj : 1 ≤ j) :
    |g r A (j+1) - g r A j| ≤ (1 - Real.exp (-r))/r := by
  have a := upper hr A hj
  have b := upper hr Aᶜ hj
  rw [compl hr,compl hr] at b
  rw [abs_le]; constructor <;> linarith

end

section
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A function of a bounded whole number has a mean. -/
lemma integ {T : Ω → ℕ} (mT : Measurable T) {N : ℕ} (hN : ∀ ω, T ω ≤ N) (f : ℕ → ℝ) :
    Integrable (fun ω => f (T ω)) P := by
  apply Integrable.of_bound ((measurable_of_countable f).comp mT).aestronglyMeasurable
    (∑ i ∈ range (N+1), |f i|)
  filter_upwards with ω
  exact single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le (hN ω)))

variable [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℕ} (mX : ∀ i, Measurable (X i))
  (hi : iIndepFun X P) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)

def W (X : ι → Ω → ℕ) (ω : Ω) := ∑ i, X i ω
/-- The sum without the member `i`. -/
def V (X : ι → Ω → ℕ) (i : ι) (ω : Ω) := ∑ j ∈ univ.erase i, X j ω

include mX hi h01
/-- Step 4: leave one out. -/
lemma leaveOut (f : ℕ → ℝ) :
    (∫ ω, ((∑ i, P.real {ω | X i ω = 1}) * f (W X ω + 1) - W X ω * f (W X ω)) ∂P) =
      ∑ i, P.real {ω | X i ω = 1}^2 * ∫ ω, (f (V X i ω + 2) - f (V X i ω + 1)) ∂P := by
  set p := fun i => P.real {ω | X i ω = 1}
  have mW : Measurable (W X) := by unfold W; fun_prop
  have mV (i) : Measurable (V X i) := by unfold V; fun_prop
  have split (i ω) : W X ω = V X i ω + X i ω := (sum_erase_add _ _ (mem_univ i)).symm
  have le (i ω) : X i ω ≤ 1 := by rcases h01 i ω with h|h <;> omega
  have bW (ω) : W X ω ≤ Fintype.card ι := by
    simpa [W] using sum_le_card_nsmul univ (fun i => X i ω) 1 (fun i _ => le i ω)
  have bV (i ω) : V X i ω ≤ Fintype.card ι := by have := split i ω; have := bW ω; omega
  have EX (i) : (∫ ω, (X i ω : ℝ) ∂P) = p i := by
    rw [show (fun ω => (X i ω : ℝ)) = {ω | X i ω = 1}.indicator 1 by
      funext ω; rcases h01 i ω with h|h <;> simp [h]]
    exact integral_indicator_one (mX i (measurableSet_singleton 1))
  have indep (i) (φ : ℕ → ℝ) : (∫ ω, X i ω * φ (V X i ω) ∂P) = p i * ∫ ω, φ (V X i ω) ∂P := by
    have a : IndepFun (X i) (V X i) P := by
      have := (hi.indepFun_finsetSum_of_notMem mX (s := univ.erase i) (i := i) (by simp)).symm
      rwa [show (∑ j ∈ univ.erase i, X j) = V X i by funext ω; simp [V]] at this
    have := (a.comp (measurable_of_countable (fun n : ℕ => (n:ℝ)))
      (measurable_of_countable φ)).integral_fun_mul_eq_mul_integral
      ((measurable_of_countable _).comp (mX i)).aestronglyMeasurable
      ((measurable_of_countable _).comp (mV i)).aestronglyMeasurable
    rw [← EX]; exact this
  have i1 (i) : Integrable (fun ω => p i * f (W X ω + 1)) P :=
    (integ mW bW (fun n => f (n+1))).const_mul _
  have i3 (i) (φ : ℕ → ℝ) : Integrable (fun ω => X i ω * φ (V X i ω)) P :=
    (integ (mV i) (bV i) φ).bdd_mul (c := 1)
      ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (mX i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rcases h01 i ω with h|h <;> simp [h])
  have e (ω) : (∑ i, p i) * f (W X ω + 1) - W X ω * f (W X ω) =
      ∑ i, (p i * f (W X ω + 1) - X i ω * f (V X i ω + 1)) := by
    rw [sum_sub_distrib,← sum_mul]
    congr 1
    nth_rw 1 [W]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rcases h01 i ω with h|h <;> simp [h,split i ω]
  simp_rw [e]
  have i4 (i) : Integrable (fun ω => p i * f (W X ω + 1) - X i ω * f (V X i ω + 1)) P :=
    (i1 i).sub (i3 i (fun n => f (n+1)))
  rw [integral_finsetSum _ (fun i _ => i4 i)]
  apply sum_congr rfl
  intro i _
  have j1 := integ mW bW (P := P) (fun n => f (n+1))
  have j2 := integ (mV i) (bV i) (P := P) (fun n => f (n+1))
  have d (ω) : f (W X ω + 1) - f (V X i ω + 1) = X i ω * (f (V X i ω + 2) - f (V X i ω + 1)) := by
    rcases h01 i ω with h|h <;> simp [h,split i ω,add_assoc]
  rw [integral_sub (i1 i) (i3 i (fun n => f (n+1))),integral_const_mul,
    indep i (fun n => f (n+1)),← mul_sub,← integral_sub j1 j2]
  simp_rw [d]
  rw [indep i (fun n => f (n+2) - f (n+1))]; ring

lemma mainBound (hl : 0 < ∑ i, P.real {ω | X i ω = 1}) (A : Set ℕ) :
    |P.real {ω | W X ω ∈ A} - piA (∑ i, P.real {ω | X i ω = 1}) A| ≤
      (1 - Real.exp (-∑ i, P.real {ω | X i ω = 1}))/(∑ i, P.real {ω | X i ω = 1}) *
        ∑ i, P.real {ω | X i ω = 1}^2 := by
  have l := leaveOut mX hi h01 (g (∑ i, P.real {ω | X i ω = 1}) A)
  set r := ∑ i, P.real {ω | X i ω = 1}
  have mW : Measurable (W X) := by unfold W; fun_prop
  have mA : MeasurableSet {ω | W X ω ∈ A} := mW (Set.to_countable A).measurableSet
  have e : (fun ω => ind A (W X ω)) = {ω | W X ω ∈ A}.indicator 1 := by
    funext ω; simp [ind,Set.indicator]
  simp_rw [equation hl A] at l
  rw [integral_sub (by rw [e]; exact (integrable_const (1:ℝ)).indicator mA) (integrable_const _),
    e,integral_indicator_one mA] at l
  simp only [integral_const,probReal_univ,one_smul] at l
  rw [l,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => g r A (V X i ω + 2) - g r A (V X i ω + 1))
    (Filter.Eventually.of_forall fun ω => small hl A (Nat.le_add_left 1 (V X i ω)))
  simpa using this

omit [Fintype ι] [DecidableEq ι] mX hi h01 in
/-- The Poisson probability of a set is the sum over its points. -/
lemma poisson_set (r : NNReal) (A : Set ℕ) : (poissonMeasure r).real A = piA r A := by
  rw [Measure.real,← Measure.tsum_indicator_apply_singleton _ A (Set.to_countable A).measurableSet,
    ENNReal.tsum_toReal_eq (fun j => by
      by_cases h : j ∈ A <;> simp [h]),piA]
  apply tsum_congr
  intro j
  by_cases h : j ∈ A
  · simp only [Set.indicator_of_mem h,ind,Pi.one_apply,mul_one]
    exact poissonMeasure_real_singleton r j
  · simp [h,ind]

omit [DecidableEq ι] in
/-- prob.central-limit.poisson.proof. Stein's equation for whole numbers. -/
theorem poisson {p : ι → ℝ} (hp : ∀ i, P.real {ω | X i ω = 1} = p i) :
    (0 < ∑ i, p i → ∀ A : Set ℕ,
      |P.real {ω | ∑ i, X i ω ∈ A} - (poissonMeasure (∑ i, p i).toNNReal).real A| ≤
        (1 - Real.exp (-∑ i, p i))/(∑ i, p i) * ∑ i, p i^2 ∧
      (1 - Real.exp (-∑ i, p i))/(∑ i, p i) * ∑ i, p i^2 ≤ min 1 (1/∑ i, p i) * ∑ i, p i^2 ∧
      ∀ a, (∀ i, p i = a) → (1 - Real.exp (-∑ i, p i))/(∑ i, p i) * ∑ i, p i^2 ≤ a) ∧
    (∑ i, p i = 0 → (∀ᵐ ω ∂P, ∑ i, X i ω = 0) ∧
      poissonMeasure (∑ i, p i).toNNReal = Measure.dirac 0) := by
  classical
  obtain rfl : (fun i => P.real {ω | X i ω = 1}) = p := funext hp
  constructor
  · intro hl A
    refine ⟨?_,?_,fun a ha => ?_⟩
    · rw [poisson_set,Real.coe_toNNReal _ hl.le]
      exact mainBound mX hi h01 hl A
    · apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => sq_nonneg _)
      apply le_min
      · rw [div_le_one hl]
        linarith [Real.add_one_le_exp (-∑ i, P.real {ω | X i ω = 1})]
      · gcongr; linarith [Real.exp_pos (-∑ i, P.real {ω | X i ω = 1})]
    · have e : ∑ i, P.real {ω | X i ω = 1}^2 = a * ∑ i, P.real {ω | X i ω = 1} := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by
          have := ha i
          dsimp only at this
          rw [this,sq]
      have a0 : 0 ≤ a := by
        by_contra! h
        have := hl.trans_le (sum_nonpos fun i _ => (ha i).trans_le h.le)
        exact lt_irrefl _ this
      rw [e,div_mul_eq_mul_div,div_le_iff₀ hl]
      nlinarith [mul_nonneg (mul_nonneg a0 hl.le)
        (Real.exp_pos (-∑ i, P.real {ω | X i ω = 1})).le]
  · intro h0
    have z := (sum_eq_zero_iff_of_nonneg fun i _ => measureReal_nonneg).mp h0
    constructor
    · have : ∀ᵐ ω ∂P, ∀ i, X i ω ≠ 1 := ae_all_iff.mpr fun i => by
        have := (measureReal_eq_zero_iff).mp (z i (mem_univ i))
        rw [ae_iff]; simpa using this
      filter_upwards [this] with ω h
      exact sum_eq_zero fun i _ => (h01 i ω).resolve_right (h i)
    · rw [h0,Real.toNNReal_zero]
      ext s hs
      rw [← Measure.tsum_indicator_apply_singleton _ s hs,tsum_eq_single 0]
      · by_cases h : 0 ∈ s <;> simp [h,poissonMeasure_singleton]
      · intro j hj
        by_cases h : j ∈ s <;> simp [h,poissonMeasure_singleton,hj]

end

end Arche.Lessons.CentralLimit.PoissonStein
