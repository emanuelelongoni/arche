import Mathlib
import Arche.Lessons.CentralLimit.Moments
import Arche.Lessons.CentralLimit.Standardise

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.CltMoments

open Arche.Lessons.LimitTheorems
open Arche.Lessons.LimitTheorems.CltReplacement (S avg)
open Arche.Lessons.CentralLimit.Moments (γ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The value `x` if it is at most `L` in size, and `0` otherwise. -/
def cut (L x : ℝ) : ℝ := if |x| ≤ L then x else 0
/-- The square of what the cut takes away. -/
def lost (L x : ℝ) : ℝ := if |x| ≤ L then 0 else x^2

lemma cutMeas (L : ℝ) : Measurable (cut L) :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_id measurable_const
lemma lostMeas (L : ℝ) : Measurable (lost L) :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const (by fun_prop)
lemma lostBounds (L x : ℝ) : 0 ≤ lost L x ∧ lost L x ≤ x^2 := by
  unfold lost; split_ifs <;> constructor <;> first | positivity | exact le_rfl
lemma cutSq (L x : ℝ) : cut L x^2 = x^2 - lost L x := by
  unfold cut lost; split_ifs <;> simp
lemma cutBound {L : ℝ} (h : 0 ≤ L) (x : ℝ) : |cut L x| ≤ L := by
  unfold cut; split_ifs with i <;> simp [h, i]
lemma cutError {L : ℝ} (h : 0 < L) (x : ℝ) : |x - cut L x| ≤ lost L x / L := by
  unfold cut lost
  split_ifs with i
  · simp
  · rw [sub_zero, le_div_iff₀ h, ← sq_abs]
    nlinarith [abs_nonneg x]
lemma cutChance {L : ℝ} (h : 0 < L) (x : ℝ) :
    {y : ℝ | L < |y|}.indicator (fun _ => (1:ℝ)) x ≤ lost L x / L^2 := by
  by_cases i : |x| ≤ L
  · simp [lost, i]
  · have i' : L < |x| := not_le.mp i
    simp only [indicator, mem_ofPred_eq, i', ite_true, lost, i, ite_false]
    rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs x]
    exact pow_le_pow_left₀ h.le i'.le 2

omit [IsProbabilityMeasure P] in
lemma lostInt {X : Ω → ℝ} (m : Measurable X) (i : Integrable (fun ω => X ω^2) P) (L : ℝ) :
    Integrable (fun ω => lost L (X ω)) P :=
  i.mono' ((lostMeas L).comp m).aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (lostBounds _ _).1]; exact (lostBounds _ _).2)

omit [IsProbabilityMeasure P] in
/-- Step 1: where to cut. -/
lemma cutoffs {X : Ω → ℝ} (m : Measurable X) (i : Integrable (fun ω => X ω^2) P) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (∫ ω, lost (ε n * √n) (X ω) ∂P) / ε n^2) atTop (𝓝 0) := by
  let a (e : ℝ) (n : ℕ) := ∫ ω, lost (e * √n) (X ω) ∂P
  have fixed (e : ℝ) (he : 0 < e) : Tendsto (a e) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    apply tendsto_integral_of_dominated_convergence (fun ω => X ω^2)
    · exact fun n => (lostInt m i _).aestronglyMeasurable
    · exact i
    · exact fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (lostBounds _ _).1]; exact (lostBounds _ _).2
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        he).eventually (eventually_ge_atTop |X ω|)] with n hn
      exact (ite_eq_left hn).symm
  obtain ⟨N, mono, hN⟩ := extraction_forall_of_eventually
    (P := fun j k : ℕ => ∀ n ≥ k, a (1/((j:ℝ)+1)) n ≤ (1/((j:ℝ)+1))^3) (fun j => by
      obtain ⟨k, hk⟩ := eventually_atTop.mp ((fixed (1/((j:ℝ)+1)) (by positivity)).eventually
        (ge_mem_nhds (show 0 < (1/((j:ℝ)+1))^3 by positivity)))
      exact eventually_atTop.mpr ⟨k, fun l hl n hn => hk n (hl.trans hn)⟩)
  let J (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have big : Tendsto J atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (N j)] with n hn
    exact Nat.le_findGreatest ((mono.id_le j).trans hn) hn
  have inv : Tendsto (fun n => 1/((J n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp big
  refine ⟨fun n => 1/((J n:ℝ)+1), fun n => by positivity, inv, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (integral_nonneg fun ω => (lostBounds _ _).1) (by positivity)) ?_ inv
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have h : N (J n) ≤ n := Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  rw [div_le_iff₀ (by positivity)]
  exact (hN (J n) n h).trans_eq (by ring)

/-- A sum of the first `k` variables of row `n`. -/
def T (ξ : ℕ → ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, ξ n i ω

omit [MeasurableSpace Ω] in
lemma sumBound {ξ : ℕ → ℕ → Ω → ℝ} {δ : ℕ → ℝ} (b : ∀ n i ω, |ξ n i ω| ≤ δ n) (n k : ℕ)
    (ω : Ω) : |T ξ n k ω| ≤ k * δ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b n i ω).trans ?_)
  simp

lemma powInt {F : Ω → ℝ} (m : Measurable F) {c : ℝ} (h : ∀ ω, |F ω| ≤ c) (p : ℕ) :
    Integrable (fun ω => F ω^p) P :=
  Integrable.of_bound (by fun_prop) (c^p) (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h ω) p)

/-- The binomial formula for the last summand and the others, which are independent. -/
lemma binomial {ξ : ℕ → ℕ → Ω → ℝ} {δ : ℕ → ℝ} (m : ∀ n i, Measurable (ξ n i))
    (ind : ∀ n, iIndepFun (ξ n) P) (same : ∀ n i, IdentDistrib (ξ n i) (ξ n 0) P P)
    (b : ∀ n i ω, |ξ n i ω| ≤ δ n) {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    (∫ ω, ξ n (n-1) ω^j * T ξ n n ω^k ∂P) = ∑ r ∈ Finset.range (k+1),
      (k.choose r : ℝ) * (∫ ω, ξ n 0 ω^(j+r) ∂P) * ∫ ω, T ξ n (n-1) ω^(k-r) ∂P := by
  have mT (l : ℕ) : Measurable (T ξ n l) := by unfold T; fun_prop
  have indep : IndepFun (ξ n (n-1)) (T ξ n (n-1)) P := by
    have h := (ind n).indepFun_finsetSum_of_notMem (m n) (s := Finset.range (n-1)) (i := n-1)
      (by simp)
    convert h.symm using 1
    funext ω
    simp [T]
  have split (ω : Ω) : T ξ n n ω = ξ n (n-1) ω + T ξ n (n-1) ω := by
    obtain ⟨l, rfl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
    simp only [T, Nat.add_sub_cancel, Finset.sum_range_succ]
    ring
  have prod (p q : ℕ) : Integrable (fun ω => ξ n (n-1) ω^p * T ξ n (n-1) ω^q) P ∧
      (∫ ω, ξ n (n-1) ω^p * T ξ n (n-1) ω^q ∂P) =
        (∫ ω, ξ n 0 ω^p ∂P) * ∫ ω, T ξ n (n-1) ω^q ∂P := by
    have c := indep.comp (show Measurable (fun x : ℝ => x^p) by fun_prop)
      (show Measurable (fun x : ℝ => x^q) by fun_prop)
    have i := powInt (P := P) (m n (n-1)) (b n (n-1)) p
    have i' := powInt (P := P) (mT (n-1)) (sumBound b n (n-1)) q
    refine ⟨c.integrable_mul i i', ?_⟩
    have e : (∫ ω, ξ n (n-1) ω^p ∂P) = ∫ ω, ξ n 0 ω^p ∂P :=
      ((same n (n-1)).comp (show Measurable (fun x : ℝ => x^p) by fun_prop)).integral_eq
    rw [← e]
    exact c.integral_fun_mul_eq_mul_integral i.aestronglyMeasurable i'.aestronglyMeasurable
  have expand (ω : Ω) : ξ n (n-1) ω^j * T ξ n n ω^k = ∑ r ∈ Finset.range (k+1),
      (k.choose r : ℝ) * (ξ n (n-1) ω^(j+r) * T ξ n (n-1) ω^(k-r)) := by
    rw [split, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [expand]
  rw [integral_finsetSum _ fun r _ => (prod _ _).1.const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul, (prod _ _).2, mul_assoc]

/-- Step 4: the moments of the sums, and of the sums without the last summand, converge to the
normal moments. -/
lemma momentsConverge {ξ : ℕ → ℕ → Ω → ℝ} {δ : ℕ → ℝ} (m : ∀ n i, Measurable (ξ n i))
    (ind : ∀ n, iIndepFun (ξ n) P) (same : ∀ n i, IdentDistrib (ξ n i) (ξ n 0) P P)
    (b : ∀ n i ω, |ξ n i ω| ≤ δ n) (small : Tendsto δ atTop (𝓝 0))
    (zero : ∀ n, (∫ ω, ξ n 0 ω ∂P) = 0)
    (two : Tendsto (fun n : ℕ => n * ∫ ω, ξ n 0 ω^2 ∂P) atTop (𝓝 1))
    (high : ∀ n r : ℕ, 2 ≤ r → n * (∫ ω, |ξ n 0 ω|^r ∂P) ≤ δ n^(r-2)) (k : ℕ) :
    Tendsto (fun n => ∫ ω, T ξ n n ω^k ∂P) atTop (𝓝 (∫ x, x^k ∂γ)) ∧
    Tendsto (fun n => ∫ ω, T ξ n (n-1) ω^k ∂P) atTop (𝓝 (∫ x, x^k ∂γ)) := by
  have mean (n i : ℕ) : (∫ ω, ξ n i ω ∂P) = 0 := (same n i).integral_eq.trans (zero n)
  have int (n i : ℕ) : Integrable (ξ n i) P := by simpa using powInt (P := P) (m n i) (b n i) 1
  have mT (n l : ℕ) : Measurable (T ξ n l) := by unfold T; fun_prop
  have absMean (n r : ℕ) : |∫ ω, ξ n 0 ω^r ∂P| ≤ ∫ ω, |ξ n 0 ω|^r ∂P := by
    simpa [abs_pow] using abs_integral_le_integral_abs (f := fun ω => ξ n 0 ω^r) (μ := P)
  have powSmall (r : ℕ) (hr : r ≠ 0) : Tendsto (fun n => δ n^r) atTop (𝓝 0) := by
    simpa [hr] using small.pow r
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k with
  | 0 => simp
  | 1 =>
    have z (n l : ℕ) : (∫ ω, T ξ n l ω^1 ∂P) = 0 := by
      simp only [pow_one, T]
      rw [integral_finsetSum _ fun i _ => int n i]
      exact Finset.sum_eq_zero fun i _ => mean n i
    have z' : (∫ x, x^1 ∂γ) = 0 := by simp only [pow_one, Moments.first]
    simp_rw [z, z']
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | k+2 =>
    -- the factor of the binomial term that belongs to the last summand
    have factor (r : ℕ) : Tendsto (fun n : ℕ => n * ∫ ω, ξ n 0 ω^(1+r) ∂P) atTop
        (𝓝 (if r = 1 then 1 else 0)) := by
      rcases r with _ | _ | r
      · simp [zero]
      · simpa using two
      · rw [ite_eq_right (by omega)]
        refine squeeze_zero_norm (fun n => ?_) (powSmall (r+1) (by omega))
        rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (absMean n _) (Nat.cast_nonneg n)).trans
          ((high n _ (by omega)).trans_eq (by congr 1; omega))
    have expand : ∀ᶠ n in atTop, ∑ r ∈ Finset.range (k+1+1), ((k+1).choose r : ℝ) *
        (n * ∫ ω, ξ n 0 ω^(1+r) ∂P) * (∫ ω, T ξ n (n-1) ω^(k+1-r) ∂P) =
          ∫ ω, T ξ n n ω^(k+2) ∂P := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have b' := binomial m ind same b hn 1 (k+1)
      have sym (i : ℕ) (hi : i ∈ Finset.range n) : (∫ ω, ξ n i ω * T ξ n n ω^(k+1) ∂P) =
          ∫ ω, ξ n (n-1) ω^1 * T ξ n n ω^(k+1) ∂P := by
        simp only [pow_one]
        exact Standardise.symmetry (ind n) (same n) (F := fun x y => x*y^(k+1))
          (by unfold Function.uncurry; fun_prop) (Finset.mem_range.mp hi) (by omega)
      have whole : (∫ ω, T ξ n n ω^(k+2) ∂P) =
          n * ∫ ω, ξ n (n-1) ω^1 * T ξ n n ω^(k+1) ∂P := by
        have e (ω : Ω) : T ξ n n ω^(k+2) = ∑ i ∈ Finset.range n, ξ n i ω * T ξ n n ω^(k+1) := by
          rw [← Finset.sum_mul, pow_succ' _ (k+1)]; rfl
        simp_rw [e]
        rw [integral_finsetSum _ fun i _ => ?_, Finset.sum_congr rfl sym]
        · simp
        · exact (powInt (mT n n) (sumBound b n n) (k+1)).bdd_mul (by fun_prop)
            (Eventually.of_forall fun ω => b n i ω)
      rw [whole, b', Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have full : Tendsto (fun n => ∫ ω, T ξ n n ω^(k+2) ∂P) atTop (𝓝 (∫ x, x^(k+2) ∂γ)) := by
      have l := tendsto_finsetSum (Finset.range (k+1+1)) fun r _ =>
        ((factor r).const_mul ((k+1).choose r : ℝ)).mul (ih (k+1-r) (by omega)).2
      refine Tendsto.congr' expand ?_
      convert l using 2
      rw [Finset.sum_eq_single 1 (fun r _ hr => by simp [hr]) (by simp)]
      simpa using Moments.recursion (k+1) (by omega)
    refine ⟨full, ?_⟩
    have tiny (r : ℕ) : Tendsto (fun n => ∫ ω, ξ n 0 ω^(r+1) ∂P) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (powSmall (r+1) (by omega))
      rw [Real.norm_eq_abs]
      refine (absMean n _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun ω => by positivity) (integrable_const (δ n^(r+1)))
        (Eventually.of_forall fun ω => pow_le_pow_left₀ (abs_nonneg _) (b n 0 ω) _)).trans ?_)
      simp
    have diff := tendsto_finsetSum (Finset.range (k+2)) fun r _ =>
      ((tiny r).const_mul ((k+2).choose (r+1) : ℝ)).mul (ih (k+2-(r+1)) (by omega)).2
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at diff
    have l := full.sub diff
    rw [sub_zero] at l
    refine l.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := binomial m ind same b hn 0 (k+2)
    simp only [pow_zero, one_mul, zero_add] at h
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one, one_mul, Nat.sub_zero] at h
    rw [h]
    ring

lemma smoothLipschitz {g : ℝ → ℝ} (hg : Weak.Smooth g) :
    ∃ c, 0 ≤ c ∧ (∀ x, |g x| ≤ c) ∧ ∀ x y, |g x - g y| ≤ c * |x - y| := by
  obtain ⟨a, ha⟩ := hg.2 0 (by decide)
  obtain ⟨b, hb⟩ := hg.2 1 (by decide)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at ha hb
  refine ⟨max a b, (norm_nonneg _).trans ((ha 0).trans (le_max_left _ _)),
    fun x => (ha x).trans (le_max_left _ _), fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun x _ => (hg.1.differentiable (by norm_num)).differentiableAt)
    (fun x _ => (hb x).trans (le_max_right _ _)) convex_univ (mem_univ y) (mem_univ x)

/-- The two means of a smooth function differ little if the variables are close with a high
probability. -/
lemma close {g : ℝ → ℝ} {c δ : ℝ} (cg : Continuous g) (c0 : 0 ≤ c) (hc : ∀ x, |g x| ≤ c)
    (lip : ∀ x y, |g x - g y| ≤ c * |x - y|) {U V : Ω → ℝ} (mu : Measurable U)
    (mv : Measurable V) (h : 0 ≤ δ) :
    |(∫ ω, g (U ω) ∂P) - ∫ ω, g (V ω) ∂P| ≤ c*δ + 2*c * P.real {ω | δ < |U ω - V ω|} := by
  have ms : MeasurableSet {ω | δ < |U ω - V ω|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have i (W : Ω → ℝ) (mw : Measurable W) : Integrable (fun ω => g (W ω)) P :=
    Integrable.of_bound (by fun_prop) c (Eventually.of_forall fun ω => hc _)
  have j : Integrable (fun ω => {ω | δ < |U ω - V ω|}.indicator (fun _ => (1:ℝ)) ω) P :=
    (integrable_const _).indicator ms
  have e : c*δ + 2*c * P.real {ω | δ < |U ω - V ω|} =
      ∫ ω, c*δ + 2*c * {ω | δ < |U ω - V ω|}.indicator (fun _ => (1:ℝ)) ω ∂P := by
    have k : (∫ ω, {ω | δ < |U ω - V ω|}.indicator (fun _ => (1:ℝ)) ω ∂P) =
        P.real {ω | δ < |U ω - V ω|} := by simpa using integral_indicator_const (μ := P) (1:ℝ) ms
    rw [integral_add (integrable_const _) (j.const_mul _), integral_const_mul (2*c), k]
    simp
  rw [← integral_sub (i U mu) (i V mv), e]
  refine norm_integral_le_of_norm_le (f := fun ω => g (U ω) - g (V ω))
    (show Integrable (fun ω => c*δ + 2*c * {ω | δ < |U ω - V ω|}.indicator (fun _ => (1:ℝ)) ω) P
      from (integrable_const _).add (j.const_mul _))
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : δ < |U ω - V ω|
  · simp only [indicator, mem_ofPred_eq, hω, ite_true]
    have := (abs_sub _ _).trans (add_le_add (hc (U ω)) (hc (V ω)))
    nlinarith [mul_nonneg c0 h]
  · simp only [indicator, mem_ofPred_eq, hω, ite_false, mul_zero, add_zero]
    exact (lip _ _).trans (mul_le_mul_of_nonneg_left (not_lt.mp hω) c0)

/-- Steps 1 to 5 for mean `0` and variance `1`. -/
lemma standard {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i, IdentDistrib (X i) (X 0) P P) (ix : Integrable (X 0) P)
    (zero : (∫ ω, X 0 ω ∂P) = 0) (iv : Integrable (fun ω => X 0 ω^2) P)
    (one : (∫ ω, X 0 ω^2 ∂P) = 1) (g : ℝ → ℝ) (hg : Weak.Smooth g) :
    Tendsto (fun n => ∫ ω, g (avg X n ω) ∂P) atTop (𝓝 (∫ x, g x ∂γ)) := by
  obtain ⟨ε, pos, small, ratio⟩ := cutoffs (mx 0) iv
  let L (n : ℕ) := ε n * √n
  let a (n : ℕ) := ∫ ω, lost (L n) (X 0 ω) ∂P
  let Y (n i : ℕ) (ω : Ω) := cut (L n) (X i ω)
  let e (n : ℕ) := ∫ ω, Y n 0 ω ∂P
  let ξ (n i : ℕ) (ω : Ω) := (Y n i ω - e n) / √n
  have a0 (n) : 0 ≤ a n := integral_nonneg fun ω => (lostBounds _ _).1
  have L0 (n : ℕ) : 0 ≤ L n := by have := pos n; unfold L; positivity
  have Lp {n : ℕ} (hn : 0 < n) : 0 < L n := by have := pos n; unfold L; positivity
  have mY (n i) : Measurable (Y n i) := (cutMeas _).comp (mx i)
  have iY (n) : Integrable (Y n 0) P := Integrable.of_bound (mY n 0).aestronglyMeasurable (L n)
    (Eventually.of_forall fun ω => cutBound (L0 n) _)
  have mξ (n i) : Measurable (ξ n i) := ((mY n i).sub_const _).div_const _
  have trans (n : ℕ) : Measurable (fun x => (cut (L n) x - e n) / √n) :=
    ((cutMeas _).sub_const _).div_const _
  have iL (n : ℕ) := lostInt (mx 0) iv (L n)
  have ratio' : Tendsto (fun n => a n / ε n) atTop (𝓝 0) := by
    have h := ratio.mul small
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    have := (pos n).ne'
    unfold a L; field_simp
  -- the mean of the cut variables
  have eBound {n : ℕ} (hn : 0 < n) : |e n| ≤ a n / L n := by
    have h : e n = -∫ ω, X 0 ω - Y n 0 ω ∂P := by
      rw [integral_sub ix (iY n), zero]; simp [e]
    rw [h, abs_neg]
    unfold a
    rw [← integral_div]
    exact norm_integral_le_of_norm_le (f := fun ω => X 0 ω - Y n 0 ω) ((iL n).div_const _) (Eventually.of_forall fun ω =>
      cutError (Lp hn) _)
  have shift {n : ℕ} (hn : 0 < n) : √n * |e n| ≤ a n / ε n := by
    refine (mul_le_mul_of_nonneg_left (eBound hn) (Real.sqrt_nonneg _)).trans_eq ?_
    have := (pos n).ne'
    unfold L; field_simp
  -- Step 2
  have lose (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => P.real {ω | δ < |avg X n ω - T ξ n n ω|}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ ratio
    filter_upwards [eventually_gt_atTop 0, ratio'.eventually (gt_mem_nhds hδ)] with n hn hr
    let B (i : ℕ) := {ω | L n < |X i ω|}
    have mB (i) : MeasurableSet (B i) := measurableSet_lt (by fun_prop) (by have := mx i; fun_prop)
    have sub : {ω | δ < |avg X n ω - T ξ n n ω|} ⊆ ⋃ i ∈ Finset.range n, B i := by
      intro ω hω
      by_contra no
      simp only [mem_iUnion, not_exists, B, mem_ofPred_eq, not_lt] at no
      have eq : avg X n ω - T ξ n n ω = √n * e n := by
        unfold avg T ξ
        rw [← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl (g := fun _ => e n) fun i hi => by
            simp only [Y, cut, no i hi, ite_true]; ring]
        have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [div_eq_iff (by positivity)]
        linear_combination -e n * this
      have hω' : δ < |avg X n ω - T ξ n n ω| := hω
      rw [eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω'
      linarith [shift hn]
    have each (i : ℕ) : P.real (B i) ≤ a n / L n^2 := by
      have h : P.real (B i) = ∫ ω, {y : ℝ | L n < |y|}.indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P := by
        have h' := ((same i).comp (measurable_const.indicator
          (measurableSet_lt (by fun_prop) (by fun_prop)) :
            Measurable ({y : ℝ | L n < |y|}.indicator (fun _ => (1:ℝ))))).integral_eq
        have := integral_indicator_const (μ := P) (1:ℝ) (mB i)
        rw [smul_eq_mul, mul_one] at this
        exact this.symm.trans h'
      rw [h]
      unfold a
      rw [← integral_div]
      exact integral_mono_of_nonneg (Eventually.of_forall fun ω =>
        indicator_nonneg (fun _ _ => zero_le_one) _) ((iL n).div_const _)
        (Eventually.of_forall fun ω => cutChance (Lp hn) _)
    refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun i _ => each i).trans_eq ?_))
    have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have := (pos n).ne'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change (n:ℝ) * (a n / (ε n * √n)^2) = a n / ε n^2
    rw [mul_pow, h]
    field_simp
  -- Step 3
  have eL (n) : |e n| ≤ L n := by
    simpa using norm_integral_le_of_norm_le (μ := P) (f := Y n 0) (integrable_const (L n))
      (Eventually.of_forall fun ω => cutBound (L0 n) (X 0 ω))
  have bound (n i ω) : |ξ n i ω| ≤ 2 * ε n := by
    have h := (abs_sub _ _).trans (add_le_add (cutBound (L0 n) (X i ω)) (eL n))
    unfold ξ
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by linarith [pos n]) (h.trans_eq (by
      unfold L; ring))
  have mean (n) : (∫ ω, ξ n 0 ω ∂P) = 0 := by
    unfold ξ
    rw [integral_div, integral_sub (iY n) (integrable_const _)]
    simp [e]
  have second (n : ℕ) (hn : 0 < n) : n * (∫ ω, ξ n 0 ω^2 ∂P) = 1 - a n - e n^2 := by
    have i2 : Integrable (fun ω => Y n 0 ω^2) P := powInt (mY n 0) (fun ω => cutBound (L0 n) _) 2
    have y2 : (∫ ω, Y n 0 ω^2 ∂P) = 1 - a n := by
      simp only [Y, cutSq]
      rw [integral_sub iv (iL n), one]
    have eq (ω : Ω) : ξ n 0 ω^2 = (Y n 0 ω^2 - 2 * e n * Y n 0 ω + e n^2) / n := by
      unfold ξ
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have iq : Integrable (fun ω => Y n 0 ω^2 - 2 * e n * Y n 0 ω) P := i2.sub ((iY n).const_mul _)
    simp_rw [eq]
    rw [integral_div, integral_add iq (integrable_const _),
      integral_sub i2 ((iY n).const_mul _), integral_const_mul, y2]
    have : (n:ℝ) ≠ 0 := by positivity
    simp only [integral_const, probReal_univ, one_smul]
    change (n:ℝ) * ((1 - a n - 2 * e n * e n + e n^2) / n) = _
    field_simp
    ring
  have two : Tendsto (fun n : ℕ => n * ∫ ω, ξ n 0 ω^2 ∂P) atTop (𝓝 1) := by
    have ha : Tendsto a atTop (𝓝 0) := by
      have h := ratio'.mul small
      rw [mul_zero] at h
      exact h.congr fun n => div_mul_cancel₀ _ (pos n).ne'
    have he : Tendsto e atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ratio'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (1:ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
      exact (le_mul_of_one_le_left (abs_nonneg _) this).trans (shift hn)
    have h := (ha.const_sub 1).sub (he.pow 2)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (second n hn).symm
  have high (n r : ℕ) (hr : 2 ≤ r) : n * (∫ ω, |ξ n 0 ω|^r ∂P) ≤ (2 * ε n)^(r-2) := by
    have p : 0 ≤ (2 * ε n)^(r-2) := by have := pos n; positivity
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using p
    have i2 := powInt (P := P) (mξ n 0) (bound n 0) 2
    have h : (∫ ω, |ξ n 0 ω|^r ∂P) ≤ (2 * ε n)^(r-2) * ∫ ω, ξ n 0 ω^2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
        (i2.const_mul _) (Eventually.of_forall fun ω => ?_)
      change |ξ n 0 ω|^r ≤ (2 * ε n)^(r-2) * ξ n 0 ω^2
      rw [← sq_abs (ξ n 0 ω), ← Nat.sub_add_cancel hr, pow_add, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bound n 0 ω) _)
        (by positivity)
    have q : n * (∫ ω, ξ n 0 ω^2 ∂P) ≤ 1 := by
      rw [second n hn]; nlinarith [a0 n, sq_nonneg (e n)]
    calc n * (∫ ω, |ξ n 0 ω|^r ∂P) ≤ (2 * ε n)^(r-2) * (n * ∫ ω, ξ n 0 ω^2 ∂P) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
      _ ≤ _ := mul_le_of_le_one_right p q
  -- Step 4
  have mom := momentsConverge (δ := fun n => 2 * ε n) mξ (fun n => ind.comp _ fun _ => trans n)
    (fun n i => (same i).comp (trans n)) bound (by simpa using small.const_mul 2) mean two high
  -- Step 5
  have mT (n) : Measurable (T ξ n n) := by unfold T; fun_prop
  have conv := Moments.moments.2 (fun _ => P) (fun n => T ξ n n) mT
    (fun n k => (powInt (mT n) (sumBound bound n n) k).abs.congr
      (Eventually.of_forall fun ω => abs_pow _ _)) (fun k _ => (mom k).1)
  have pr (n) : IsProbabilityMeasure (P.map (T ξ n n)) :=
    ⟨by rw [Measure.map_apply (mT n) MeasurableSet.univ]; simp⟩
  obtain ⟨c, c0, hc, lip⟩ := smoothLipschitz hg
  have cg := hg.1.continuous
  have limT : Tendsto (fun n => ∫ ω, g (T ξ n n ω) ∂P) atTop (𝓝 (∫ x, g x ∂γ)) := by
    refine ((Weak.weak _ γ).1 conv g cg ⟨c, hc⟩).congr fun n => ?_
    rw [integral_map (mT n).aemeasurable cg.aestronglyMeasurable]
  have mS (n) : Measurable (avg X n) := by unfold avg; fun_prop
  have diff : Tendsto (fun n => (∫ ω, g (avg X n ω) ∂P) - ∫ ω, g (T ξ n n ω) ∂P) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    let δ := r / (2*(c+1))
    have hδ : 0 < δ := by unfold δ; positivity
    have cδ : c * δ < r := by
      unfold δ
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have l := ((lose δ hδ).const_mul (2*c)).const_add (c*δ)
    rw [mul_zero, add_zero] at l
    filter_upwards [l.eventually (gt_mem_nhds cδ)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact (close cg c0 hc lip (mS n) (mT n) hδ.le).trans_lt hn
  simpa using diff.add limT

/-- prob.limits.clt.proof-by-moments. Cut the summands, let the moments satisfy the recursion of
the normal moments in the limit, and return to the given variables. -/
theorem clt {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2) :
    Weak.CdfConv (fun n => P.map (S X m s n)) (gaussianReal 0 1) ∧
    ∀ a b : ℝ, a < b → Tendsto (fun n => P.real {ω | a < S X m s n ω ∧ S X m s n ω ≤ b})
      atTop (𝓝 (∫ x in Ioc a b, gaussianPDFReal 0 1 x)) :=
  Standardise.reduce mx ind same hs mean variance fun _ => standard

end Arche.Lessons.CentralLimit.CltMoments
