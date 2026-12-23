import Mathlib
import Arche.Lessons.Partitions.Growth

namespace Arche.Lessons.QSeries.Growth
noncomputable section

open Finset Real Filter Topology
open Arche.Lessons.Partitions.Growth (p upper series)

/-! ### The product for the generating function -/

/-- The number of partitions of `n` all of whose parts exceed `M`. -/
def r (M n : ℕ) : ℕ := Fintype.card {u : Nat.Partition n // ∀ i ∈ u.parts, M < i}

lemma r_le (M n : ℕ) : (r M n : ℝ) ≤ p n := by
  unfold r p
  exact_mod_cast Fintype.card_subtype_le _

lemma r_none (n : ℕ) : (r 0 n : ℝ) = p n := by
  unfold r p
  congr 1
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun u i hi => u.parts_pos hi)

lemma r_zero (M : ℕ) : r M 0 = 1 := by
  unfold r
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨default, by simp⟩, fun u => Subtype.ext (Subsingleton.elim _ _)⟩

lemma r_small (M n : ℕ) (h : 0 < n) (hn : n ≤ M) : r M n = 0 := by
  unfold r
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨u, hu⟩ => ?_⟩
  have ne : u.parts ≠ 0 := by
    intro e
    have := u.parts_sum
    rw [e, Multiset.sum_zero] at this
    omega
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero ne
  have := hu i hi
  have := Nat.Partition.le_of_mem_parts hi
  omega

/-- Either the part `M+1` does not occur, or one such part can be removed. -/
lemma r_step (M n : ℕ) :
    r M n = r (M+1) n + if M+1 ≤ n then r M (n-(M+1)) else 0 := by
  classical
  let A := {u : Nat.Partition n // ∀ i ∈ u.parts, M < i}
  have split := Fintype.card_subtype_compl (fun u : A => M+1 ∈ u.val.parts)
  have le := Fintype.card_subtype_le (fun u : A => M+1 ∈ u.val.parts)
  have out : Fintype.card {u : A // ¬ M+1 ∈ u.val.parts} = r (M+1) n := by
    apply Fintype.card_congr
    refine ⟨fun u => ⟨u.1.1, fun i hi => ?_⟩, fun u => ⟨⟨u.1, fun i hi => ?_⟩, fun h => ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · have := u.1.2 i hi
      have : i ≠ M+1 := fun e => u.2 (e ▸ hi)
      omega
    · have := u.2 i hi; omega
    · exact absurd (u.2 _ h) (lt_irrefl _)
  have inn : Fintype.card {u : A // M+1 ∈ u.val.parts} =
      if M+1 ≤ n then r M (n-(M+1)) else 0 := by
    split_ifs with hn
    · let e := Nat.Partition.partitionWithPartEquiv (n := n) (a := M+1) (by omega) hn
      apply Fintype.card_congr
      refine ⟨fun u => ⟨e ⟨u.1.1, u.2⟩, fun i hi => ?_⟩,
        fun u => ⟨⟨(e.symm u.1).1, fun i hi => ?_⟩, (e.symm u.1).2⟩, fun u => ?_, fun u => ?_⟩
      · rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact u.1.2 i (Multiset.mem_of_mem_erase hi)
      · rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hi
        rcases Multiset.mem_cons.mp hi with h | h
        · omega
        · exact u.2 i h
      · apply Subtype.ext; apply Subtype.ext; simp
      · apply Subtype.ext; simp
    · rw [Fintype.card_eq_zero_iff]
      exact ⟨fun u => hn (Nat.Partition.le_of_mem_parts u.2)⟩
  unfold r at *
  change Fintype.card A = _
  rw [← out, ← inn]
  omega

def P (x : ℝ) := ∑' n, p n * x^n

section
variable {x : ℝ} (hx : 0 < x) (h : x < 1)
include hx h

omit hx h in
lemma p_nonneg (n : ℕ) : 0 ≤ p n := by unfold p; positivity

lemma r_summable (M : ℕ) : Summable fun n => (r M n : ℝ) * x^n :=
  (series hx h).1.of_nonneg_of_le (fun n => by positivity)
    fun n => mul_le_mul_of_nonneg_right (r_le M n) (by positivity)

lemma factor (M : ℕ) :
    (∑' n, (r M n : ℝ) * x^n) * (1-x^(M+1)) = ∑' n, (r (M+1) n : ℝ) * x^n := by
  have s := r_summable hx h M
  have shift : HasSum (fun n => ((if M+1 ≤ n then r M (n-(M+1)) else 0 : ℕ) : ℝ) * x^n)
      ((∑' n, (r M n : ℝ) * x^n) * x^(M+1)) := by
    have inj : Function.Injective (fun n : ℕ => n+(M+1)) := add_left_injective _
    rw [← inj.hasSum_iff]
    · convert s.hasSum.mul_right (x^(M+1)) using 1
      funext n
      simp only [Function.comp]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel, pow_add, mul_assoc]
    · intro n hn
      have : ¬ M+1 ≤ n := fun g => hn ⟨n-(M+1), by simp; omega⟩
      simp [this]
  have := (r_summable hx h (M+1)).hasSum.add shift
  have e : (fun n => (r M n : ℝ) * x^n) = fun n => (r (M+1) n : ℝ) * x^n +
      ((if M+1 ≤ n then r M (n-(M+1)) else 0 : ℕ) : ℝ) * x^n := by
    funext n
    rw [← add_mul, ← Nat.cast_add, ← r_step]
  rw [← e] at this
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]
  exact this.tsum_eq

lemma partialProduct (M : ℕ) :
    P x * ∏ m ∈ range M, (1-x^(m+1)) = ∑' n, (r M n : ℝ) * x^n := by
  induction M with
  | zero => simp [P, r_none]
  | succ M ih => rw [prod_range_succ, ← mul_assoc, ih, factor hx h]

lemma rest : Tendsto (fun M => ∑' n, (r M n : ℝ) * x^n) atTop (𝓝 1) := by
  have := tendsto_tsum_of_dominated_convergence (f := fun M n => (r M n : ℝ) * x^n)
    (g := fun n : ℕ => if n = 0 then (1:ℝ) else 0) (𝓕 := atTop) (series hx h).1 (by
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with M hM
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [r_zero]
      · simp [r_small M n hn hM, hn.ne'])
    (Eventually.of_forall fun M n => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (r_le M n) (by positivity))
  simpa using this

lemma P_pos : 1 ≤ P x := by
  have := (series hx h).1.le_tsum 0 (fun i _ => mul_nonneg (p_nonneg i) (by positivity))
  simpa [P, p] using this

/-- The logarithm of `P = ∏ 1/(1-x^m)`. -/
lemma logP : HasSum (fun m : ℕ => -log (1-x^(m+1))) (log (P x)) := by
  have pos (m : ℕ) : 0 < 1-x^(m+1) := sub_pos.mpr (pow_lt_one₀ hx.le h (by omega))
  have Pp := (zero_lt_one.trans_le (P_pos hx h))
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have T := (rest hx h).log one_ne_zero
    simp_rw [← partialProduct hx h] at T
    have e (M : ℕ) : log (P x * ∏ m ∈ range M, (1-x^(m+1))) =
        log (P x) - ∑ m ∈ range M, -log (1-x^(m+1)) := by
      rw [log_mul Pp.ne' (prod_pos fun m _ => pos m).ne', Real.log_prod fun m _ => (pos m).ne',
        sum_neg_distrib, sub_neg_eq_add]
    simp_rw [e, log_one] at T
    simpa using (tendsto_const_nhds (x := log (P x))).sub T
  · intro m
    exact neg_nonneg.mpr (log_nonpos (pos m).le (by linarith [pow_pos hx (m+1)]))

/-- Expand every logarithm and exchange the two sums. -/
lemma doubleSum :
    HasSum (fun k : ℕ => x^(k+1)/(1-x^(k+1))/((k:ℝ)+1)) (log (P x)) := by
  have rows (m : ℕ) : HasSum (fun k : ℕ => (x^(m+1))^(k+1)/((k:ℝ)+1)) (-log (1-x^(m+1))) :=
    hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ hx.le h (by omega))
  have s : Summable (fun z : ℕ × ℕ => (x^(z.1+1))^(z.2+1)/((z.2:ℝ)+1)) := by
    rw [summable_prod_of_nonneg (fun z => by positivity)]
    refine ⟨fun m => (rows m).summable, ?_⟩
    simp_rw [fun m => (rows m).tsum_eq]
    exact (logP hx h).summable
  have total := s.hasSum.prod_fiberwise rows
  rw [← total.unique (logP hx h)]
  have swapped := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr s.hasSum
  refine swapped.prod_fiberwise fun k => ?_
  have geo := (hasSum_geometric_of_lt_one (pow_nonneg hx.le (k+1))
    (pow_lt_one₀ hx.le h (by omega))).mul_left (x^(k+1)) |>.div_const ((k:ℝ)+1)
  rw [div_eq_mul_inv (x^(k+1))]
  convert geo using 1
  funext m
  simp only [Function.comp, Equiv.prodComm_apply, Prod.swap]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  ring_nf
end

/-! ### Step 1 -/

def c : ℝ := π*√(2/3)
lemma c_pos : 0 < c := by unfold c; positivity
lemma c_sq : c^2/4 = π^2/6 := by
  unfold c
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- `P(t)` in the notation of the proof. -/
def Q (t : ℝ) := P (exp (-t))

lemma logQ (t : ℝ) (ht : 0 < t) :
    HasSum (fun k : ℕ => 1/((k:ℝ)+1)^2 * (((k+1)*t)/(exp ((k+1)*t)-1))) (t*log (Q t)) := by
  have H := (doubleSum (exp_pos (-t)) (exp_lt_one_iff.mpr (by linarith))).mul_left t
  unfold Q
  convert H using 1
  funext k
  have e : exp (-t)^(k+1) = (exp ((k+1)*t))⁻¹ := by
    rw [← exp_natCast_mul, ← exp_neg]; push_cast; ring_nf
  have pos : 1 < exp (((k:ℝ)+1)*t) := one_lt_exp_iff.mpr (by positivity)
  have : exp (((k:ℝ)+1)*t) - 1 ≠ 0 := by linarith
  rw [e]
  field_simp

/-- nt.q-series.growth.proof, step 1. -/
theorem nearOne : Tendsto (fun t => t*log (Q t)) (𝓝[>] 0) (𝓝 (c^2/4)) := by
  have base : HasSum (fun k : ℕ => 1/((k:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have T := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0:ℝ))
    (f := fun t (k:ℕ) => 1/((k:ℝ)+1)^2 * (((k+1)*t)/(exp ((k+1)*t)-1)))
    (g := fun k : ℕ => 1/((k:ℝ)+1)^2) base.summable (by
      intro k
      have d : Tendsto (fun y : ℝ => (exp y - 1)/y) (𝓝[≠] 0) (𝓝 1) := by
        have := (hasDerivAt_exp 0).tendsto_slope
        simpa [slope_fun_def_field] using this
      have g : Tendsto (fun t : ℝ => ((k:ℝ)+1)*t) (𝓝[>] 0) (𝓝[≠] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have : Tendsto (fun t : ℝ => ((k:ℝ)+1)*t) (𝓝 0) (𝓝 (((k:ℝ)+1)*0)) :=
            tendsto_const_nhds.mul tendsto_id
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have : (0:ℝ) < t := ht
          have : 0 < ((k:ℝ)+1)*t := by positivity
          exact this.ne'
      have := ((d.comp g).inv₀ one_ne_zero).const_mul (1/((k:ℝ)+1)^2)
      simpa [Function.comp_def, inv_div] using this)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht k
      have ht : (0:ℝ) < t := ht
      have pos : 0 < ((k:ℝ)+1)*t := by positivity
      have b := add_one_lt_exp pos.ne'
      have : 0 < exp (((k:ℝ)+1)*t) - 1 := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      rw [div_le_one this]
      linarith)
  rw [base.tsum_eq, ← c_sq] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (logQ t ht).tsum_eq

/-! ### Step 2 -/

/-- The place of the greatest terms. -/
def centre (t : ℝ) := c^2/(4*t^2)

lemma square (t : ℝ) (ht : 0 < t) (n : ℕ) :
    c*√n-n*t = c^2/(4*t) - t*(√n-√(centre t))^2 := by
  have e : √(centre t) = c/(2*t) := by
    rw [centre, show c^2/(4*t^2) = (c/(2*t))^2 by ring]
    exact Real.sqrt_sq (div_nonneg c_pos.le (by positivity))
  rw [e, sub_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp
  ring

/-- Far from `M` the square is at least `η max(n,M)`, here with `η = δ²/16`. -/
lemma far (δ M y : ℝ) (hδ : 0 < δ) (h : δ < 1) (hM : 0 < M) (hy : 0 ≤ y)
    (a : δ*M < |y-M|) : δ^2/16 * max y M ≤ (√y-√M)^2 := by
  have s₁ := Real.sq_sqrt hy
  have s₂ := Real.sq_sqrt hM.le
  have n₁ := Real.sqrt_nonneg y
  have n₂ := Real.sqrt_pos.mpr hM
  have prod : (y-M)^2 = (√y-√M)^2*(√y+√M)^2 := by
    calc
      _ = (√y^2-√M^2)^2 := by rw [s₁, s₂]
      _ = _ := by ring
  have mp : 0 < max y M := lt_max_of_lt_right hM
  have sum : (√y+√M)^2 ≤ 4*max y M := by
    nlinarith [sq_nonneg (√y-√M), le_max_left y M, le_max_right y M]
  have dist : δ/2*max y M ≤ |y-M| := by
    rcases le_total y M with g | g
    · rw [max_eq_right g]; nlinarith
    · rw [max_eq_left g]
      rw [abs_of_nonneg (by linarith)] at a ⊢
      nlinarith
  have sq : (δ/2*max y M)^2 ≤ (y-M)^2 := by
    rw [← sq_abs (y-M)]
    exact pow_le_pow_left₀ (by positivity) dist 2
  have : (δ/2*max y M)^2 ≤ (√y-√M)^2*(4*max y M) :=
    sq.trans (prod.le.trans (mul_le_mul_of_nonneg_left sum (sq_nonneg _)))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*max y M)
  linarith

lemma upper' (n : ℕ) : p n ≤ exp (c*√n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p]
  · apply (upper n hn).trans_eq
    rw [c, mul_assoc, ← Real.sqrt_mul (by norm_num)]
    ring_nf

def termAt (t : ℝ) (n : ℕ) := p n * exp (-t)^n
def Near (δ t : ℝ) (n : ℕ) : Prop := |(n:ℝ)-centre t| ≤ δ*centre t

lemma farTerm (δ t : ℝ) (hδ : 0 < δ) (h : δ < 1) (ht : 0 < t) (n : ℕ) (hn : ¬Near δ t n) :
    termAt t n ≤ exp (c^2/(4*t)*(1-δ^2/16/2)) * exp (-(t*(δ^2/16)/2))^n := by
  have cp := c_pos
  have M : 0 < centre t := by unfold centre; positivity
  have f := far δ (centre t) n hδ h M (Nat.cast_nonneg n) (not_le.mp hn)
  have m : ((n:ℝ)+centre t)/2 ≤ max (n:ℝ) (centre t) := by
    linarith [le_max_left (n:ℝ) (centre t), le_max_right (n:ℝ) (centre t)]
  have g := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ δ^2/16)).trans f) ht.le
  have e : t*centre t = c^2/(4*t) := by unfold centre; field_simp
  calc
    _ ≤ exp (c*√n)*exp (-t)^n := mul_le_mul_of_nonneg_right (upper' n) (by positivity)
    _ = exp (c*√n-n*t) := by rw [← exp_natCast_mul, ← exp_add]; ring_nf
    _ ≤ exp (c^2/(4*t)*(1-δ^2/16/2) + n*(-(t*(δ^2/16)/2))) := by
      apply exp_le_exp.mpr
      rw [square t ht, ← e]
      linarith
    _ = _ := by rw [exp_add, exp_natCast_mul]

/-- The bound for all distant terms is less than half of the sum. -/
lemma small (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), exp (c^2/(4*t)*(1-η/2)) * (1-exp (-(t*η/2)))⁻¹ ≤ Q t/2 := by
  have cp := c_pos
  have tl : Tendsto (fun t : ℝ => t*log (8/η) - log t*t) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun t : ℝ => t*log (8/η)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t*log (8/η)) (𝓝 0) (𝓝 (0*log (8/η))) :=
        tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using a.sub (tendsto_log_mul_rpow_nhdsGT_zero one_pos)
  have gap : 0 < c^2/4*(η/4) := by positivity
  have e₁ := nearOne.eventually (lt_mem_nhds (show c^2/4*(1-η/4) < c^2/4 by linarith))
  have e₂ := tl.eventually (gt_mem_nhds gap)
  have e₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 2/η :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [e₁, e₂, e₃, self_mem_nhdsWithin] with t h₁ h₂ h₃ ht
  have ht : (0:ℝ) < t := ht
  have Qp : 0 < Q t := zero_lt_one.trans_le
    (P_pos (exp_pos _) (exp_lt_one_iff.mpr (by linarith)))
  let y := t*η/2
  have yp : 0 < y := by positivity
  have y1 : y < 1 := by
    have := (lt_div_iff₀ hη).mp h₃
    unfold y; linarith
  have low : y/2 ≤ 1-exp (-y) := by
    have a := add_one_le_exp y
    have b : exp (-y) ≤ (1+y)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith)
    have : (1+y)⁻¹ ≤ 1-y/2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have inv : (1-exp (-y))⁻¹ ≤ (y/2)⁻¹ := inv_anti₀ (by positivity) low
  refine (mul_le_mul_of_nonneg_left inv (exp_pos _).le).trans ?_
  have e : (y/2)⁻¹ = exp (log (8/η)-log t)/2 := by
    rw [← log_div (by positivity) ht.ne', exp_log (by positivity)]
    unfold y; field_simp; norm_num
  rw [e, ← mul_div_assoc, ← exp_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← le_log_iff_exp_le Qp]
  apply le_of_mul_le_mul_left _ ht
  have : t*(c^2/(4*t)*(1-η/2)+(log (8/η)-log t)) =
      c^2/4*(1-η/2)+(t*log (8/η)-log t*t) := by field_simp
  rw [this]
  linarith

open Classical in
/-- nt.q-series.growth.proof, step 2. The terms near `M` contribute at least half. -/
theorem mainTerms (δ : ℝ) (hδ : 0 < δ) (h : δ < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Q t/2 ≤ ∑' n, if Near δ t n then termAt t n else 0 := by
  filter_upwards [small (δ^2/16) (by positivity), self_mem_nhdsWithin] with t hs ht
  have ht : (0:ℝ) < t := ht
  have lt : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have s : Summable (termAt t) := (series (exp_pos _) lt).1
  have nn (n : ℕ) : 0 ≤ termAt t n := mul_nonneg (p_nonneg n) (by positivity)
  have s₁ : Summable fun n => if Near δ t n then termAt t n else 0 :=
    s.of_nonneg_of_le (fun n => by split_ifs <;> simp [nn]) (fun n => by split_ifs <;> simp [nn])
  have s₂ : Summable fun n => if Near δ t n then 0 else termAt t n :=
    s.of_nonneg_of_le (fun n => by split_ifs <;> simp [nn]) (fun n => by split_ifs <;> simp [nn])
  have all : Q t = (∑' n, if Near δ t n then termAt t n else 0) +
      ∑' n, if Near δ t n then 0 else termAt t n := by
    rw [← s₁.tsum_add s₂]
    apply tsum_congr
    intro n
    split_ifs <;> simp [termAt]
  have geo := (hasSum_geometric_of_lt_one (exp_pos (-(t*(δ^2/16)/2))).le
    (exp_lt_one_iff.mpr (by have : 0 < t*(δ^2/16)/2 := by positivity
                            linarith))).mul_left (exp (c^2/(4*t)*(1-δ^2/16/2)))
  have : (∑' n, if Near δ t n then 0 else termAt t n) ≤ Q t/2 := by
    refine le_trans (hasSum_le (fun n => ?_) s₂.hasSum geo) hs
    split_ifs with hn
    · positivity
    · exact farTerm δ t hδ h ht n hn
  linarith

/-! ### Step 3 -/

lemma increasing : Monotone p := by
  apply monotone_nat_of_le_succ
  intro n
  unfold p
  norm_cast
  let f : Nat.Partition n → Nat.Partition (n+1) := fun u =>
    ⟨1 ::ₘ u.parts, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · omega
      · exact u.parts_pos hi, by rw [Multiset.sum_cons, u.parts_sum, add_comm]⟩
  apply Fintype.card_le_of_injective f
  intro u v e
  apply Nat.Partition.ext
  exact (Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts e)

lemma p_pos (n : ℕ) : 0 < p n :=
  lt_of_lt_of_le (by simp [p]) (increasing (Nat.zero_le n))

/-- The time for which `N = (1+δ)M`. -/
def time (δ : ℝ) (N : ℕ) := c*√(1+δ)/(2*√N)

/-- At most `N+1` terms are near `M`, and `p` increases. -/
lemma largeTerm (δ t : ℝ) (ht : 0 < t) (N : ℕ)
    (hN : (1+δ)*centre t = N)
    (H : open Classical in Q t/2 ≤ ∑' n, if Near δ t n then termAt t n else 0) :
    (1-δ)*(c^2/(4*t)) + log (Q t) - log (2*(N+1)) ≤ log (p N) := by
  classical
  have cp := c_pos
  have M : 0 < centre t := by unfold centre; positivity
  have lt : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have Qp : 0 < Q t := zero_lt_one.trans_le (P_pos (exp_pos _) lt)
  have e : t*centre t = c^2/(4*t) := by unfold centre; field_simp
  have b : (∑' n, if Near δ t n then termAt t n else 0) ≤
      (N+1)*(p N*exp (-((1-δ)*(c^2/(4*t))))) := by
    rw [tsum_eq_sum (s := range (N+1))]
    · calc
        _ ≤ ∑ _n ∈ range (N+1), p N*exp (-((1-δ)*(c^2/(4*t)))) := by
          apply sum_le_sum
          intro n hn
          split_ifs with near
          · have g := (abs_le.mp near).1
            apply mul_le_mul (increasing (Nat.lt_succ_iff.mp (mem_range.mp hn))) _
              (by positivity) (p_pos N).le
            rw [← exp_natCast_mul, exp_le_exp, ← e]
            nlinarith
          · exact mul_nonneg (p_pos N).le (exp_pos _).le
        _ = _ := by simp
    · intro n hn
      rw [ite_eq_right]
      intro near
      have g := (abs_le.mp near).2
      apply hn
      rw [mem_range, Nat.lt_succ_iff, ← Nat.cast_le (α := ℝ), ← hN]
      linarith
  have key : Q t ≤ p N*(2*(N+1))*exp (-((1-δ)*(c^2/(4*t)))) := by linarith
  have pp := p_pos N
  have L := log_le_log Qp key
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul pp.ne' (by positivity)] at L
  linarith

lemma time_tendsto (δ : ℝ) (hδ : 0 < δ) : Tendsto (time δ) atTop (𝓝[>] 0) := by
  have cp := c_pos
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have : Tendsto (fun N : ℕ => 2*√(N:ℝ)) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    exact this.const_div_atTop _
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have : (0:ℝ) < N := by exact_mod_cast hN
    change 0 < time δ N
    unfold time
    positivity

lemma logSmall : Tendsto (fun N : ℕ => log (2*((N:ℝ)+1))/√N) atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => log x/√x) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    simpa [Real.sqrt_eq_rpow] using this
  have b : Tendsto (fun N : ℕ => 2*((N:ℝ)+1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have d := (a.comp b).mul_const 2
  rw [zero_mul] at d
  apply squeeze_zero' _ _ d
  · exact Eventually.of_forall fun N => div_nonneg (log_nonneg (by
      have : (0:ℝ) ≤ N := Nat.cast_nonneg N
      linarith)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have np : (1:ℝ) ≤ N := by exact_mod_cast hN
    have s : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
    have g : √(2*((N:ℝ)+1)) ≤ 2*√N := by
      rw [show 2*√(N:ℝ) = √(4*N) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have l : 0 ≤ log (2*((N:ℝ)+1)) := log_nonneg (by linarith)
    have s' : 0 < √(2*((N:ℝ)+1)) := Real.sqrt_pos.mpr (by linarith)
    simp only [Function.comp]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ s s']
    nlinarith

/-- The lower bound found for one `δ`. -/
lemma liminf (δ : ℝ) (hδ : 0 < δ) (h : δ < 1) (b : ℝ) (hb : b < c*(1-δ/2)/√(1+δ)) :
    ∀ᶠ N : ℕ in atTop, b < log (p N)/√N := by
  have cp := c_pos
  have dp : 0 < √(1+δ) := Real.sqrt_pos.mpr (by linarith)
  have T : Tendsto (fun N : ℕ => (1-δ)*(c/(2*√(1+δ))) +
      time δ N*log (Q (time δ N))*(2/(c*√(1+δ))) - log (2*((N:ℝ)+1))/√N) atTop
      (𝓝 ((1-δ)*(c/(2*√(1+δ))) + c^2/4*(2/(c*√(1+δ))) - 0)) :=
    (((nearOne.comp (time_tendsto δ hδ)).mul_const _).const_add _).sub logSmall
  have lim : (1-δ)*(c/(2*√(1+δ))) + c^2/4*(2/(c*√(1+δ))) - 0 = c*(1-δ/2)/√(1+δ) := by
    field_simp; ring
  rw [lim] at T
  filter_upwards [T.eventually (lt_mem_nhds hb), (time_tendsto δ hδ).eventually (mainTerms δ hδ h),
    eventually_gt_atTop 0] with N hN main pos
  have np : (0:ℝ) < N := by exact_mod_cast pos
  have s : 0 < √(N:ℝ) := Real.sqrt_pos.mpr np
  have tp : 0 < time δ N := by unfold time; positivity
  have sq := Real.sq_sqrt np.le
  have sd := Real.sq_sqrt (show 0 ≤ 1+δ by linarith)
  have cen : (1+δ)*centre (time δ N) = N := by
    unfold centre time
    rw [div_pow, mul_pow, mul_pow, sq, sd]
    field_simp
    norm_num
  have L := largeTerm δ _ tp N cen main
  refine hN.trans_le ?_
  rw [le_div_iff₀ s]
  refine le_trans (le_of_eq ?_) L
  have e₁ : c^2/(4*time δ N) = c/(2*√(1+δ))*√N := by unfold time; field_simp; ring
  have e₂ : time δ N*(2/(c*√(1+δ)))*√N = 1 := by unfold time; field_simp
  rw [e₁, sub_mul, add_mul, div_mul_cancel₀ _ s.ne']
  linear_combination log (Q (time δ N)) * e₂

/-- nt.q-series.growth.proof. The logarithm of the number of partitions of `n`,
divided by `√n`, tends to `π√(2/3)`. -/
theorem growth :
    Tendsto (fun n : ℕ => log (Fintype.card (Nat.Partition n))/√n) atTop (𝓝 (π*√(2/3))) := by
  change Tendsto (fun n : ℕ => log (p n)/√n) atTop (𝓝 c)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have T : Tendsto (fun δ : ℝ => c*(1-δ/2)/√(1+δ)) (𝓝[>] 0) (𝓝 c) := by
      have num : ContinuousAt (fun δ : ℝ => c*(1-δ/2)) 0 :=
        (continuous_const.mul (continuous_const.sub (continuous_id.div_const 2))).continuousAt
      have den : ContinuousAt (fun δ : ℝ => √(1+δ)) 0 :=
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt
      have lim := (num.tendsto.div den.tendsto (by simp)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have e : c*(1-0/2)/√(1+0) = c := by simp
      rwa [e] at lim
    have lt1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    obtain ⟨δ, h₁, h₂, h₃⟩ :=
      ((T.eventually (lt_mem_nhds hb)).and (lt1.and self_mem_nhdsWithin)).exists
    exact liminf δ h₃ h₂ b h₁
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine lt_of_le_of_lt ?_ hb
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hN))]
    exact (log_le_iff_le_exp (p_pos N)).mpr (upper' N)

end
end Arche.Lessons.QSeries.Growth
