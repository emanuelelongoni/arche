import Arche.Lessons.PadicAnalysis.Sums

/-! The proof by functions modulo `p`. Mathlib's own theorem of Mahler is not used. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Mahler
open Shared Sums

variable {p : ℕ} [hp : Fact p.Prime]

/-! Step 1: the coefficients are determined. -/

/-- The differences may be taken term by term, and `Δ (x choose n) = (x choose (n-1))`. -/
lemma difference {f : ℤ_[p] → ℚ_[p]} {a : ℕ → ℚ_[p]}
    (h : ∀ x, Sums (fun n => a n * binom x n) (f x)) (x : ℤ_[p]) :
    Sums (fun n => a (n+1) * binom x n) (fwdDiff 1 f x) := by
  have := sums_succ.mp ((h (x+1)).sub (h x))
  simp only [binom_zero, sub_self, sub_zero] at this
  exact this.congr fun n => by rw [← mul_sub, binom_succ]

/-- A representation gives `a n = (Δ^n f)(0)`. -/
lemma determined {f : ℤ_[p] → ℚ_[p]} {a : ℕ → ℚ_[p]}
    (h : ∀ x, Sums (fun n => a n * binom x n) (f x)) (n : ℕ) : a n = coeffs f n := by
  have it : ∀ x, Sums (fun i => a (i+n) * binom x i) ((fwdDiff 1)^[n] f x) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun x => (difference ih x).congr fun i => by rw [add_right_comm, add_assoc]
  rw [← coeffs_eq]
  refine Sums.unique ?_ (it 0)
  have := sums_finite (x := fun i => a (i+n) * binom (0 : ℤ_[p]) i) 1 fun i hi => by
    rw [← Nat.cast_zero, binom_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  simpa [binom_zero] using this

/-! Step 2: functions with values modulo `p`. -/

/-- The binomial coefficient as a `p`-adic integer. -/
noncomputable def chooseInt (x : ℤ_[p]) (n : ℕ) : ℤ_[p] := ⟨binom x n, binom_norm x n⟩

lemma chooseInt_nat (m n : ℕ) : chooseInt (m : ℤ_[p]) n = m.choose n :=
  Subtype.ext (by simp [chooseInt, binom_nat])

lemma chooseInt_continuous (n : ℕ) : Continuous fun x : ℤ_[p] => chooseInt x n :=
  (binom_continuous n).subtype_mk _

lemma toZMod_eq_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

lemma toZMod_continuous : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine continuous_discrete_rng.mpr fun b => ?_
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1, one_pos, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← toZMod_eq_zero, map_sub, sub_eq_zero] at hy
  exact hy.trans hx

/-- As `ℤ_p` is compact, a continuous function to `𝔽_p` depends only on `x` modulo `p ^ k`. -/
lemma depends {g : ℤ_[p] → ZMod p} (hg : Continuous g) :
    ∃ k : ℕ, ∀ x y : ℤ_[p], ‖x - y‖ ≤ ((p:ℝ)⁻¹)^k → g x = g y := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun b => g ⁻¹' {b})
    isCompact_univ (fun b => (isOpen_discrete _).preimage hg)
    (fun x _ => Set.mem_iUnion.mpr ⟨g x, rfl⟩)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p))
  refine ⟨k, fun x y hxy => ?_⟩
  obtain ⟨b, hb⟩ := h x (Set.mem_univ x)
  have e1 : g x = b := hb (Metric.mem_ball_self hδ)
  have e2 : g y = b := hb (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hxy.trans_lt hk)
  rw [e1, e2]

/-- For `n < p ^ k` the function `x ↦ (x choose n)` modulo `p` has the period `p ^ k`. -/
lemma period {k n : ℕ} (hn : n < p^k) (m : ℕ) :
    ((m + p^k).choose n : ZMod p) = m.choose n := by
  rw [add_comm, Nat.add_choose_eq, Nat.cast_sum, sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hij ne
    have e : i + j = n := mem_antidiagonal.mp hij
    have i0 : i ≠ 0 := fun h => ne (by rw [h] at e ⊢; rw [← e, zero_add])
    have := (ZMod.natCast_eq_zero_iff _ _).mpr
      (hp.out.dvd_choose_pow (n := k) i0 (by omega))
    simp [this]
  · simp

lemma period_mod {k n : ℕ} (hn : n < p^k) (m : ℕ) :
    ((m % p^k).choose n : ZMod p) = m.choose n := by
  conv_rhs => rw [← Nat.mod_add_div m (p^k)]
  induction m / p^k with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, ← add_assoc, period hn, ih]

/-- The same period for `p`-adic integers: modulo `p` the value at `x` is the value at a natural
number `i < p ^ k` close to `x`. -/
lemma residue {k : ℕ} (x : ℤ_[p]) : ∃ i < p^k, ‖x - i‖ ≤ ((p:ℝ)⁻¹)^k ∧
    ∀ n < p^k, PadicInt.toZMod (chooseInt x n) = (i.choose n : ZMod p) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have pos : 0 < p^k := pow_pos hp.out.pos k
  choose l hl using fun n => depends (toZMod_continuous.comp (chooseInt_continuous (p := p) n))
  let L := k + ∑ n ∈ range (p^k), l n
  obtain ⟨m, hm⟩ := PadicInt.denseRange_natCast.exists_dist_lt x
    (show 0 < ((p:ℝ)⁻¹)^L by positivity)
  rw [dist_eq_norm] at hm
  have mono {i : ℕ} (hi : i ≤ L) : ‖x - m‖ ≤ ((p:ℝ)⁻¹)^i := hm.le.trans
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ pp.le) hi)
  refine ⟨m % p^k, Nat.mod_lt _ pos, ?_, fun n hn => ?_⟩
  · have : ‖(m:ℤ_[p]) - (m % p^k : ℕ)‖ ≤ ((p:ℝ)⁻¹)^k := by
      nth_rw 1 [← Nat.mod_add_div m (p^k)]
      push_cast
      rw [add_sub_cancel_left, norm_mul, norm_pow, PadicInt.norm_p]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    rw [← sub_add_sub_cancel x (m:ℤ_[p])]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (mono (Nat.le_add_right _ _)) this)
  · have := hl n x m (mono (le_add_left
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hn))))
    simp only [Function.comp_apply, chooseInt_nat, map_natCast] at this
    rw [this, period_mod hn]

/-- The binomial functions with `n < N` are linearly independent on `0, …, N-1`, as
`(n choose n) = 1` and `(x choose n) = 0` for `x < n`. -/
lemma independent (N : ℕ) :
    LinearIndependent (ZMod p) fun (n : Fin N) (i : Fin N) => ((i:ℕ).choose n : ZMod p) := by
  rw [Fintype.linearIndependent_iff]
  intro c h n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    have := congrFun h n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [sum_eq_single n] at this
    · simpa using this
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [ih j lt, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt gt, Nat.cast_zero, mul_zero]
    · simp

/-- Step 2. Each continuous function to `𝔽_p` is a finite sum of binomial functions modulo `p`. -/
lemma modulo {g : ℤ_[p] → ZMod p} (hg : Continuous g) : ∃ (N : ℕ) (c : ℕ → ZMod p),
    ∀ x, g x = ∑ n ∈ range N, c n * PadicInt.toZMod (chooseInt x n) := by
  obtain ⟨k, hk⟩ := depends hg
  have : Nonempty (Fin (p^k)) := ⟨⟨0, pow_pos hp.out.pos k⟩⟩
  -- `p ^ k` independent functions in a space of dimension `p ^ k` are a basis
  have span := (independent (p := p) (p^k)).span_eq_top_of_card_eq_finrank (by simp)
  have mem : (fun i : Fin (p^k) => g ((i:ℕ) : ℤ_[p])) ∈
      Submodule.span (ZMod p) (Set.range fun (n : Fin (p^k)) (i : Fin (p^k)) =>
        ((i:ℕ).choose n : ZMod p)) := span ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
  refine ⟨p^k, fun n => if h : n < p^k then c ⟨n, h⟩ else 0, fun x => ?_⟩
  obtain ⟨i, hi, near, val⟩ := residue (k := k) x
  rw [hk x i near, ← congrFun hc ⟨i, hi⟩, ← Fin.sum_univ_eq_sum_range
    (fun n => (if h : n < p^k then c ⟨n, h⟩ else 0) * PadicInt.toZMod (chooseInt x n))]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun n _ => by simp [val n n.2]

/-! Step 3: approximation in steps. -/

/-- One step: `f - s₀ = p f₁` with a finite sum `s₀` and a continuous `f₁`. -/
lemma correct (f : C(ℤ_[p], ℤ_[p])) : ∃ (f₁ : C(ℤ_[p], ℤ_[p])) (N : ℕ) (c : ℕ → ℤ_[p]),
    (∀ n, N ≤ n → c n = 0) ∧
    ∀ x, (f x : ℚ_[p]) = ∑ n ∈ range N, (c n : ℚ_[p]) * binom x n + p * f₁ x := by
  obtain ⟨N, d, hd⟩ := modulo (toZMod_continuous.comp f.continuous)
  let c (n : ℕ) : ℤ_[p] := if n < N then ((d n).val : ℤ_[p]) else 0
  let r (x : ℤ_[p]) : ℤ_[p] := f x - ∑ n ∈ range N, c n * chooseInt x n
  have nz : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have pp : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have small (x : ℤ_[p]) : ‖(r x : ℚ_[p]) / p‖ ≤ 1 := by
    have : PadicInt.toZMod (r x) = 0 := by
      have := hd x
      simp only [Function.comp_apply] at this
      rw [map_sub, this, map_sum, sub_eq_zero]
      exact sum_congr rfl fun n hn => by simp [c, mem_range.mp hn]
    rw [toZMod_eq_zero, PadicInt.norm_lt_one_iff_dvd] at this
    obtain ⟨y, hy⟩ := this
    rw [hy, PadicInt.coe_mul, PadicInt.coe_natCast, mul_div_cancel_left₀ _ nz]
    exact y.2
  have cont : Continuous fun x => (r x : ℚ_[p]) / p := by
    refine (continuous_subtypeVal.comp ?_).div_const _
    exact f.continuous.sub (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (chooseInt_continuous n))
  refine ⟨⟨fun x => ⟨(r x : ℚ_[p]) / p, small x⟩, cont.subtype_mk _⟩, N, c,
    fun n hn => ite_eq_right (by omega), fun x => ?_⟩
  change _ = _ + (p:ℚ_[p]) * ((r x : ℚ_[p]) / p)
  rw [mul_div_cancel₀ _ nz]
  have e (n : ℕ) : ((c n * chooseInt x n : ℤ_[p]) : ℚ_[p]) = c n * binom x n := PadicInt.coe_mul _ _
  simp only [r, PadicInt.coe_sub, PadicInt.coe_sum, e]
  ring

/-- Step 3 for functions with values in `ℤ_p`: the coefficients in `s₀ + p s₁ + p² s₂ + ⋯` can be
collected. -/
lemma integral_case (f : C(ℤ_[p], ℤ_[p])) : ∃ a : ℕ → ℚ_[p], Tendsto a atTop (𝓝 0) ∧
    ∀ x, Sums (fun n => a n * binom x n) (f x : ℚ_[p]) := by
  choose next N c hc eq using correct (p := p)
  let F (i : ℕ) := next^[i] f
  let X (i n : ℕ) : ℚ_[p] := (p:ℚ_[p])^i * c (F i) n
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have size (i n : ℕ) : ‖X i n‖ ≤ ((p:ℝ)⁻¹)^i := by
    rw [norm_mul, norm_pow, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (c (F i) n).2
  have few (y : ℕ → ℚ_[p]) (hy : ∀ n, ‖y n‖ ≤ 1) : FewLarge fun i n => X i n * y n := by
    intro ε he
    obtain ⟨I, hI⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ pp)
    refine ((Set.finite_Iio I).biUnion fun i _ =>
      (Set.finite_singleton i).prod (Set.finite_Iio (N (F i)))).subset ?_
    rintro ⟨i, n⟩ (hq : ε < ‖X i n * y n‖)
    have le : ‖X i n * y n‖ ≤ ((p:ℝ)⁻¹)^i := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hy n)).trans (size i n)
    have iI : i < I := by
      by_contra! h
      exact (hq.trans_le le).not_ge ((pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ pp.le) h).trans hI.le)
    have nN : n < N (F i) := by
      by_contra! h
      simp only [X, hc _ _ h, PadicInt.coe_zero, mul_zero, zero_mul, norm_zero] at hq
      exact hq.not_gt he
    exact Set.mem_biUnion (Set.mem_Iio.mpr iI) ⟨rfl, nN⟩
  have few1 := few (fun _ => 1) fun _ => norm_one.le
  simp only [mul_one] at few1
  choose a ha using fun n => converges (row_tendsto few1.swap n)
  refine ⟨a, rows_tendsto few1.swap ha, fun x => ?_⟩
  obtain ⟨r, b, s, hr, hb, hs, ht⟩ := double _ (few (binom x) (binom_norm x))
  -- the partial sums `s₀(x) + p s₁(x) + ⋯`
  have row (i : ℕ) : r i = (p:ℚ_[p])^i * F i x - (p:ℚ_[p])^(i+1) * F (i+1) x := by
    have fin := sums_finite (x := fun n => X i n * binom x n) (N (F i)) fun n hn => by
      simp [X, hc _ _ hn]
    rw [(hr i).unique fin, eq (F i) x, show F (i+1) = next (F i) from
      Function.iterate_succ_apply' next i f]
    simp only [X, mul_assoc, ← mul_sum]
    ring
  have total : Sums r (f x : ℚ_[p]) := by
    have part (n : ℕ) : ∑ i ∈ range n, r i = (f x : ℚ_[p]) - (p:ℚ_[p])^n * F n x := by
      rw [sum_congr rfl fun i _ => row i, sum_range_sub' fun i => (p:ℚ_[p])^i * F i x]
      simp [F]
    have rest : Tendsto (fun n => (p:ℚ_[p])^n * F n x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) (inv_lt_one_of_one_lt₀ pp))
      rw [norm_mul, norm_pow, Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) (F n x).2
    have := rest.const_sub (f x : ℚ_[p])
    rw [sub_zero] at this
    exact this.congr fun n => (part n).symm
  rw [total.unique hs]
  exact ht.congr fun n => (hb n).unique ((ha n).mul_right _)

/-- nt.padic-analysis.mahler.proof -/
theorem mahler (f : ℤ_[p] → ℚ_[p]) (hf : Continuous f) :
    ∃ a : ℕ → ℚ_[p], Tendsto a atTop (𝓝 0) ∧ (∀ x, Sums (fun n => a n * binom x n) (f x)) ∧
      (∀ b : ℕ → ℚ_[p], Tendsto b atTop (𝓝 0) →
        (∀ x, Sums (fun n => b n * binom x n) (f x)) → b = a) ∧
      (∀ n, a n = ∑ k ∈ range (n+1), (-1)^(n-k) * n.choose k * f k) ∧
      ∃ M : ℝ, IsGreatest (Set.range fun x => ‖f x‖) M ∧
        IsGreatest (Set.range fun n => ‖a n‖) M := by
  -- `f` is bounded; multiply it by a power of `p`
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p)
  have pp : (0:ℝ) < (p:ℝ)^N := pow_pos (by exact_mod_cast hp.out.pos) N
  have nz : (p:ℚ_[p])^N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have le (x : ℤ_[p]) : ‖(p:ℚ_[p])^N * f x‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ pp, mul_one]
    exact (hC x (Set.mem_univ x)).trans hN.le
  obtain ⟨a, ha, rep⟩ := integral_case
    ⟨fun x => ⟨(p:ℚ_[p])^N * f x, le x⟩, (continuous_const.mul hf).subtype_mk _⟩
  have rep' (x : ℤ_[p]) : Sums (fun n => ((p:ℚ_[p])^N)⁻¹ * a n * binom x n) (f x) := by
    have : Sums (fun n => ((p:ℚ_[p])^N)⁻¹ * (a n * binom x n))
        (((p:ℚ_[p])^N)⁻¹ * ((p:ℚ_[p])^N * f x)) := (rep x).mul_left _
    rw [inv_mul_cancel_left₀ nz] at this
    exact this.congr fun n => (mul_assoc _ _ _).symm
  have formula := determined rep'
  refine ⟨fun n => ((p:ℚ_[p])^N)⁻¹ * a n, by simpa using ha.const_mul ((p:ℚ_[p])^N)⁻¹, rep',
    fun b _ hb => funext fun n => (determined hb n).trans (formula n).symm, formula, ?_⟩
  simp only [formula] at rep' ⊢
  exact maxima hf rep'

end Arche.Lessons.PadicAnalysis.Mahler
