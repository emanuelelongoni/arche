import Arche.Lessons.PadicAnalysis.Strassmann
import Arche.Lessons.Padic.Expansion

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.FalseDerivative
open Shared Padic.Expansion

variable {p : ℕ} [hp : Fact p.Prime]

/-- `f` has the derivative `0` at every point. -/
def DerivZero (f : ℤ_[p] → ℚ_[p]) : Prop :=
  ∀ x : ℤ_[p], Tendsto (fun y : ℤ_[p] => (f y - f x) / ((y : ℚ_[p]) - x)) (𝓝[≠] x) (𝓝 0)

/-- The digits `d 0, 0, d 1, 0, d 2, …`. -/
def spread (d : ℕ → Fin p) : ℕ → Fin p :=
  fun i => if i % 2 = 0 then d (i/2) else ⟨0, hp.out.pos⟩

lemma spread_sums (d : ℕ → Fin p) :
    Sums (fun i => ((d i).val : ℚ_[p]) * (p : ℚ_[p])^(2*i)) (val (spread d)) := by
  have h := (limit (spread d)).comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  refine h.congr fun n => ?_
  have : pref (spread d) (2*n) = ∑ i ∈ range n, (d i).val * p^(2*i) := by
    unfold pref
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      simp [spread]
  simp [this]

/-- If the digits at the place `0` differ, the distance is `1`. -/
lemma dist_first {d e : ℕ → Fin p} (h : d 0 ≠ e 0) : ‖val d - val e‖ = 1 := by
  refine (norm_sub_le (integral d) (integral e)).antisymm ?_
  by_contra! lt
  apply h
  have small : ‖((d 0).val : ℚ_[p]) - (e 0).val‖ < 1 := by
    have H := IsUltrametricDist.dist_triangle_max ((d 0).val : ℚ_[p]) (val d) (e 0).val
    have G := IsUltrametricDist.dist_triangle_max (val d) (val e) (e 0).val
    simp only [dist_eq_norm] at H G
    rw [norm_sub_rev _ (val d)] at H
    exact H.trans_lt (max_lt (first d) (G.trans_lt (max_lt lt (first e))))
  have div : (p:ℤ) ∣ (d 0).val - (e 0).val := by
    rw [← Padic.norm_intCast_lt_one_iff]
    push_cast
    exact small
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.mpr div).symm (d 0).isLt (e 0).isLt)

/-- If the first different digits are at the place `n`, the distance is `p ^ (-n)`. -/
lemma dist_val {d e : ℕ → Fin p} (n : ℕ) (same : ∀ i < n, d i = e i) (h : d n ≠ e n) :
    ‖val d - val e‖ = ((p:ℝ)^n)⁻¹ := by
  have pre : pref d n = pref e n := sum_congr rfl fun i hi => by rw [same i (mem_range.mp hi)]
  rw [splitAtN d n, splitAtN e n, pre, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
    dist_first (by simpa [shift] using h), mul_one, norm_pow, Padic.norm_p, inv_pow]

lemma dist_spread (d e : ℕ → Fin p) :
    ‖val (spread d) - val (spread e)‖ = ‖val d - val e‖^2 := by
  by_cases h : d = e
  · simp [h]
  have ex := Function.ne_iff.mp h
  classical
  let n := Nat.find ex
  have hn : d n ≠ e n := Nat.find_spec ex
  have same (i : ℕ) (hi : i < n) : d i = e i := not_not.mp (Nat.find_min ex hi)
  rw [dist_val n same hn, dist_val (2*n) (fun i hi => ?_) (by simpa [spread] using hn)]
  · rw [inv_pow, ← pow_mul, mul_comm]
  · unfold spread
    split_ifs
    · exact same _ (by omega)
    · rfl

lemma near (x : ℤ_[p]) : Tendsto (fun n : ℕ => x + (p:ℤ_[p])^n) atTop (𝓝[≠] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := (p:ℤ_[p])) (by rw [← PadicInt.norm_coe]; exact Padic.norm_p_lt_one)).const_add x
  · simp [hp.out.ne_zero]

/-- For every prime the function that spreads the digits
squares all distances. So it has the derivative `0` everywhere, it is injective, and it is constant
on no neighbourhood. -/
theorem spreadDigits (p : ℕ) [Fact p.Prime] : ∃ f : ℤ_[p] → ℚ_[p],
    (∀ (x : ℤ_[p]) (d : ℕ → Fin p), Sums (fun i => ((d i).val : ℚ_[p]) * (p : ℚ_[p])^i) x →
      Sums (fun i => ((d i).val : ℚ_[p]) * (p : ℚ_[p])^(2*i)) (f x)) ∧
    (∀ x y, ‖f x - f y‖ = ‖x - y‖^2) ∧ DerivZero f ∧ f.Injective ∧
    ∀ x, ∀ U ∈ 𝓝 x, ¬ ∀ y ∈ U, f y = f x := by
  choose d hd using represent (p := p)
  let f (x : ℤ_[p]) := val (spread (d x))
  have dist (x y : ℤ_[p]) : ‖f x - f y‖ = ‖x - y‖^2 := by
    rw [dist_spread, hd, hd, ← PadicInt.coe_sub, PadicInt.norm_coe]
  have inj : f.Injective := fun x y h => by
    have := dist x y
    rwa [h, sub_self, norm_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
  refine ⟨f, fun x e he => ?_, dist, fun x => ?_, inj, fun x U hU const => ?_⟩
  · have : val e = x := Sums.unique (by simpa [Sums, pref] using limit e) he
    have : d x = e := digitsUnique ((hd x).trans this.symm)
    exact this ▸ spread_sums e
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have lim : Tendsto (fun y : ℤ_[p] => ‖y - x‖) (𝓝[≠] x) (𝓝 0) := by
      have : Tendsto (fun y : ℤ_[p] => ‖y - x‖) (𝓝 x) (𝓝 ‖x - x‖) :=
        (continuous_id.sub continuous_const).norm.tendsto x
      rw [sub_self, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    rw [norm_div, dist, ← PadicInt.coe_sub, PadicInt.norm_coe]
    field_simp
  · obtain ⟨n, hn⟩ := (((near x).mono_right nhdsWithin_le_nhds).eventually hU).exists
    have := inj (const _ hn)
    simp [(Fact.out : p.Prime).ne_zero] at this

/-- The claim nt.padic-analysis.false-derivative fails for every prime. -/
theorem claim_false (p : ℕ) [Fact p.Prime] :
    ¬ ∀ f : ℤ_[p] → ℚ_[p], DerivZero f → ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y = f x := by
  intro h
  obtain ⟨f, -, -, hf, -, no⟩ := spreadDigits p
  obtain ⟨U, hU, c⟩ := h f hf 0
  exact no 0 U hU c

/-- The derivative of a power series, as a limit of difference quotients. -/
lemma derivative {a : ℕ → ℚ_[p]} (ha : Tendsto a atTop (𝓝 0)) {f : ℤ_[p] → ℚ_[p]}
    (hf : ∀ x : ℤ_[p], Sums (fun n => a n * (x:ℚ_[p])^n) (f x)) (x : ℤ_[p]) :
    ∃ g, Sums (fun n => n * a n * (x:ℚ_[p])^(n-1)) g ∧
      Tendsto (fun y : ℤ_[p] => (f y - f x) / ((y : ℚ_[p]) - x)) (𝓝[≠] x) (𝓝 g) := by
  obtain ⟨b, tb, -, div⟩ := Strassmann.divide ha x.2
  obtain ⟨c, tc, -, div'⟩ := Strassmann.divide tb x.2
  obtain ⟨g, hg, hs, -⟩ := div x _ _ x.2 (hf x) (hf x)
  obtain ⟨C, hC⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp tc).bddAbove_range
  refine ⟨g, hs.congr fun n => ?_, ?_⟩
  · rw [sum_congr rfl (g := fun _ => a n * (x:ℚ_[p])^(n-1)) fun j hj => by
      rw [mul_assoc, ← pow_add]
      congr 2
      have := mem_range.mp hj
      omega]
    simp [mul_assoc]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun y : ℤ_[p] => ‖(y:ℚ_[p]) - x‖ * C) (𝓝[≠] x) (𝓝 0) := by
    have : Tendsto (fun y : ℤ_[p] => ‖(y:ℚ_[p]) - x‖ * C) (𝓝 x) (𝓝 (‖(x:ℚ_[p]) - x‖ * C)) :=
      ((continuous_subtypeVal.sub continuous_const).norm.mul continuous_const).tendsto x
    rw [sub_self, norm_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have ne : (y:ℚ_[p]) - x ≠ 0 := sub_ne_zero.mpr fun e => hy (Subtype.ext e)
  obtain ⟨u, hu, -, e⟩ := div y _ _ y.2 (hf y) (hf x)
  obtain ⟨w, hw, -, e'⟩ := div' y _ _ y.2 hu hg
  rw [e, mul_div_cancel_left₀ _ ne, e', norm_mul]
  gcongr
  exact hw.norm_le fun n => (Strassmann.term_le y.2 n n).trans (hC ⟨n, rfl⟩)

/-- "What is true": if `f` is given by a power series
and has the derivative `0`, all coefficients but the first vanish, and `f` is constant. -/
theorem power_series_constant (a : ℕ → ℚ_[p]) (f : ℤ_[p] → ℚ_[p])
    (hf : ∀ x : ℤ_[p], Sums (fun n => a n * (x:ℚ_[p])^n) (f x)) (h : DerivZero f) :
    (∀ n, 1 ≤ n → a n = 0) ∧ ∀ x, f x = a 0 := by
  have ha : Tendsto a atTop (𝓝 0) := by simpa using (hf 1).tendsto
  have zero (x : ℤ_[p]) : Sums (fun n => ((n+1 : ℕ) : ℚ_[p]) * a (n+1) * (x:ℚ_[p])^n) 0 := by
    obtain ⟨g, hg, lim⟩ := derivative ha hf x
    have : (𝓝[≠] x).NeBot := (near x).neBot
    rw [tendsto_nhds_unique lim (h x)] at hg
    simpa using sums_succ.mp hg
  have all : (fun n => ((n+1 : ℕ) : ℚ_[p]) * a (n+1)) = 0 := by
    apply Strassmann.same_coefficients
    · refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
        (ha.comp (tendsto_add_atTop_nat 1)))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Padic.norm_int_le_one (n+1 : ℕ))
    · exact tendsto_const_nhds
    · refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ_[p]))).mono ?_
      rintro _ ⟨m, rfl⟩
      refine ⟨by simpa using Padic.norm_int_le_one (p := p) m, 0, by simpa using zero m, ?_⟩
      simpa using sums_finite (K := ℚ_[p]) (x := fun _ => 0) 0 fun _ _ => rfl
  have van (n : ℕ) (hn : 1 ≤ n) : a n = 0 := by
    have := congrFun all (n-1)
    simp only [Nat.sub_add_cancel hn, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
    exact this.resolve_left (by omega)
  refine ⟨van, fun x => (hf x).unique ?_⟩
  simpa using sums_finite (x := fun n => a n * (x:ℚ_[p])^n) 1 fun n hn => by rw [van n hn, zero_mul]

/-- nt.padic-analysis.false-derivative.witness, for every prime `p`: the function, the failure of
the claim, and what is true for power series. -/
theorem witness (p : ℕ) [Fact p.Prime] :
    (∃ f : ℤ_[p] → ℚ_[p],
      (∀ (x : ℤ_[p]) (d : ℕ → Fin p), Sums (fun i => ((d i).val : ℚ_[p]) * (p : ℚ_[p])^i) x →
        Sums (fun i => ((d i).val : ℚ_[p]) * (p : ℚ_[p])^(2*i)) (f x)) ∧
      (∀ x y, ‖f x - f y‖ = ‖x - y‖^2) ∧ DerivZero f ∧ f.Injective ∧
      ∀ x, ∀ U ∈ 𝓝 x, ¬ ∀ y ∈ U, f y = f x) ∧
    (¬ ∀ f : ℤ_[p] → ℚ_[p], DerivZero f → ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y = f x) ∧
    (∀ (a : ℕ → ℚ_[p]) (f : ℤ_[p] → ℚ_[p]),
      (∀ x : ℤ_[p], Sums (fun n => a n * (x:ℚ_[p])^n) (f x)) → DerivZero f →
      (∀ n, 1 ≤ n → a n = 0) ∧ ∀ x, f x = a 0) :=
  ⟨spreadDigits p, claim_false p, power_series_constant⟩

end Arche.Lessons.PadicAnalysis.FalseDerivative
