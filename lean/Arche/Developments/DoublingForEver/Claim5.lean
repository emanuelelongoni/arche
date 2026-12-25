import Arche.Developments.DoublingForEver.Basic
import Arche.Developments.DoublingForEver.Claim6
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim5

open Filter Finset Topology
open Claim6 (partialSum f near)

/-!
Certificate for the claim `m5` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"Averages and powers": the averages of the partial sums and the powers are methods in the sense of the
claim `m1` (`DoublingForEver.Method`), and both keep the value of every series that has one.

The terms are real or complex numbers (`K` is `ℝ` or `ℂ`). `partialSum a n` is `a_0 + ... + a_n` and
`f a x` is `a_0 + a_1 x + a_2 x² + ...`, as in the claim `m6`.
-/

section

/-- A relation "the series `a` gets the number `s`" that gives at most one number to a series and
follows the rules is a method. -/
noncomputable def ofRelation {K : Type*} [Field K] (G : (ℕ → K) → K → Prop)
    (unique : ∀ a s t, G a s → G a t → s = t) (zero : G 0 0)
    (add : ∀ a b s t, G a s → G b t → G (a + b) (s + t))
    (smul : ∀ (c : K) a s, G a s → G (c • a) (c * s))
    (step : ∀ a s, G a (a 0 + s) ↔ G (shift a) s) : Method K where
  V :=
    { carrier := {a | ∃ s, G a s}
      zero_mem' := ⟨0, zero⟩
      add_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨s + t, add _ _ s t hs ht⟩
      smul_mem' := fun c _ ⟨s, hs⟩ => ⟨c * s, smul c _ s hs⟩ }
  m :=
    { toFun := fun a => a.2.choose
      map_add' := fun a b => unique _ _ _ (a + b).2.choose_spec
        (add _ _ _ _ a.2.choose_spec b.2.choose_spec)
      map_smul' := fun c a => unique _ _ _ (c • a).2.choose_spec (smul c _ _ a.2.choose_spec) }
  shift_mem a := ⟨fun ⟨s, hs⟩ => ⟨s - a 0, (step a _).1 (by rwa [add_sub_cancel])⟩,
    fun ⟨s, hs⟩ => ⟨a 0 + s, (step a s).2 hs⟩⟩
  map_eq a h := unique a _ _ h.choose_spec
    ((step a _).2 (Exists.choose_spec (p := fun s => G (shift a) s) _))

lemma ofRelation_gives {K : Type*} [Field K] {G : (ℕ → K) → K → Prop} {unique zero add smul step}
    (a : ℕ → K) (s : K) : (ofRelation G unique zero add smul step).Gives a s ↔ G a s :=
  ⟨fun ⟨h, e⟩ => e ▸ Exists.choose_spec (p := fun s => G a s) h,
    fun h => ⟨⟨s, h⟩, unique a _ _ (Exists.choose_spec (p := fun s => G a s) _) h⟩⟩

variable {K : Type*} [RCLike K]

/-- The average `(s_0 + ... + s_(n-1))/n` of the first `n` partial sums. -/
noncomputable def mean (a : ℕ → K) (n : ℕ) : K := (∑ i ∈ range n, partialSum a i) / n

lemma partialSum_shift (a : ℕ → K) (n : ℕ) :
    partialSum a (n + 1) = partialSum (shift a) n + a 0 := by
  rw [partialSum, sum_range_succ']
  rfl

/-- The averages of a series and of the same series without its first term. -/
lemma mean_shift (a : ℕ → K) (n : ℕ) :
    mean a (n + 1) = a 0 + n / ((n : K) + 1) * mean (shift a) n := by
  have h : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have e : ∑ i ∈ range (n + 1), partialSum a i =
      ∑ i ∈ range n, partialSum (shift a) i + (n + 1) * a 0 := by
    rw [sum_range_succ', sum_congr rfl fun i _ => partialSum_shift a i, sum_add_distrib]
    simp [partialSum]
    ring
  rw [mean, mean, e, Nat.cast_add_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
    ring

lemma mean_step (a : ℕ → K) (s : K) :
    Tendsto (mean a) atTop (𝓝 (a 0 + s)) ↔ Tendsto (mean (shift a)) atTop (𝓝 s) := by
  have q : Tendsto (fun n : ℕ => (n : K) / ((n : K) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  rw [← tendsto_add_atTop_iff_nat 1]
  constructor
  · intro h
    have := (h.sub_const (a 0)).div q one_ne_zero
    rw [add_sub_cancel_left, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [Pi.div_apply, mean_shift, add_sub_cancel_left, mul_div_cancel_left₀ _ (div_ne_zero h1 h2)]
  · intro h
    have := (q.mul h).const_add (a 0)
    rw [one_mul] at this
    exact this.congr fun n => (mean_shift a n).symm

lemma partialSum_add (a b : ℕ → K) (n : ℕ) :
    partialSum (a + b) n = partialSum a n + partialSum b n := sum_add_distrib

lemma partialSum_smul (c : K) (a : ℕ → K) (n : ℕ) : partialSum (c • a) n = c * partialSum a n :=
  (mul_sum _ _ _).symm

/-- The method of averages. -/
noncomputable def averages : Method K :=
  ofRelation (fun a s => Tendsto (mean a) atTop (𝓝 s)) (fun _ _ _ => tendsto_nhds_unique)
    (tendsto_const_nhds.congr fun n => by simp [mean, partialSum])
    (fun a b s t ha hb => (ha.add hb).congr fun n => by
      simp only [mean, partialSum_add, sum_add_distrib, add_div])
    (fun c a s h => (h.const_mul c).congr fun n => by
      simp only [mean, partialSum_smul, ← mul_sum, mul_div_assoc])
    mean_step

/-- The power series converges for `0 ≤ x < 1`. -/
def Converges (a : ℕ → K) : Prop := ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => a n * (x : K) ^ n

/-- Convergence of the partial sums for all these `x` is already absolute convergence for all of them:
between `x` and `1` there is room for a comparison with a geometric series. -/
lemma converges_iff (a : ℕ → K) : Converges a ↔ ∀ x : ℝ, 0 ≤ x → x < 1 →
    ∃ y, Tendsto (fun N => ∑ n ∈ range N, a n * (x : K) ^ n) atTop (𝓝 y) := by
  refine ⟨fun h x h0 h1 => ⟨_, (h x h0 h1).hasSum.tendsto_sum_nat⟩, fun h x h0 h1 => ?_⟩
  obtain ⟨r, xr, r1⟩ := exists_between h1
  have r0 : 0 < r := h0.trans_lt xr
  obtain ⟨y, hy⟩ := h r r0.le r1
  have t := ((tendsto_add_atTop_iff_nat 1).2 hy).sub hy
  simp only [sum_range_succ, add_sub_cancel_left] at t
  obtain ⟨C, hC⟩ := t.norm.bddAbove_range
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (div_nonneg h0 r0.le)
    ((div_lt_one r0).2 xr)).mul_left C) fun n => ?_
  have b : ‖a n * (r : K) ^ n‖ ≤ C := hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos r0] at b
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg h0, div_pow, mul_div_assoc',
    le_div_iff₀ (pow_pos r0 n)]
  calc _ = ‖a n‖ * r ^ n * x ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (pow_nonneg h0 n)

/-- `f(x) = a_0 + x g(x)`, where `g` belongs to the series without its first term. -/
lemma power_step (a : ℕ → K) (x : ℝ) (h : Summable fun n => a n * (x : K) ^ n) :
    f a x = a 0 + x * f (shift a) x := by
  rw [f, h.tsum_eq_zero_add, f, ← tsum_mul_left, pow_zero, mul_one]
  congr 1
  exact tsum_congr fun n => by rw [shift, pow_succ]; ring

lemma converges_shift (a : ℕ → K) : Converges a ↔ Converges (shift a) := by
  refine forall₃_congr fun x h0 h1 => ?_
  rcases h0.eq_or_lt with rfl | p
  · have (b : ℕ → K) : Summable fun n => b n * ((0 : ℝ) : K) ^ n :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        rw [RCLike.ofReal_zero, zero_pow (by simpa using hn), mul_zero]
    exact iff_of_true (this a) (this _)
  · have hx : (x : K) ≠ 0 := RCLike.ofReal_ne_zero.2 p.ne'
    rw [← summable_nat_add_iff 1,
      ← summable_mul_right_iff (f := fun n => shift a n * (x : K) ^ n) hx]
    simp only [shift, pow_succ, mul_assoc]

lemma real_tendsto : Tendsto (fun x : ℝ => (x : K)) (𝓝[<] 1) (𝓝 1) := by
  have := (RCLike.continuous_ofReal (K := K)).tendsto 1
  rw [RCLike.ofReal_one] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma powers_step (a : ℕ → K) (s : K) : (Converges a ∧ Tendsto (f a) (𝓝[<] 1) (𝓝 (a 0 + s))) ↔
    (Converges (shift a) ∧ Tendsto (f (shift a)) (𝓝[<] 1) (𝓝 s)) := by
  rw [← converges_shift]
  refine and_congr_right fun c => ⟨fun h => ?_, fun h => ?_⟩
  · have := (h.sub_const (a 0)).div real_tendsto one_ne_zero
    rw [add_sub_cancel_left, div_one] at this
    refine this.congr' ?_
    filter_upwards [near, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x hx p
    have hx' : (x : K) ≠ 0 := RCLike.ofReal_ne_zero.2 (ne_of_gt p)
    rw [Pi.div_apply, power_step a x (c x hx.1 hx.2), add_sub_cancel_left,
      mul_div_cancel_left₀ _ hx']
  · have := (real_tendsto.mul h).const_add (a 0)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [near] with x hx
    exact (power_step a x (c x hx.1 hx.2)).symm

/-- The method of powers. -/
noncomputable def powers : Method K :=
  ofRelation (fun a s => Converges a ∧ Tendsto (f a) (𝓝[<] 1) (𝓝 s))
    (fun _ _ _ h h' => tendsto_nhds_unique h.2 h'.2)
    ⟨fun x _ _ => by simp, tendsto_const_nhds.congr fun x => by simp [f]⟩
    (fun a b s t ha hb => ⟨fun x h0 h1 => by
        simpa only [Pi.add_apply, add_mul] using (ha.1 x h0 h1).add (hb.1 x h0 h1), by
        refine (ha.2.add hb.2).congr' ?_
        filter_upwards [near] with x hx
        simp only [f, Pi.add_apply, add_mul]
        exact ((ha.1 x hx.1 hx.2).tsum_add (hb.1 x hx.1 hx.2)).symm⟩)
    (fun c a s h => ⟨fun x h0 h1 => by
        simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (h.1 x h0 h1).mul_left c, by
        refine (h.2.const_mul c).congr fun x => ?_
        simp only [f, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]⟩)
    powers_step

end

/-- The claim `m5`, for real and for complex terms. -/
theorem certificate (K : Type) [RCLike K] :
    ∃ A P : Method K,
      -- `A` gives `s` to a series exactly if the averages `(s_0 + ... + s_(n-1))/n` go to `s`
      (∀ (a : ℕ → K) (s : K), A.Gives a s ↔
        Tendsto (fun n : ℕ => (∑ i ∈ range n, partialSum a i) / (n : K)) atTop (𝓝 s)) ∧
      -- `P` gives `s` to a series exactly if `a_0 + a_1 x + a_2 x² + ...` converges for `0 ≤ x < 1`
      -- and goes to `s` for `x → 1` from below
      (∀ (a : ℕ → K) (s : K), P.Gives a s ↔
        (∀ x : ℝ, 0 ≤ x → x < 1 →
          ∃ y, Tendsto (fun N => ∑ n ∈ range N, a n * (x : K) ^ n) atTop (𝓝 y)) ∧
        Tendsto (f a) (𝓝[<] 1) (𝓝 s)) ∧
      -- a series with a value in the usual sense gets this value from both
      (∀ (a : ℕ → K) (s : K), Tendsto (partialSum a) atTop (𝓝 s) → A.Gives a s ∧ P.Gives a s) := by
  have hA (a : ℕ → K) (s : K) : (averages (K := K)).Gives a s ↔ Tendsto (mean a) atTop (𝓝 s) :=
    ofRelation_gives a s
  have hP (a : ℕ → K) (s : K) :
      (powers (K := K)).Gives a s ↔ Converges a ∧ Tendsto (f a) (𝓝[<] 1) (𝓝 s) :=
    ofRelation_gives a s
  refine ⟨averages, powers, hA, fun a s => by rw [hP, converges_iff], fun a s h => ?_⟩
  -- the averages keep the limit, because the equal weights fade
  have m : Tendsto (mean a) atTop (𝓝 s) := by
    refine (FadingWeights.Claim3.certificate (partialSum a) s h).1.congr fun n => ?_
    rw [mean, RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  -- and the powers find what the averages find
  have av : Tendsto (Claim6.average a) atTop (𝓝 s) :=
    ((tendsto_add_atTop_iff_nat 1).2 m).congr fun n => by rw [mean, Claim6.average, Nat.cast_add_one]
  exact ⟨(hA a s).2 m, (hP a s).2 ⟨fun x h0 h1 => (Claim6.inside av h0 h1).2.summable,
    Claim6.frobenius av⟩⟩

end Arche.Developments.DoublingForEver.Claim5
