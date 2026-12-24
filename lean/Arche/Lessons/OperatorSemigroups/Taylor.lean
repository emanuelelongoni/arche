import Arche.Lessons.OperatorSemigroups.Shared
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Taylor's formula with differences in the place of derivatives. -/

namespace Arche.Lessons.OperatorSemigroups.Taylor

open Filter Topology Shared
open scoped Nat BoundedContinuousFunction

/-- The difference operator `Δ_h`. -/
def diff (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (x + h) - f x

/-- The shift `S_h`, a bounded operator on the bounded continuous functions. -/
noncomputable def shift (h : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuous ⟨fun x => x + h, by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => f.norm_coe_le_norm _

lemma shift_apply (h : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) : shift h f x = f (x + h) := rfl

lemma shift_pow (h : ℝ) (f : ℝ →ᵇ ℝ) (k : ℕ) (x : ℝ) : (shift h ^ k) f x = f (x + k * h) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (shift h ^ k) f (x + h) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- `Δ_h = S_h - 1`, and the same holds for the powers. -/
lemma diff_pow (h : ℝ) (f : ℝ →ᵇ ℝ) (k : ℕ) (x : ℝ) :
    ((shift h - 1) ^ k) f x = (diff h)^[k] f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change ((shift h - 1) ^ k) f (x + h) - ((shift h - 1) ^ k) f x = _
    rw [ih, ih]
    rfl

/-- Step 1. The series of the differences and the mean of the values at `x + kh` are the two
expansions of `e^{(t/h)(S_h - 1)} f`. -/
theorem series_is_mean (f : ℝ →ᵇ ℝ) (t : ℝ) {h : ℝ} (x : ℝ) :
    ∃ s : ℝ, HasSum (fun k : ℕ => t ^ k / k ! * ((diff h)^[k] f x / h ^ k)) s ∧
      HasSum (fun k : ℕ => weight (t / h) k * f (x + k * h)) s := by
  obtain ⟨g, e₁, e₂⟩ : ∃ g : ℝ →ᵇ ℝ,
      HasSum (fun k : ℕ => (((t / h) ^ k / k ! : ℝ) : ℝ) • ((shift h - 1) ^ k) f) g ∧
      HasSum (fun k : ℕ => (weight (t / h) k : ℝ) • (shift h ^ k) f) g :=
    ⟨_, exp_series (𝕜 := ℝ) (shift h - 1) (t / h) f, exp_mean (𝕜 := ℝ) (shift h) (t / h) f⟩
  refine ⟨g x, ?_, ?_⟩
  · convert e₁.mapL (BoundedContinuousFunction.evalCLM ℝ x) using 1
    swap; · rfl
    funext k
    change _ = (t / h) ^ k / k ! * ((shift h - 1) ^ k) f x
    rw [diff_pow, div_pow]
    ring
  · convert e₂.mapL (BoundedContinuousFunction.evalCLM ℝ x) using 1
    swap; · rfl
    funext k
    change _ = weight (t / h) k * (shift h ^ k) f x
    rw [shift_pow]

/-- Step 2, the estimate. The variable `hN` has the mean `t` and the variance `ht`, and
Chebyshev's inequality bounds the part of the mean away from `t`. -/
theorem near_mean (f : ℝ →ᵇ ℝ) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {t h ε δ : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) (hε : 0 ≤ ε) (hδ : 0 < δ) (hf : ∀ y z, |y - z| ≤ δ → |f y - f z| ≤ ε) {x s : ℝ}
    (hs : HasSum (fun k : ℕ => weight (t / h) k * f (x + k * h)) s) :
    |s - f (x + t)| ≤ ε + 2 * M * (h * t / δ ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 := hs.sub ((weight_total (t / h)).mul_right (f (x + t)))
  have h2 := ((weight_total (t / h)).mul_right ε).add
    ((weight_variance (t / h)).mul_right (2 * M * (h ^ 2 / δ ^ 2)))
  have key := h1.norm_le_of_bounded h2 fun k => ?_
  · rw [one_mul, one_mul, Real.norm_eq_abs] at key
    refine key.trans (le_of_eq ?_)
    field_simp
  · have w := weight_nonneg (div_nonneg ht hh.le) k
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg w, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ w
    have e : ((k : ℝ) - t / h) ^ 2 * (2 * M * (h ^ 2 / δ ^ 2)) =
        2 * M * ((k * h - t) ^ 2 / δ ^ 2) := by field_simp
    rw [e]
    by_cases c : |k * h - t| ≤ δ
    · have := hf (x + k * h) (x + t) (by rwa [add_sub_add_left_eq_sub])
      have : 0 ≤ 2 * M * ((k * h - t) ^ 2 / δ ^ 2) := by positivity
      linarith
    · have b : |f (x + k * h) - f (x + t)| ≤ 2 * M := by
        have := abs_sub (f (x + k * h)) (f (x + t))
        linarith [hM (x + k * h), hM (x + t)]
      have q : 1 ≤ (k * h - t) ^ 2 / δ ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs (k * h - t)]
        exact pow_le_pow_left₀ hδ.le (not_le.1 c).le 2
      nlinarith

/-- `x.ana.semigroups.taylor.solution`. For a bounded and uniformly continuous `f` the series of
the differences converges for all `h > 0` and `x`, it is the mean of `f (x + hN)` for a Poisson
variable `N` with the mean `t/h`, and it tends to `f (x + t)` uniformly in `x` as `h → 0`. -/
theorem taylor {f : ℝ → ℝ} (hb : ∃ M, ∀ x, |f x| ≤ M) (hf : UniformContinuous f) {t : ℝ}
    (ht : 0 ≤ t) :
    (∀ h > 0, ∀ x, Summable fun k : ℕ => t ^ k / k ! * ((diff h)^[k] f x / h ^ k)) ∧
    (∀ h > 0, ∀ x, ∑' k : ℕ, t ^ k / k ! * ((diff h)^[k] f x / h ^ k) =
      Real.exp (-(t / h)) * ∑' k : ℕ, (t / h) ^ k / k ! * f (x + k * h)) ∧
    TendstoUniformly (fun h x => ∑' k : ℕ, t ^ k / k ! * ((diff h)^[k] f x / h ^ k))
      (fun x => f (x + t)) (𝓝[>] 0) := by
  obtain ⟨M, hM⟩ := hb
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous M hM
  have s1 := fun (h x : ℝ) => series_is_mean F t (h := h) x
  refine ⟨fun h _ x => (s1 h x).choose_spec.1.summable, fun h _ x => ?_, ?_⟩
  · obtain ⟨s, a, b⟩ := s1 h x
    refine a.tsum_eq.trans (b.tsum_eq.symm.trans ?_)
    rw [← tsum_mul_left]
    exact tsum_congr fun k => mul_assoc _ _ _
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hf (ε / 2) (by positivity)
    have lim : Tendsto (fun h : ℝ => ε / 2 + 2 * M * (h * t / (δ / 2) ^ 2)) (𝓝[>] 0)
        (𝓝 (ε / 2)) := by
      have : Continuous fun h : ℝ => ε / 2 + 2 * M * (h * t / (δ / 2) ^ 2) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    filter_upwards [lim.eventually_lt_const (half_lt_self hε), self_mem_nhdsWithin] with h c hh x
    obtain ⟨s, a, b⟩ := s1 h x
    rw [dist_comm, Real.dist_eq]
    refine lt_of_le_of_lt ?_ c
    have := near_mean F hM ht hh (half_pos hε).le (half_pos hδ)
      (fun y z hyz => (hd (a := y) (b := z) (by rw [Real.dist_eq]; linarith)).le) b
    have e := a.tsum_eq
    change |(∑' k : ℕ, t ^ k / k ! * ((diff h)^[k] F x / h ^ k)) - F (x + t)| ≤ _
    rwa [e]

end Arche.Lessons.OperatorSemigroups.Taylor
