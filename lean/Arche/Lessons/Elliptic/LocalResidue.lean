import Mathlib
import Arche.Lessons.ComplexAnalysis.Residue

/-!
The residue of a function at a pole, as in `ana.complex.residue`: the coefficient `c₁` in
`f(z) = c_m/(z-b)^m + ⋯ + c₁/(z-b) + h(z)` with `h` holomorphic near `b`. In the sum `part m c b`
the index `k` belongs to the power `(z-b)^(-k-1)`, so `c 0` is the residue.
-/

open Filter Set Metric Topology Complex
noncomputable section
namespace Arche.Lessons.Elliptic.LocalResidue
open ComplexAnalysis.Residue

variable {f g : ℂ → ℂ} {b : ℂ} {m : ℕ} {c : ℕ → ℂ}

/-- `f` is a principal part with the coefficients `c`, plus a holomorphic function, near `b`. -/
def Expansion (f : ℂ → ℂ) (b : ℂ) (m : ℕ) (c : ℕ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h b ∧ ∀ᶠ z in 𝓝[≠] b, f z = part m c b z + h z

open Classical in
/-- The residue: the coefficient of `1/(z-b)` in an expansion of `f` near `b`. -/
def res (f : ℂ → ℂ) (b : ℂ) : ℂ :=
  if H : ∃ r m c, Expansion f b m c ∧ c 0 = r then H.choose else 0

/-- Both expansions give the integral around a small circle, so the coefficient is unique. -/
lemma unique {n : ℕ} {d : ℕ → ℂ} (h1 : Expansion f b m c) (h2 : Expansion f b n d) :
    c 0 = d 0 := by
  obtain ⟨h, ah, eh⟩ := h1
  obtain ⟨k, ak, ek⟩ := h2
  have near : ∀ᶠ z in 𝓝[≠] b, DifferentiableAt ℂ f z := by
    have e := eventually_nhdsWithin_iff.mp eh
    filter_upwards [e.eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      ah.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz (hn : z ≠ b) az
    refine ((partDiff m c hn).add az.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hz, isOpen_ne.mem_nhds hn] with w hw hwn
    exact hw hwn
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp near)
  have inside : ∀ a ∈ ({b} : Finset ℂ), a ∈ ball b (r/2) := by simp [hr]
  have off : ∀ z ∈ closedBall b (r/2), z ∉ ({b} : Finset ℂ) → DifferentiableAt ℂ f z :=
    fun z hz hn => hb z (closedBall_subset_ball (by linarith) hz) (by simpa using hn)
  have i1 := residue (half_pos hr).le inside off (fun _ => m) (fun _ => c) (fun _ => h)
    (by simpa using ⟨ah.differentiableAt, eh⟩)
  have i2 := residue (half_pos hr).le inside off (fun _ => n) (fun _ => d) (fun _ => k)
    (by simpa using ⟨ak.differentiableAt, ek⟩)
  rw [i1, Finset.sum_singleton, Finset.sum_singleton] at i2
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero i2

lemma res_eq (h : Expansion f b m c) : res f b = c 0 := by
  have H : ∃ r m c, Expansion f b m c ∧ c 0 = r := ⟨_, m, c, h, rfl⟩
  rw [res, dite_eq_left H]
  obtain ⟨n, d, hd, e⟩ := H.choose_spec
  rw [← e]
  exact unique hd h

lemma Expansion.congr (h : Expansion f b m c) (e : f =ᶠ[𝓝[≠] b] g) : Expansion g b m c := by
  obtain ⟨k, ak, ek⟩ := h
  exact ⟨k, ak, by filter_upwards [ek, e] with z h1 h2; rw [← h2, h1]⟩

lemma res_congr (e : f =ᶠ[𝓝[≠] b] g) : res f b = res g b := by
  have : Expansion f b = Expansion g b := by
    ext m c
    exact ⟨fun h => h.congr e, fun h => h.congr e.symm⟩
  unfold res
  rw [this]

/-- Taylor's formula for `g` gives the principal part of `g(z)/(z-b)^N`. -/
lemma taylorPart (N : ℕ) (hg : AnalyticAt ℂ g b) :
    ∃ m c, Expansion (fun z => (z-b)^(-(N:ℤ)) * g z) b m c := by
  induction N generalizing g with
  | zero => exact ⟨0, 0, g, hg, by simp [part]⟩
  | succ N ih =>
    have d : AnalyticAt ℂ (dslope g b) b := by
      obtain ⟨p, hp⟩ := hg
      exact ⟨_, hp.dslope_fslope⟩
    obtain ⟨m, c, h, ah, eh⟩ := ih d
    refine ⟨max m N, fun k => (if k ≤ m then c k else 0) + if k = N then g b else 0, h, ah, ?_⟩
    filter_upwards [eh, self_mem_nhdsWithin] with z hz (hn : z ≠ b)
    have n0 := sub_ne_zero.mpr hn
    have split : g z = g b + (z-b) * dslope g b z := by
      have := sub_smul_dslope g b z
      rw [smul_eq_mul] at this
      linear_combination -this
    have sum : part (max m N) (fun k => (if k ≤ m then c k else 0) + if k = N then g b else 0) b z =
        part m c b z + g b * (z-b)^(-(N:ℤ)-1) := by
      unfold part
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (by simp), ← Finset.sum_filter]
      congr 2
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have e1 : (z-b)^(-((N+1 : ℕ):ℤ)) = (z-b)^(-(N:ℤ)-1) := by congr 1; push_cast; ring
    have e2 : (z-b)^(-(N:ℤ)-1) * (z-b) = (z-b)^(-(N:ℤ)) := by
      rw [← zpow_add_one₀ n0]; congr 1; ring
    rw [sum, split, e1]
    linear_combination hz + dslope g b z * e2

/-- Every meromorphic function has such an expansion. -/
lemma expand (hf : MeromorphicAt f b) : ∃ m c, Expansion f b m c := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨m, c, h⟩ := taylorPart N hN
  refine ⟨m, c, h.congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hn : z ≠ b)
  have := pow_ne_zero N (sub_ne_zero.mpr hn)
  simp only [zpow_neg, zpow_natCast, smul_eq_mul]
  field_simp

/-- `r/(z-b)` plus a holomorphic function has the residue `r`. -/
lemma res_simple {h : ℂ → ℂ} {r : ℂ} (ah : AnalyticAt ℂ h b)
    (e : ∀ᶠ z in 𝓝[≠] b, f z = r / (z-b) + h z) : res f b = r := by
  refine res_eq (m := 0) (c := fun _ => r) ⟨h, ah, ?_⟩
  filter_upwards [e] with z hz
  rw [hz]
  simp [part, div_eq_mul_inv]

lemma res_analytic (h : AnalyticAt ℂ f b) : res f b = 0 :=
  res_simple h (.of_forall fun z => by simp)

/-- A function without a pole has the residue `0`, whatever its value at `b` is. -/
lemma res_nonneg (hf : MeromorphicAt f b) (h : 0 ≤ meromorphicOrderAt f b) : res f b = 0 := by
  rw [res_congr hf.eq_nhdsNE_toMeromorphicNFAt]
  exact res_analytic (hf.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp h)

/-- A simple pole has a residue different from `0`. -/
lemma res_simplePole (hf : MeromorphicAt f b) (h : meromorphicOrderAt f b = -1) :
    res f b ≠ 0 := by
  obtain ⟨g, ag, g0, e⟩ := (meromorphicOrderAt_eq_int_iff (n := -1) hf).mp (by simpa using h)
  have d : AnalyticAt ℂ (dslope g b) b := by
    obtain ⟨p, hp⟩ := ag
    exact ⟨_, hp.dslope_fslope⟩
  rw [res_simple (r := g b) d]
  · exact g0
  filter_upwards [e, self_mem_nhdsWithin] with z hz (hn : z ≠ b)
  have n0 := sub_ne_zero.mpr hn
  have := sub_smul_dslope g b z
  rw [smul_eq_mul] at this
  rw [hz, zpow_neg_one, smul_eq_mul]
  field_simp
  linear_combination -this

lemma res_shift (w : ℂ) (e : ∀ᶠ z in 𝓝[≠] b, f (z+w) = f z) (hf : MeromorphicAt f b) :
    res f (b+w) = res f b := by
  obtain ⟨m, c, h, ah, eh⟩ := expand hf
  rw [res_eq ⟨h, ah, eh⟩]
  have t : Tendsto (fun z => z - w) (𝓝[≠] (b+w)) (𝓝[≠] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun z => z - w) (b+w) := by fun_prop
      simpa using this.continuousWithinAt (s := {b+w}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ b+w)
      exact fun k => hz (by rw [← k]; ring)
  refine res_eq (m := m) (c := c) ⟨fun z => h (z-w), ?_, ?_⟩
  · exact ah.comp_of_eq (f := fun z => z - w) (by fun_prop) (by ring)
  filter_upwards [t.eventually e, t.eventually eh] with z h1 h2
  rw [sub_add_cancel] at h1
  rw [h1, h2]
  simp only [part, show z - (b+w) = z - w - b by ring]

/-- Near a point where `f` has the order `n`, `f'/f = n/(z-b) + g'/g`. -/
lemma logSplit {n : ℤ} (hf : MeromorphicAt f b) (h : meromorphicOrderAt f b = n) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k b ∧ ∀ᶠ z in 𝓝[≠] b, deriv f z / f z = n / (z-b) + k z := by
  obtain ⟨g, ag, g0, e⟩ := (meromorphicOrderAt_eq_int_iff hf).mp h
  refine ⟨fun z => deriv g z / g z, ag.deriv.div ag g0, ?_⟩
  have e' := (eventually_nhdsWithin_iff.mp e).eventually_nhds.filter_mono
    (nhdsWithin_le_nhds (s := {b}ᶜ))
  filter_upwards [e', self_mem_nhdsWithin,
    ag.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ag.continuousAt.eventually_ne g0).filter_mono nhdsWithin_le_nhds] with z hz (hn : z ≠ b) az gz
  have n0 := sub_ne_zero.mpr hn
  have loc : f =ᶠ[𝓝 z] fun w => (w-b)^n * g w := by
    filter_upwards [hz, isOpen_ne.mem_nhds hn] with w hw hwn
    exact hw hwn
  have D := ((hasDerivAt_zpow n (z-b) (.inl n0)).comp z ((hasDerivAt_id z).sub_const b)).mul
    az.differentiableAt.hasDerivAt
  have p0 := zpow_ne_zero n n0
  rw [loc.eq_of_nhds, loc.deriv_eq, show (fun w => (w-b)^n * g w) =
    ((fun x => x ^ n) ∘ fun x => id x - b) * g from rfl, D.deriv]
  simp only [Function.comp_apply, id, mul_one]
  rw [zpow_sub_one₀ n0]
  field_simp

/-- At a point of order `n` the function `f'/f` has the residue `n`. -/
lemma res_log {n : ℤ} (hf : MeromorphicAt f b) (h : meromorphicOrderAt f b = n) :
    res (fun z => deriv f z / f z) b = n := by
  obtain ⟨k, ak, e⟩ := logSplit hf h
  exact res_simple ak e

/-- At a point of order `n` the function `z f'(z)/f(z)` has the residue `b n`. -/
lemma res_weighted {n : ℤ} (hf : MeromorphicAt f b) (h : meromorphicOrderAt f b = n) :
    res (fun z => z * (deriv f z / f z)) b = b * n := by
  obtain ⟨k, ak, e⟩ := logSplit hf h
  refine res_simple (h := fun z => n + z * k z) (by fun_prop) ?_
  filter_upwards [e, self_mem_nhdsWithin] with z hz (hn : z ≠ b)
  have n0 := sub_ne_zero.mpr hn
  rw [hz]
  field_simp
  ring

end Arche.Lessons.Elliptic.LocalResidue
