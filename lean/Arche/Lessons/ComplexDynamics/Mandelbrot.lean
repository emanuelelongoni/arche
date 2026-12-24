import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic

open Filter Topology Set Metric Bornology
noncomputable section
namespace Arche.Lessons.ComplexDynamics.Mandelbrot

/-- The quadratic map `z ↦ z² + c`. -/
def f (c z : ℂ) : ℂ := z ^ 2 + c

/-- The Mandelbrot set: the parameters `c` for which the orbit of `0` is bounded. -/
def M : Set ℂ := {c | IsBounded (range fun n => (f c)^[n] 0)}

lemma bounded_iff {u : ℕ → ℂ} : IsBounded (range u) ↔ ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
  rw [isBounded_iff_forall_norm_le]
  simp only [forall_mem_range]

/-- An unbounded growth of the absolute values excludes a bounded orbit. -/
lemma unbounded {u : ℕ → ℂ} (h : Tendsto (fun n => ‖u n‖) atTop atTop) :
    ¬ IsBounded (range u) := by
  rw [bounded_iff]
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop C).exists
  exact (hC n).not_gt hn

/-- Step 1. The absolute value grows by the factor `κ = |z| - 1` in each step. -/
lemma grows {c z : ℂ} (h2 : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) (n : ℕ) :
    ‖z‖ ≤ ‖(f c)^[n] z‖ ∧ (‖z‖ - 1) ^ n * ‖z‖ ≤ ‖(f c)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h, k⟩ := ih
    rw [Function.iterate_succ_apply']
    set w := (f c)^[n] z
    have low : ‖w‖ ^ 2 - ‖c‖ ≤ ‖f c w‖ := by
      have := norm_sub_le (w ^ 2 + c) c
      rw [add_sub_cancel_right, norm_pow] at this
      rw [f]; linarith
    have step : (‖z‖ - 1) * ‖w‖ ≤ ‖f c w‖ := by nlinarith
    constructor
    · nlinarith
    · calc (‖z‖ - 1) ^ (n + 1) * ‖z‖ = (‖z‖ - 1) * ((‖z‖ - 1) ^ n * ‖z‖) := by ring
        _ ≤ (‖z‖ - 1) * ‖w‖ := mul_le_mul_of_nonneg_left k (by linarith)
        _ ≤ _ := step

/-- Part (a). -/
lemma escape {c z : ℂ} (h2 : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    Tendsto (fun n => ‖(f c)^[n] z‖) atTop atTop :=
  tendsto_atTop_mono (fun n => (grows h2 hc n).2)
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (by linarith))

lemma one (c : ℂ) : (f c)^[1] 0 = c := by simp [f]

/-- Step 2. The orbit of `0` escapes as soon as one term has an absolute value above 2. -/
lemma leaves {c : ℂ} {n : ℕ} (h : 2 < ‖(f c)^[n] 0‖) : c ∉ M := by
  have key (m : ℕ) (hm : 2 < ‖(f c)^[m] 0‖) (hc : ‖c‖ ≤ ‖(f c)^[m] 0‖) : c ∉ M := by
    intro hM
    obtain ⟨C, hC⟩ := bounded_iff.mp hM
    refine unbounded (escape hm hc) (bounded_iff.mpr ⟨C, fun k => ?_⟩)
    rw [← Function.iterate_add_apply]
    exact hC _
  by_cases hc : ‖c‖ ≤ 2
  · exact key n h (hc.trans h.le)
  · have h1 := one c
    exact key 1 (by rw [h1]; exact not_le.mp hc) (by rw [h1])

lemma mem_iff (c : ℂ) : c ∈ M ↔ ∀ n, 1 ≤ n → ‖(f c)^[n] 0‖ ≤ 2 := by
  refine ⟨fun h n _ => not_lt.mp fun k => leaves k h, fun h => bounded_iff.mpr ⟨2, fun n => ?_⟩⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact h n hn

/-- Each iterate of `0` is a polynomial in the parameter; here only that it is entire. -/
lemma entire (n : ℕ) : Differentiable ℂ fun c => (f c)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply', f]
    exact (ih.pow 2).add differentiable_id

lemma inDisc : M ⊆ closedBall 0 2 := by
  intro c hc
  have := (mem_iff c).mp hc 1 le_rfl
  rwa [one, ← mem_closedBall_zero_iff] at this

lemma closed : IsClosed M := by
  have e : M = ⋂ n, ⋂ _ : 1 ≤ n, {c | ‖(f c)^[n] 0‖ ≤ 2} := by
    ext c; simp only [mem_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le (entire n).continuous.norm continuous_const

/-- For a real parameter the orbit of `0` is real. -/
lemma realOrbit (x : ℝ) (n : ℕ) :
    (f x)^[n] 0 = (((fun t : ℝ => t ^ 2 + x)^[n] 0 : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f]
    push_cast; rfl

/-- Step 3, for `c > 1/4`: the orbit grows by at least `c - 1/4` in each step. -/
lemma drifts {x : ℝ} (n : ℕ) : n * (x - 1 / 4) ≤ (fun t : ℝ => t ^ 2 + x)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    push_cast
    nlinarith [sq_nonneg ((fun t : ℝ => t ^ 2 + x)^[n] 0 - 1 / 2)]

/-- Step 3, for `-2 ≤ c ≤ 1/4`: the interval `[-β, β]` is mapped into itself. -/
lemma trapped {x : ℝ} (h : -2 ≤ x) (h' : x ≤ 1 / 4) (n : ℕ) :
    |(fun t : ℝ => t ^ 2 + x)^[n] 0| ≤ (1 + √(1 - 4 * x)) / 2 := by
  set r := √(1 - 4 * x) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have rr : r ^ 2 = 1 - 4 * x := Real.sq_sqrt (by linarith)
  set β := (1 + r) / 2 with hβ
  have half : 1 / 2 ≤ β := by linarith
  have fix : β ^ 2 + x = β := by rw [hβ]; linarith
  have low : -β ≤ x := by
    have : -2 * x - 1 ≤ r := by
      by_cases hx : 0 ≤ x
      · linarith
      · have := mul_nonneg (neg_nonneg.mpr (not_le.mp hx).le) (neg_le_iff_add_nonneg.mp h)
        exact Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  induction n with
  | zero => simp only [Function.iterate_zero, id, abs_zero]; linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := sq_le_sq' (abs_le.mp ih).1 (abs_le.mp ih).2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((fun t : ℝ => t ^ 2 + x)^[n] 0)], by linarith⟩

/-- Part (c). -/
lemma reals (x : ℝ) : (x : ℂ) ∈ M ↔ x ∈ Icc (-2) (1 / 4) := by
  constructor
  · intro h
    have a := mem_closedBall_zero_iff.mp (inDisc h)
    rw [Complex.norm_real, Real.norm_eq_abs] at a
    refine ⟨(abs_le.mp a).1, not_lt.mp fun k => ?_⟩
    refine unbounded ?_ h
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr k))
    rw [realOrbit, Complex.norm_real]
    exact (drifts n).trans (le_abs_self _)
  · rintro ⟨h, h'⟩
    refine bounded_iff.mpr ⟨(1 + √(1 - 4 * x)) / 2, fun n => ?_⟩
    rw [realOrbit, Complex.norm_real]
    exact trapped h h' n

/-- The outside of the disc of radius 2 is connected. -/
lemma outside : IsPreconnected {c : ℂ | 2 < ‖c‖} := by
  have e : {c : ℂ | 2 < ‖c‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi 2 ×ˢ univ) := by
    ext c
    constructor
    · intro h
      exact ⟨(‖c‖, c.arg), ⟨h, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I c⟩
    · rintro ⟨⟨r, t⟩, ⟨h, _⟩, rfl⟩
      have h : 2 < r := h
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact h.trans_le (le_abs_self r)
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- Step 4. A component of the complement has its boundary points in `M`. -/
lemma boundary (c w : ℂ) (hw : w ∈ frontier (connectedComponentIn Mᶜ c)) : w ∈ M := by
  set Ω := connectedComponentIn Mᶜ c
  have o : IsOpen Ω := closed.isOpen_compl.connectedComponentIn
  by_contra h
  obtain ⟨r, hr, sub⟩ := isOpen_iff.mp closed.isOpen_compl w h
  obtain ⟨y, hy, yΩ⟩ := mem_closure_iff_nhds.mp hw.1 _ (ball_mem_nhds w hr)
  have inside : ball w r ⊆ Ω := by
    have e : Ω = connectedComponentIn Mᶜ y := connectedComponentIn_eq yΩ
    rw [e]
    exact (convex_ball w r).isPreconnected.subset_connectedComponentIn hy sub
  exact hw.2 (o.interior_eq.symm ▸ inside (mem_ball_self hr))

/-- Step 4. Each component of the complement meets the outside of the disc. -/
lemma reaches {c : ℂ} (hc : c ∉ M) : ∃ w ∈ connectedComponentIn Mᶜ c, 2 < ‖w‖ := by
  by_contra! small
  have bd : IsBounded (connectedComponentIn Mᶜ c) :=
    isBounded_closedBall.subset fun w hw => mem_closedBall_zero_iff.mpr (small w hw)
  have hcc := mem_connectedComponentIn (F := Mᶜ) hc
  refine hc ((mem_iff c).mpr fun n hn => ?_)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le bd (entire n).diffContOnCl
    (fun w hw => (mem_iff w).mp (boundary c w hw) n hn) (subset_closure hcc)

/-- Part (d). -/
lemma noHoles : IsConnected Mᶜ := by
  have three : (3 : ℂ) ∈ {c : ℂ | 2 < ‖c‖} := by
    simp only [mem_ofPred_eq, Complex.norm_ofNat]; norm_num
  have sub : {c : ℂ | 2 < ‖c‖} ⊆ Mᶜ := fun c hc h =>
    (mem_closedBall_zero_iff.mp (inDisc h)).not_gt hc
  refine ⟨⟨3, sub three⟩, ?_⟩
  have e : connectedComponentIn Mᶜ 3 = Mᶜ := by
    refine (connectedComponentIn_subset _ _).antisymm fun c hc => ?_
    obtain ⟨w, hw, big⟩ := reaches hc
    have w3 := outside.subset_connectedComponentIn three sub big
    rw [connectedComponentIn_eq w3, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hc
  rw [← e]
  exact isPreconnected_connectedComponentIn

/-- ana.complex-dynamics.mandelbrot.proof. Parts (a), (b), (c) and (d). -/
theorem mandelbrot :
    (∀ c z : ℂ, 2 < ‖z‖ → ‖c‖ ≤ ‖z‖ → Tendsto (fun n => ‖(f c)^[n] z‖) atTop atTop) ∧
    (M = {c | ∀ n, 1 ≤ n → ‖(f c)^[n] 0‖ ≤ 2} ∧ IsCompact M ∧ M ⊆ closedBall 0 2) ∧
    (∀ x : ℝ, (x : ℂ) ∈ M ↔ x ∈ Icc (-2) (1 / 4)) ∧
    IsConnected Mᶜ :=
  ⟨fun _ _ => escape, ⟨Set.ext mem_iff, (isCompact_closedBall 0 2).of_isClosed_subset closed inDisc,
    inDisc⟩, reals, noHoles⟩

end Arche.Lessons.ComplexDynamics.Mandelbrot
