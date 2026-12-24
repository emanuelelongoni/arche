import Arche.Lessons.ComplexDynamics.FatouJulia
import Arche.Lessons.ComplexDynamics.Koenigs

open Filter Topology Set Metric Polynomial
namespace Arche.Lessons.ComplexDynamics.Critical
open Koenigs (inverse)
open FatouJulia (iter iter_succ iter_add iter_diff power power_eval iter_power filled)

variable {f ψ ψ' : ℂ → ℂ} {p l : ℂ} {r r' : ℝ}

/-- The inverse of the linear coordinate on the disc of the radius `r`. -/
structure Good (f : ℂ → ℂ) (p l : ℂ) (r : ℝ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 r)
  zero : ψ 0 = p
  one : deriv ψ 0 = 1
  eq : ∀ w ∈ ball (0 : ℂ) r, f (ψ w) = ψ (l * w)

/-- The identity theorem on convex open sets. -/
lemma identity {U : Set ℂ} {g h : ℂ → ℂ} {a : ℂ} (o : IsOpen U) (c : Convex ℝ U)
    (dg : DifferentiableOn ℂ g U) (dh : DifferentiableOn ℂ h U) (ha : a ∈ U)
    (e : g =ᶠ[𝓝 a] h) : EqOn g h U :=
  (dg.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (dh.analyticOnNhd o)
    c.isPreconnected ha e

lemma scaled (l1 : ‖l‖ < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) : l * w ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at *
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg w) l1.le).trans_lt hw

/-- Step 1. The coordinate of Koenigs has an inverse near `0`, and every function `ψ` with the
properties agrees with it near `0`. -/
lemma start (hf : Differentiable ℂ f) (hp : f p = p) (hl : deriv f p = l) (l0 : l ≠ 0)
    (l1 : ‖l‖ < 1) : (∃ r > 0, ∃ ψ, Good f p l r ψ) ∧
    ∃ g : ℂ → ℂ, ∀ r > 0, ∀ ψ, Good f p l r ψ → ψ =ᶠ[𝓝 0] g := by
  let F : ℂ → ℂ := fun z => f (z + p) - p
  have dF : Differentiable ℂ F := (hf.comp (differentiable_id.add_const p)).sub_const p
  have F0 : F 0 = 0 := by simp only [F, zero_add, hp, sub_self]
  have Fl : deriv F 0 = l := by
    have h : HasDerivAt f l (0 + p) := by rw [zero_add, ← hl]; exact (hf p).hasDerivAt
    exact (h.comp_add_const 0 p |>.sub_const p).deriv
  obtain ⟨⟨φ, a, z, o, e⟩, -⟩ := Koenigs.koenigs F l (dF.analyticAt 0) F0 Fl l0 l1.ne
  obtain ⟨g, ag, g0, dg, left, right⟩ := inverse a (by rw [o]; exact one_ne_zero)
  rw [z] at ag g0 dg right
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [g0] using ag.continuousAt.tendsto
  have tF : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [F0] using (dF 0).continuousAt.tendsto
  constructor
  · obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.mp (right.and ((tg.eventually e).and
      (((tF.comp tg).eventually left).and ag.eventually_analyticAt)))
    refine ⟨r, hr, fun w => g w + p, fun w hw =>
      ((H w hw).2.2.2.differentiableAt.add_const p).differentiableWithinAt, by rw [g0, zero_add],
      ?_, fun w hw => ?_⟩
    · rw [deriv_add_const, dg, o, inv_one]
    · obtain ⟨h₁, h₂, h₃, -⟩ := H w hw
      rw [Function.comp_apply, h₂, h₁] at h₃
      rw [h₃]
      simp only [F, sub_add_cancel]
  · refine ⟨fun w => g w + p, fun r hr ψ G => ?_⟩
    have m : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
    have aψ : AnalyticAt ℂ ψ 0 := G.diff.analyticAt m
    let k : ℂ → ℂ := fun w => ψ w - p
    have ak : AnalyticAt ℂ k 0 := aψ.sub analyticAt_const
    have k0 : k 0 = 0 := by simp only [k, G.zero, sub_self]
    have tk : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [k0] using ak.continuousAt.tendsto
    have near : ∀ᶠ w in 𝓝 0, φ (k w) = w := by
      refine Koenigs.rigid (l := l) (h := fun w => φ (k w))
        (AnalyticAt.comp (by rw [k0]; exact a) ak) (by rw [k0, z]) ?_ l0 l1.ne ?_
      · have d₁ : HasDerivAt φ 1 (k 0) := by rw [k0, ← o]; exact a.differentiableAt.hasDerivAt
        have d₂ : HasDerivAt k 1 0 := by
          rw [← G.one]; exact aψ.differentiableAt.hasDerivAt.sub_const p
        have := (d₁.comp 0 d₂).deriv
        rwa [mul_one] at this
      · filter_upwards [m, tk.eventually e] with w hw h
        rw [← h]
        simp only [k, F, sub_add_cancel, G.eq w hw]
    filter_upwards [near, tk.eventually left] with w h₁ h₂
    rw [h₁] at h₂
    rw [h₂]
    simp only [k, sub_add_cancel]

/-- Step 1. The values of `ψ` are attracted by `p`. -/
lemma attracted (l1 : ‖l‖ < 1) (G : Good f p l r ψ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    Tendsto (fun n => f^[n] (ψ w)) atTop (𝓝 p) := by
  have e (n : ℕ) : l ^ n * w ∈ ball (0 : ℂ) r ∧ f^[n] (ψ w) = ψ (l ^ n * w) := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih.2, G.eq _ ih.1, pow_succ', mul_assoc]
      exact ⟨scaled l1 ih.1, rfl⟩
  have m := mem_ball_self (x := (0 : ℂ)) ((norm_nonneg w).trans_lt (mem_ball_zero_iff.mp hw))
  have c : Tendsto ψ (𝓝 0) (𝓝 p) := by
    have := (G.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds m)).tendsto
    rwa [G.zero] at this
  have t : Tendsto (fun n => l ^ n * w) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one l1).mul_const w
  exact (c.comp t).congr fun n => (e n).2.symm

/-- Step 1. All functions `ψ` are parts of one function. -/
lemma glue {g : ℂ → ℂ} (hg : ∀ r > 0, ∀ ψ, Good f p l r ψ → ψ =ᶠ[𝓝 0] g) (l1 : ‖l‖ < 1) :
    ∃ Ψ, ∀ r > 0, (∃ ψ, Good f p l r ψ) → Good f p l r Ψ := by
  classical
  let has (w : ℂ) := ∃ q : ℝ × (ℂ → ℂ), w ∈ ball (0 : ℂ) q.1 ∧ Good f p l q.1 q.2
  let Ψ : ℂ → ℂ := fun w => if h : has w then h.choose.2 w else 0
  refine ⟨Ψ, fun r hr ⟨ψ, G⟩ => ?_⟩
  have e : EqOn Ψ ψ (ball 0 r) := by
    intro w hw
    have h : has w := ⟨(r, ψ), hw, G⟩
    have E : Ψ w = h.choose.2 w := dite_eq_left h
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    have pos : 0 < h.choose.1 := (norm_nonneg w).trans_lt (mem_ball_zero_iff.mp h₁)
    rw [E]
    exact identity (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
      (h₂.diff.mono inter_subset_left) (G.diff.mono inter_subset_right)
      ⟨mem_ball_self pos, mem_ball_self hr⟩ ((hg _ pos _ h₂).trans (hg r hr ψ G).symm) ⟨h₁, hw⟩
  have near : Ψ =ᶠ[𝓝 0] ψ := eventually_of_mem (ball_mem_nhds 0 hr) e
  exact ⟨G.diff.congr e, near.self_of_nhds.trans G.zero, near.deriv_eq.trans G.one,
    fun w hw => by rw [e hw, e (scaled l1 hw), G.eq w hw]⟩

/-- Step 1. There is a largest disc, if the attracted points form a bounded set. -/
lemma largest (hf : Differentiable ℂ f) (hp : f p = p) (hl : deriv f p = l) (l0 : l ≠ 0)
    (l1 : ‖l‖ < 1) {C : ℝ}
    (bd : ∀ z, Tendsto (fun n => f^[n] z) atTop (𝓝 p) → ‖z‖ ≤ C) :
    ∃ r > 0, ∃ ψ, Good f p l r ψ ∧ ∀ r' > r, ¬ ∃ ψ', Good f p l r' ψ' := by
  obtain ⟨⟨r₀, h₀, G₀⟩, g, hg⟩ := start hf hp hl l0 l1
  obtain ⟨Ψ, H⟩ := glue hg l1
  let S : Set ℝ := {r | 0 < r ∧ ∃ ψ, Good f p l r ψ}
  have near {w : ℂ} {r : ℝ} (hr : r ∈ S) (hw : w ∈ ball (0 : ℂ) r) :
      DifferentiableAt ℂ Ψ w ∧ f (Ψ w) = Ψ (l * w) :=
    ⟨(H r hr.1 hr.2).diff.differentiableAt (isOpen_ball.mem_nhds hw), (H r hr.1 hr.2).eq w hw⟩
  have G₀ := H r₀ h₀ G₀
  have bS : BddAbove S := by
    by_contra no
    have big (w : ℂ) : ∃ r ∈ S, w ∈ ball (0 : ℂ) r := by
      obtain ⟨r, hr, h⟩ := not_bddAbove_iff.mp no ‖w‖
      exact ⟨r, hr, mem_ball_zero_iff.mpr h⟩
    have ent : Differentiable ℂ Ψ := fun w => by
      obtain ⟨r, hr, h⟩ := big w
      exact (near hr h).1
    have b : Bornology.IsBounded (range Ψ) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨w, rfl⟩
      obtain ⟨r, hr, h⟩ := big w
      exact bd _ (attracted l1 (H r hr.1 hr.2) h)
    obtain ⟨c, hc⟩ := ent.exists_eq_const_of_bounded b
    have := G₀.one
    rw [hc] at this
    exact zero_ne_one ((deriv_const 0 c).symm.trans this)
  have mem₀ : r₀ ∈ S := ⟨h₀, _, G₀⟩
  have in₀ {w : ℂ} (hw : w ∈ ball (0 : ℂ) (sSup S)) : ∃ r ∈ S, w ∈ ball (0 : ℂ) r := by
    obtain ⟨r, hr, h⟩ := exists_lt_of_lt_csSup ⟨r₀, mem₀⟩ (mem_ball_zero_iff.mp hw)
    exact ⟨r, hr, mem_ball_zero_iff.mpr h⟩
  refine ⟨sSup S, h₀.trans_le (le_csSup bS mem₀), Ψ, ⟨fun w hw => ?_, G₀.zero, G₀.one,
    fun w hw => ?_⟩, fun r' hr' h => ?_⟩
  · obtain ⟨r, hr, h⟩ := in₀ hw
    exact (near hr h).1.differentiableWithinAt
  · obtain ⟨r, hr, h⟩ := in₀ hw
    exact (near hr h).2
  · exact hr'.not_ge (le_csSup bS ⟨(h₀.trans_le (le_csSup bS mem₀)).trans hr', h⟩)

/-- Step 2. Continuation at a point of the boundary, if no zero of `f'` is attracted. -/
lemma continuation (hf : Differentiable ℂ f) (l1 : ‖l‖ < 1) {C : ℝ}
    (bd : ∀ z, Tendsto (fun n => f^[n] z) atTop (𝓝 p) → ‖z‖ ≤ C)
    (no : ∀ z, Tendsto (fun n => f^[n] z) atTop (𝓝 p) → deriv f z ≠ 0)
    (hr : 0 < r) (G : Good f p l r ψ) {a : ℂ} (ha : ‖a‖ = r) :
    ∃ ε > 0, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball a ε) ∧
      EqOn χ ψ (ball a ε ∩ ball 0 r) := by
  -- the sequence `w_j → a` in the disc
  let w : ℕ → ℂ := fun j => ((1 - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * a
  have tw : Tendsto w atTop (𝓝 a) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at this
    have := ((Complex.continuous_ofReal.tendsto 1).comp this).mul_const a
    rwa [Complex.ofReal_one, one_mul] at this
  have hw (j : ℕ) : w j ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, ha]
    have h₁ : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have h₂ : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  obtain ⟨z, -, s, hs, tz⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r := C))
    (x := fun j => ψ (w j)) fun j => mem_closedBall_zero_iff.mpr (bd _ (attracted l1 G (hw j)))
  have tws := tw.comp hs.tendsto_atTop
  have la : l * a ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, ha]; nlinarith
  have cψ {x : ℂ} (hx : x ∈ ball (0 : ℂ) r) : ContinuousAt ψ x :=
    G.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  have ml : Tendsto (fun x => l * x) (𝓝 a) (𝓝 (l * a)) := (continuous_const_mul l).tendsto a
  have fz : f z = ψ (l * a) :=
    tendsto_nhds_unique ((hf.continuous.tendsto z).comp tz)
      (((cψ la).tendsto.comp (ml.comp tws)).congr fun j => (G.eq _ (hw (s j))).symm)
  have Az : Tendsto (fun n => f^[n] z) atTop (𝓝 p) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [Function.iterate_succ_apply, fz]
    exact attracted l1 G la
  obtain ⟨g, ag, -, -, left, -⟩ := inverse (hf.analyticAt z) (no z Az)
  rw [fz] at ag
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.mp
    ((ml.eventually (isOpen_ball.mem_nhds la)).and
      (((cψ la).tendsto.comp ml).eventually ag.eventually_analyticAt))
  have dχ : DifferentiableOn ℂ (fun x => g (ψ (l * x))) (ball a ε) := fun x hx => by
    have h := (G.diff.differentiableAt (isOpen_ball.mem_nhds (H x hx).1))
    have h' : DifferentiableAt ℂ (fun x => l * x) x := differentiableAt_id.const_mul l
    exact ((H x hx).2.differentiableAt.comp x (h.comp x h')).differentiableWithinAt
  refine ⟨ε, hε, _, dχ, ?_⟩
  obtain ⟨j, h₁, h₂⟩ := ((tz.eventually left.eventually_nhds).and
    (tws.eventually (ball_mem_nhds a hε))).exists
  refine identity (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
    (dχ.mono inter_subset_left) (G.diff.mono inter_subset_right) ⟨h₂, hw (s j)⟩ ?_
  filter_upwards [(cψ (hw (s j))).tendsto.eventually h₁, isOpen_ball.mem_nhds (hw (s j))] with x a b
  rwa [G.eq x b] at a

/-- Step 3. Two of the discs that meet have a common point in the disc of the radius `r`. -/
lemma meet {a b : ℂ} {ε δ : ℝ} (ne : a ≠ b) (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hε : 0 < ε)
    (hδ : 0 < δ) {w : ℂ} (hw : w ∈ ball a ε ∩ ball b δ) :
    ∃ x, x ∈ ball a ε ∩ ball b δ ∧ x ∈ ball (0 : ℂ) r := by
  have dist : ‖a - b‖ < ε + δ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right a b w, mem_ball'.mp hw.1, mem_ball'.mp hw.2]
  have s : 0 < ε + δ := by positivity
  have sum : δ / (ε + δ) + ε / (ε + δ) = 1 := by field_simp; ring
  have sum' : ((δ / (ε + δ) : ℝ) : ℂ) + ((ε / (ε + δ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, sum, Complex.ofReal_one]
  have part {t : ℝ} (ht : 0 < t) : t / (ε + δ) * ‖a - b‖ < t := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ s]
    exact mul_lt_mul_of_pos_left dist ht
  refine ⟨(δ / (ε + δ)) • a + (ε / (ε + δ)) • b, ⟨?_, ?_⟩, mem_ball_zero_iff.mpr
    (norm_combo_lt_of_ne ha.le hb.le ne (by positivity) (by positivity) sum)⟩
  · rw [mem_ball_iff_norm, Complex.real_smul, Complex.real_smul,
      show ((δ / (ε + δ) : ℝ) : ℂ) * a + ((ε / (ε + δ) : ℝ) : ℂ) * b - a =
        -(((ε / (ε + δ) : ℝ) : ℂ) * (a - b)) by linear_combination a * sum',
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact part hε
  · rw [mem_ball_iff_norm, Complex.real_smul, Complex.real_smul,
      show ((δ / (ε + δ) : ℝ) : ℂ) * a + ((ε / (ε + δ) : ℝ) : ℂ) * b - b =
        ((δ / (ε + δ) : ℝ) : ℂ) * (a - b) by linear_combination b * sum',
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact part hδ

/-- Step 3. The continuations at all points of the circle give a function on a larger disc. -/
lemma larger (hf : Differentiable ℂ f) (l1 : ‖l‖ < 1) {C : ℝ}
    (bd : ∀ z, Tendsto (fun n => f^[n] z) atTop (𝓝 p) → ‖z‖ ≤ C)
    (no : ∀ z, Tendsto (fun n => f^[n] z) atTop (𝓝 p) → deriv f z ≠ 0)
    (hr : 0 < r) (G : Good f p l r ψ) : ∃ r' > r, ∃ ψ', Good f p l r' ψ' := by
  classical
  choose! ε hε χ dχ eχ using fun a (ha : ‖a‖ = r) => continuation hf l1 bd no hr G ha
  have agree {a b w : ℂ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) (h₁ : w ∈ ball a (ε a))
      (h₂ : w ∈ ball b (ε b)) : χ a w = χ b w := by
    by_cases ne : a = b
    · rw [ne]
    obtain ⟨x, hx, x0⟩ := meet ne ha hb (hε a ha) (hε b hb) ⟨h₁, h₂⟩
    refine identity (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
      ((dχ a ha).mono inter_subset_left) ((dχ b hb).mono inter_subset_right) hx ?_ ⟨h₁, h₂⟩
    filter_upwards [isOpen_ball.mem_nhds hx.1, isOpen_ball.mem_nhds hx.2,
      isOpen_ball.mem_nhds x0] with y p q s
    rw [eχ a ha ⟨p, s⟩, eχ b hb ⟨q, s⟩]
  let has (w : ℂ) := ∃ a, ‖a‖ = r ∧ w ∈ ball a (ε a)
  let Φ : ℂ → ℂ := fun w => if w ∈ ball (0 : ℂ) r then ψ w else
    if h : has w then χ h.choose w else 0
  have e₀ : EqOn Φ ψ (ball 0 r) := fun w hw => ite_eq_left hw
  have e₁ (a : ℂ) (ha : ‖a‖ = r) : EqOn Φ (χ a) (ball a (ε a)) := by
    intro w hw
    by_cases h : w ∈ ball (0 : ℂ) r
    · rw [e₀ h, eχ a ha ⟨hw, h⟩]
    · have k : has w := ⟨a, ha, hw⟩
      have : Φ w = χ k.choose w := (ite_eq_right h).trans (dite_eq_left k)
      rw [this]
      exact agree k.choose_spec.1 ha k.choose_spec.2 hw
  let U : Set ℂ := ball 0 r ∪ ⋃ a ∈ {a : ℂ | ‖a‖ = r}, ball a (ε a)
  have oU : IsOpen U := isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
  have dU (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ Φ w := by
    rcases hw with h | h
    · exact (G.diff.differentiableAt (isOpen_ball.mem_nhds h)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds h) e₀)
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp h
      exact ((dχ a ha).differentiableAt (isOpen_ball.mem_nhds h)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds h) (e₁ a ha))
  have cover : closedBall (0 : ℂ) r ⊆ U := by
    intro w hw
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with h | h
    · exact .inl (mem_ball_zero_iff.mpr h)
    · exact .inr (mem_iUnion₂.mpr ⟨w, h, mem_ball_self (hε w h)⟩)
  obtain ⟨δ, hδ, sub⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open oU cover
  rw [thickening_closedBall hδ hr.le] at sub
  have near : Φ =ᶠ[𝓝 0] ψ := eventually_of_mem (ball_mem_nhds 0 hr) e₀
  have dΦ : DifferentiableOn ℂ Φ (ball 0 (δ + r)) := fun w hw =>
    (dU w (sub hw)).differentiableWithinAt
  refine ⟨δ + r, by linarith, Φ, dΦ, near.self_of_nhds.trans G.zero, near.deriv_eq.trans G.one, ?_⟩
  refine identity isOpen_ball (convex_ball _ _) (hf.comp_differentiableOn dΦ)
    (dΦ.comp (differentiableOn_id.const_mul l) fun w hw => scaled l1 hw)
    (mem_ball_self (by positivity)) ?_
  filter_upwards [ball_mem_nhds 0 hr] with w hw
  exact (congrArg f (e₀ hw)).trans ((G.eq w hw).trans (e₀ (scaled l1 hw)).symm)

/-- Step 3. An attracting fixed point attracts a zero of the derivative. -/
lemma fixedPoint (hf : Differentiable ℂ f) (hp : f p = p) (l1 : ‖deriv f p‖ < 1) {C : ℝ}
    (bd : ∀ z, Tendsto (fun n => f^[n] z) atTop (𝓝 p) → ‖z‖ ≤ C) :
    ∃ q, deriv f q = 0 ∧ Tendsto (fun n => f^[n] q) atTop (𝓝 p) := by
  by_cases l0 : deriv f p = 0
  · refine ⟨p, l0, tendsto_const_nhds.congr fun n => (Function.iterate_fixed hp n).symm⟩
  by_contra! no
  obtain ⟨r, hr, ψ, G, max⟩ := largest hf hp rfl l0 l1 bd
  obtain ⟨r', hr', h⟩ := larger hf l1 bd (fun z hz h => no z h hz) hr G
  exact max r' hr' h

/-! ### Step 4: cycles of a polynomial -/

variable {P : ℂ[X]} {k : ℕ}

/-- The points `p, P p, …, P^(k-1) p` form an attracting cycle with `k` elements: they are
different, `P^k p = p`, and the derivative of `P^k` at `p` has an absolute value below `1`. -/
structure Attracting (P : ℂ[X]) (k : ℕ) (p : ℂ) : Prop where
  pos : 1 ≤ k
  different : InjOn (fun i => iter P i p) (Iio k)
  back : iter P k p = p
  small : ‖deriv (iter P k) p‖ < 1

/-- The set `{p, P p, …, P^(k-1) p}`. -/
noncomputable def cycle (P : ℂ[X]) (k : ℕ) (p : ℂ) : Set ℂ := (fun i => iter P i p) '' Iio k

/-- The chain rule along an orbit. -/
lemma chain (k : ℕ) (z : ℂ) :
    deriv (iter P k) z = ∏ i ∈ Finset.range k, P.derivative.eval (iter P i z) := by
  induction k with
  | zero => rw [Finset.prod_range_zero]; exact (hasDerivAt_id z).deriv
  | succ k ih =>
    have e : iter P (k + 1) = (fun x => P.eval x) ∘ iter P k := funext (iter_succ k)
    rw [Finset.prod_range_succ, ← ih, mul_comm, e]
    exact ((P.hasDerivAt (iter P k z)).comp z (iter_diff k z).hasDerivAt).deriv

lemma rest (hk : iter P k p = p) (n i : ℕ) : iter P (k * n + i) p = iter P i p := by
  rw [add_comm, iter_add]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [mul_add, mul_one, iter_add, hk, ih]

lemma cycle_eq (hk : 1 ≤ k) (h : iter P k p = p) : cycle P k p = range fun n => iter P n p := by
  apply (image_subset_range _ _).antisymm
  rintro _ ⟨n, rfl⟩
  exact ⟨n % k, Nat.mod_lt _ hk, by
    simp only
    conv_rhs => rw [← Nat.div_add_mod n k, rest h]⟩

/-- The multiplier is the same for all elements of a cycle. -/
lemma multiplier (h : iter P k p = p) (i : ℕ) :
    deriv (iter P k) (iter P i p) = deriv (iter P k) p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    set z := iter P i p with hz
    have back : iter P k z = z := by rw [hz, ← iter_add, add_comm, iter_add, h]
    rw [iter_succ, ← hz, chain, chain]
    cases k with
    | zero => rfl
    | succ n =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      have a (j : ℕ) : iter P j (P.eval z) = iter P (j + 1) z := rfl
      simp only [a, back]
      rfl

/-- A cycle is the orbit of each of its elements. -/
lemma orbit (hk : 1 ≤ k) (h : iter P k p = p) {q : ℂ} (hq : q ∈ cycle P k p) :
    cycle P k p = range fun n => iter P n q := by
  obtain ⟨i, hi, rfl⟩ := hq
  have hi : i < k := hi
  rw [cycle_eq hk h]
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n + (k - i), ?_⟩
    simp only
    rw [← iter_add, show n + (k - i) + i = n + k by omega, iter_add, h]
  · rintro ⟨n, rfl⟩
    exact ⟨n + i, iter_add _ _ _⟩

/-- Step 4. Each attracting cycle attracts a zero of `P'`. -/
lemma attracts (hd : 2 ≤ P.natDegree) (A : Attracting P k p) :
    ∃ q, P.derivative.eval q = 0 ∧ ∃ p' ∈ cycle P k p,
      Tendsto (fun n => iter P (k * n) q) atTop (𝓝 p') := by
  have deg : 2 ≤ (power P k).natDegree := by
    rw [power, natDegree_iterate_comp, natDegree_X, mul_one]
    exact hd.trans (Nat.le_self_pow (by have := A.pos; omega) _)
  have e : (fun z => (power P k).eval z) = iter P k := funext (power_eval k)
  have it (n : ℕ) : (iter P k)^[n] = iter P (k * n) := by
    funext z; rw [← iter_power, ← e]; rfl
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (FatouJulia.compact_filled deg).isBounded
  obtain ⟨q, dq, tq⟩ := fixedPoint (C := C) (iter_diff (P := P) k) A.back A.small (by
    intro z hz
    refine hC z ?_
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hz)
    refine ⟨M, fun n => ?_⟩
    rw [iter_power, ← it]
    exact hM _ (mem_range_self n))
  rw [chain, Finset.prod_eq_zero_iff] at dq
  obtain ⟨i, hi, zero⟩ := dq
  refine ⟨iter P i q, zero, iter P i p, ⟨i, Finset.mem_range.mp hi, rfl⟩, ?_⟩
  refine (((iter_diff (P := P) i).continuous.tendsto p).comp tq).congr fun n => ?_
  rw [Function.comp_apply, it, ← iter_add, ← iter_add, add_comm]

/-- Step 4. A point is attracted by one cycle only. -/
lemma sameCycle {k' : ℕ} {p' q a a' : ℂ} (A : Attracting P k p) (A' : Attracting P k' p')
    (ha : a ∈ cycle P k p) (ha' : a' ∈ cycle P k' p')
    (t : Tendsto (fun n => iter P (k * n) q) atTop (𝓝 a))
    (t' : Tendsto (fun n => iter P (k' * n) q) atTop (𝓝 a')) :
    cycle P k p = cycle P k' p' := by
  have e : a = a' := by
    refine tendsto_nhds_unique (t.comp (tendsto_id.const_mul_atTop' A'.pos))
      ((t'.comp (tendsto_id.const_mul_atTop' A.pos)).congr fun n => ?_)
    simp only [Function.comp_apply, id]
    congr 1; ring
  subst e
  rw [orbit A.pos A.back ha, orbit A'.pos A'.back ha']

/-- Step 4. The number of the attracting cycles. -/
lemma number (hd : 2 ≤ P.natDegree) :
    {Z | ∃ k p, Attracting P k p ∧ Z = cycle P k p}.encard ≤ (P.natDegree - 1 : ℕ) := by
  classical
  set S := {Z | ∃ k p, Attracting P k p ∧ Z = cycle P k p}
  have ex (Z : Set ℂ) (hZ : Z ∈ S) : ∃ q, P.derivative.eval q = 0 ∧
      ∃ k p, Attracting P k p ∧ Z = cycle P k p ∧ ∃ a ∈ cycle P k p,
        Tendsto (fun n => iter P (k * n) q) atTop (𝓝 a) := by
    obtain ⟨k, p, A, rfl⟩ := hZ
    obtain ⟨q, h, h'⟩ := attracts hd A
    exact ⟨q, h, k, p, A, rfl, h'⟩
  choose! q hq hq' using ex
  have inj : InjOn q S := by
    intro Z hZ Z' hZ' e
    obtain ⟨k, p, A, rfl, a, ha, t⟩ := hq' Z hZ
    obtain ⟨k', p', A', rfl, a', ha', t'⟩ := hq' Z' hZ'
    rw [← e] at t'
    exact sameCycle A A' ha ha' t t'
  have ne : P.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.mp h
    omega
  have maps : MapsTo q S (P.derivative.roots.toFinset : Set ℂ) := fun Z hZ => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots ne]
    exact hq Z hZ
  refine (encard_le_encard_of_injOn maps inj).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_derivative_le P))

/-- ana.complex-dynamics.critical.proof. The chain rule for the multiplier, the attracted zero of
the derivative, and the number of the attracting cycles. -/
theorem critical (P : ℂ[X]) (hd : 2 ≤ P.natDegree) :
    (∀ k p, Attracting P k p →
      deriv (iter P k) p = ∏ i ∈ Finset.range k, P.derivative.eval (iter P i p) ∧
      (∀ z ∈ cycle P k p, deriv (iter P k) z = deriv (iter P k) p) ∧
      ∃ q, P.derivative.eval q = 0 ∧ ∃ p' ∈ cycle P k p,
        Tendsto (fun n => iter P (k * n) q) atTop (𝓝 p')) ∧
    {Z | ∃ k p, Attracting P k p ∧ Z = cycle P k p}.encard ≤ (P.natDegree - 1 : ℕ) := by
  refine ⟨fun k p A => ⟨chain k p, ?_, attracts hd A⟩, number hd⟩
  rintro _ ⟨i, -, rfl⟩
  exact multiplier A.back i

end Arche.Lessons.ComplexDynamics.Critical
