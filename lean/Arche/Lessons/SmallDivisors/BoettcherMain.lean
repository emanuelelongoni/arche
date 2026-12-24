import Mathlib
import Arche.Lessons.SmallDivisors.Boettcher

/-! Step 6 of ana.conformal.boettcher.proof, the continuity in the parameter, and the theorem. -/

open Set Metric Filter Topology Function Bornology
open Arche.Lessons.SmallDivisors.Escape Arche.Lessons.SmallDivisors.Infinity
open Arche.Lessons.SmallDivisors.Boettcher
noncomputable section
namespace Arche.Lessons.SmallDivisors.BoettcherMain

section
attribute [local irreducible] G coordinate Escape.φ f

/-- The set in part (c). -/
def O : Set (ℂ × ℂ) := {p | G p.1 0 < G p.1 p.2}

lemma openO : IsOpen O := by
  have a : Continuous fun p : ℂ × ℂ => (p.1, (0 : ℂ)) := continuous_fst.prodMk continuous_const
  exact isOpen_lt (continuousG.comp a) continuousG

/-- `φ_c(f^n(z)) = φ_c(z)^{2^n}`. -/
lemma powers {c z : ℂ} (h : z ∈ V c (G c 0)) (n : ℕ) :
    (f c)^[n] z ∈ V c (G c 0) ∧ coordinate c ((f c)^[n] z) = coordinate c z ^ 2 ^ n := by
  induction n with
  | zero => exact ⟨h, by simp⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨?_, by rw [(isStage c).sq _ ih.1, ih.2, ← pow_mul, pow_succ]⟩
    have a : G c 0 < G c ((f c)^[n] z) := ih.1
    show G c 0 < G c (f c _)
    rw [double]; linarith [nonneg c 0]

lemma rootsDiscrete {m : ℕ} (hm : m ≠ 0) : IsDiscrete {x : ℂ | x ^ m = 1} := by
  apply Set.Finite.isDiscrete
  refine (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun x hx => ?_
  exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm) _).mpr hx

set_option maxHeartbeats 800000 in
/-- Step 6. The coordinate is continuous in both variables. -/
lemma continuousCoordinate : ContinuousOn (fun p : ℂ × ℂ => coordinate p.1 p.2) O := by
  rintro ⟨c₀, z₀⟩ h₀
  have hz₀ : z₀ ∈ V c₀ (G c₀ 0) := h₀
  -- a path in `U_{c₀}` from `z₀` to a point far away
  let R := 2 + 2 * (‖c₀‖ + 1)
  obtain ⟨z₁, hz₁, far₁⟩ := ((bigV c₀ (G c₀ 0)).and (far (R + 1))).exists
  have joined := ((openV c₀ _).isConnected_iff_isPathConnected.mp
    (stage_connected (isStage c₀))).joinedIn z₀ hz₀ z₁ hz₁
  let γ : ℝ → ℂ := joined.somePath.extend
  have cγ : Continuous γ := joined.somePath.continuous_extend
  have γ0 : γ 0 = z₀ := joined.somePath.extend_zero
  have γ1 : γ 1 = z₁ := joined.somePath.extend_one
  have rγ : range γ = range joined.somePath := joined.somePath.extend_range
  have mγ (t) : γ t ∈ V c₀ (G c₀ 0) := by
    have : γ t ∈ range joined.somePath := rγ ▸ mem_range_self t
    obtain ⟨s, hs⟩ := this
    rw [← hs]; exact joined.somePath_mem s
  have kγ : IsCompact (range γ) := rγ ▸ isCompact_range joined.somePath.continuous
  obtain ⟨β, β0, hβ⟩ := kγ.exists_forall_le' (f := G c₀) (a := 0)
    (continuousG' c₀).continuousOn (by
      rintro _ ⟨t, rfl⟩; exact (nonneg c₀ 0).trans_lt (mγ t))
  -- a neighbourhood of the path
  let O' : Set (ℂ × ℂ) := O ∩ {p | β / 2 < G p.1 p.2}
  have oO' : IsOpen O' := openO.inter (isOpen_lt continuous_const continuousG)
  have kK : IsCompact ({c₀} ×ˢ range γ) := isCompact_singleton.prod kγ
  obtain ⟨δ, δ0, hδ⟩ := kK.exists_thickening_subset_open oO' (by
    rintro ⟨c, _⟩ ⟨hc, ⟨t, rfl⟩⟩
    have hc : c = c₀ := hc
    subst hc
    exact ⟨mγ t, lt_of_lt_of_le (half_lt_self β0) (hβ _ (mem_range_self t))⟩)
  let ε := min δ 1
  have ε0 : 0 < ε := lt_min δ0 one_pos
  let Q : Set (ℂ × ℂ × ℝ) := ball c₀ ε ×ˢ ball 0 ε ×ˢ univ
  have inO (q) (hq : q ∈ Q) : (q.1, γ q.2.2 + q.2.1) ∈ O' := by
    apply hδ
    rw [mem_thickening_iff]
    refine ⟨(c₀, γ q.2.2), ⟨rfl, mem_range_self _⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ((mem_ball.mp hq.1).trans_le (min_le_left _ _)) ?_
    have := mem_ball.mp hq.2.1
    rw [dist_eq_norm, add_sub_cancel_left]
    rw [dist_zero_right] at this
    exact this.trans_le (min_le_left _ _)
  have small (c) (hc : c ∈ ball c₀ ε) : ‖c‖ ≤ ‖c₀‖ + 1 := by
    have a := (mem_ball.mp hc).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at a
    linarith [norm_sub_norm_le c c₀]
  -- after `n` steps all points are far away
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * Real.log R < 2 ^ n * (β / 2) := by
    have : Tendsto (fun N : ℕ => (2 : ℝ) ^ N * (β / 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (half_pos β0)
    exact (this.eventually_gt_atTop _).exists
  have farQ (q) (hq : q ∈ Q) : (q.1, (f q.1)^[n] (γ q.2.2 + q.2.1)) ∈ Far := by
    apply farOf
    rw [doubles]
    have a : β / 2 < G q.1 (γ q.2.2 + q.2.1) := (inO q hq).2
    have b : Real.log (2 + 2 * ‖q.1‖) ≤ Real.log R :=
      Real.log_le_log (by positivity) (by simp only [R]; linarith [small _ hq.1])
    have d : (2 : ℝ) ^ n * (β / 2) ≤ 2 ^ n * G q.1 (γ q.2.2 + q.2.1) :=
      mul_le_mul_of_nonneg_left a.le (by positivity)
    linarith
  let F := fun q : ℂ × ℂ × ℝ => Escape.φ q.1 ((f q.1)^[n] (γ q.2.2 + q.2.1))
  have place : Continuous fun q : ℂ × ℂ × ℝ => (q.1, γ q.2.2 + q.2.1) := by fun_prop
  have cF : ContinuousOn F Q :=
    continuousφ.comp ((continuous_fst.prodMk ((continuousIterate n).comp place)).continuousOn) farQ
  have eF (q) (hq : q ∈ Q) : F q = coordinate q.1 (γ q.2.2 + q.2.1) ^ 2 ^ n := by
    rw [← (powers (inO q hq).1 n).2, isProduct (farQ q hq)]
  have nF : 0 ∉ F '' Q := by
    rintro ⟨q, hq, e⟩; exact (logφ (farQ q hq)).1 e
  have cvx : Convex ℝ Q := (convex_ball _ _).prod ((convex_ball _ _).prod convex_univ)
  have oQ : IsOpen Q := isOpen_ball.prod (isOpen_ball.prod isOpen_univ)
  have neQ : Q.Nonempty := ⟨(c₀, 0, 0), mem_ball_self ε0, mem_ball_self ε0, mem_univ _⟩
  have sc : IsSimplyConnected Q := by
    have := cvx.contractibleSpace neQ
    exact (inferInstance : SimplyConnectedSpace Q)
  obtain ⟨d, hd⟩ : ∃ d, d = 2 ^ n := ⟨_, rfl⟩
  have two : d ≠ 0 := by rw [hd]; positivity
  simp only [← hd] at eF
  -- a continuous root of order `2^n`
  obtain ⟨g, cg, hg⟩ := Complex.exists_continuousOn_pow_eq sc oQ cF nF two
  have g0 (q) (hq : q ∈ Q) : g q ≠ 0 := by
    intro e
    have := hg q
    rw [e, zero_pow two] at this
    exact nF ⟨q, hq, this.symm⟩
  let μ := fun q : ℂ × ℂ × ℝ => coordinate q.1 (γ q.2.2 + q.2.1) / g q
  have root (q) (hq : q ∈ Q) : μ q ^ d = 1 := by
    simp only [μ]
    rw [div_pow, ← eF q hq, hg q, div_self]
    exact fun e => nF ⟨q, hq, e⟩
  have disc := rootsDiscrete two
  -- the quotient does not depend on `t`
  have along (c) (hc : c ∈ ball c₀ ε) (v) (hv : v ∈ ball (0 : ℂ) ε) : μ (c, v, 0) = μ (c, v, 1) := by
    have m (t : ℝ) : (c, v, t) ∈ Q := ⟨hc, hv, mem_univ _⟩
    have k : ContinuousOn (fun t : ℝ => μ (c, v, t)) univ := by
      have a : ContinuousOn (fun t : ℝ => coordinate c (γ t + v)) univ :=
        (isStage c).hol.continuousOn.comp (by fun_prop) fun t _ => (inO _ (m t)).1
      have b : ContinuousOn (fun t : ℝ => g (c, v, t)) univ :=
        cg.comp (Continuous.continuousOn (by fun_prop)) fun t _ => m t
      exact a.div b fun t _ => g0 _ (m t)
    have mt : MapsTo (fun t : ℝ => μ (c, v, t)) univ {x : ℂ | x ^ d = 1} :=
      fun t _ => root (c, v, t) (m t)
    exact isPreconnected_univ.constant_of_mapsTo disc k mt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  -- at `t = 1` it does not depend on `(c,v)`
  have last : ∃ y : ℂ, ∀ c ∈ ball c₀ ε, ∀ v ∈ ball (0 : ℂ) ε, μ (c, v, 1) = y := by
    let P : Set (ℂ × ℂ) := ball c₀ ε ×ˢ ball 0 ε
    have m (p) (hp : p ∈ P) : (p.1, p.2, (1 : ℝ)) ∈ Q := ⟨hp.1, hp.2, mem_univ _⟩
    have fp (p) (hp : p ∈ P) : (p.1, z₁ + p.2) ∈ Far := by
      show 2 + 2 * ‖p.1‖ < ‖z₁ + p.2‖
      have a := small _ hp.1
      have b := (mem_ball.mp hp.2).trans_le (min_le_right _ _)
      rw [dist_zero_right] at b
      have d := norm_sub_norm_le z₁ (-p.2)
      rw [norm_neg, sub_neg_eq_add] at d
      simp only [R] at far₁
      linarith
    have k : ContinuousOn (fun p : ℂ × ℂ => μ (p.1, p.2, 1)) P := by
      have a : ContinuousOn (fun p : ℂ × ℂ => Escape.φ p.1 (z₁ + p.2)) P :=
        continuousφ.comp (Continuous.continuousOn (by fun_prop)) fp
      have b : ContinuousOn (fun p : ℂ × ℂ => g (p.1, p.2, 1)) P :=
        cg.comp (Continuous.continuousOn (by fun_prop)) m
      refine (a.div b fun p hp => g0 _ (m p hp)).congr fun p hp => ?_
      simp only [μ, γ1, Pi.div_apply]
      rw [isProduct (fp p hp)]
    have con : IsPreconnected P := 
      (convex_ball c₀ ε).isPreconnected.prod (convex_ball (0 : ℂ) ε).isPreconnected
    refine ⟨μ (c₀, 0, 1), fun c hc v hv => ?_⟩
    have mt : MapsTo (fun p : ℂ × ℂ => μ (p.1, p.2, 1)) P {x : ℂ | x ^ d = 1} :=
      fun p hp => root (p.1, p.2, 1) (m p hp)
    have p1 : (c, v) ∈ P := ⟨hc, hv⟩
    have p2 : (c₀, (0 : ℂ)) ∈ P := ⟨mem_ball_self ε0, mem_ball_self ε0⟩
    have e := con.constant_of_mapsTo disc k mt p1 p2
    exact e
  obtain ⟨y, hy⟩ := last
  -- so `φ_c(z₀ + v)` is a constant times `g(c,v,0)`
  let N : Set (ℂ × ℂ) := {p | p.1 ∈ ball c₀ ε ∧ p.2 - z₀ ∈ ball (0 : ℂ) ε}
  have oN : IsOpen N := (isOpen_ball.preimage continuous_fst).inter
    (isOpen_ball.preimage (continuous_snd.sub continuous_const))
  have hN : (c₀, z₀) ∈ N := ⟨mem_ball_self ε0, by simpa using ε0⟩
  have j : Continuous fun p : ℂ × ℂ => (p.1, p.2 - z₀, (0 : ℝ)) := by fun_prop
  have mj : MapsTo (fun p : ℂ × ℂ => (p.1, p.2 - z₀, (0 : ℝ))) N Q :=
    fun p hp => ⟨hp.1, hp.2, mem_univ _⟩
  have cN' : ContinuousOn (fun p : ℂ × ℂ => g (p.1, p.2 - z₀, 0)) N := cg.comp j.continuousOn mj
  have cN : ContinuousOn (fun p : ℂ × ℂ => y * g (p.1, p.2 - z₀, 0)) N := by
    exact continuousOn_const.mul cN'
  refine ((cN.continuousAt (oN.mem_nhds hN)).congr ?_).continuousWithinAt
  filter_upwards [oN.mem_nhds hN] with p hp
  have e := (along _ hp.1 _ hp.2).trans (hy _ hp.1 _ hp.2)
  have n0 := g0 (p.1, p.2 - z₀, 0) ⟨hp.1, hp.2, mem_univ _⟩
  simp only [μ, γ0, add_sub_cancel] at e
  rw [← e, div_mul_cancel₀ _ n0]

end

/-- ana.conformal.boettcher.proof. The limit `G_c(z)` of part (a), the coordinate `coordinate c` of
part (b) with its inverse and its uniqueness, and the continuity in `(c,z)` of part (c). -/
theorem boettcher :
    ((∀ c z : ℂ, Tendsto (fun n : ℕ => (2 ^ n)⁻¹ * Real.posLog ‖(fun z => z ^ 2 + c)^[n] z‖) atTop
        (𝓝 (G c z))) ∧
      (Continuous fun p : ℂ × ℂ => G p.1 p.2) ∧
      (∀ c z : ℂ, G c (z ^ 2 + c) = 2 * G c z) ∧
      ∀ c z : ℂ, G c z = 0 ↔ ∃ B : ℝ, ∀ n, ‖(fun z => z ^ 2 + c)^[n] z‖ ≤ B) ∧
    (∀ c : ℂ,
      (DifferentiableOn ℂ (coordinate c) {z | G c 0 < G c z} ∧
        (∀ z, G c 0 < G c z → coordinate c (z ^ 2 + c) = coordinate c z ^ 2) ∧
        Tendsto (fun z => coordinate c z / z) (cobounded ℂ) (𝓝 1)) ∧
      (∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ {z | G c 0 < G c z} →
        (∀ z, G c 0 < G c z → ψ (z ^ 2 + c) = ψ z ^ 2) →
        Tendsto (fun z => ψ z / z) (cobounded ℂ) (𝓝 1) →
        EqOn ψ (coordinate c) {z | G c 0 < G c z}) ∧
      BijOn (coordinate c) {z | G c 0 < G c z} {w | Real.exp (G c 0) < ‖w‖} ∧
      DifferentiableOn ℂ (invFunOn (coordinate c) {z | G c 0 < G c z})
        {w | Real.exp (G c 0) < ‖w‖} ∧
      ∀ z, G c 0 < G c z → Real.log ‖coordinate c z‖ = G c z) ∧
    IsOpen {p : ℂ × ℂ | G p.1 0 < G p.1 p.2} ∧
    ContinuousOn (fun p : ℂ × ℂ => coordinate p.1 p.2) {p | G p.1 0 < G p.1 p.2} :=
  ⟨⟨tendsG, continuousG, double, zero_iff⟩,
    fun c => ⟨⟨(isStage c).hol, (isStage c).sq, (isStage c).asym⟩,
      fun _ d e a => uniqueCoordinate (isStage c) ⟨d, e, a⟩,
      (isStage c).bij, stage_inverse (isStage c), (isStage c).log⟩,
    openO, continuousCoordinate⟩

end Arche.Lessons.SmallDivisors.BoettcherMain
