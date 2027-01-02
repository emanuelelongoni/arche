import Arche.Lessons.First.W5Exchange.AlongSequences
import Arche.Lessons.First.W5Exchange.FalseLimits

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.exchange.limits.syrup-and-water`, stated in the problem
"When the point moves too".

`Uniformly f g` is the definition of the text: for every `ε > 0` there is one `N` with
`d(f n s, g s) < ε` for all `n ≥ N` and all `s`.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange.AlongSequences (Uniformly moving_point)
open Arche.Lessons.First.W5Exchange.FalseLimits

/-- The third part. The bad points crowd at a point `s` of the interval. -/
theorem uniform_of_moving {f : ℕ → Icc (0 : ℝ) 1 → ℝ} {g : Icc (0 : ℝ) 1 → ℝ} (hg : Continuous g)
    (h : ∀ (s : Icc (0 : ℝ) 1) (x : ℕ → Icc (0 : ℝ) 1), Tendsto x atTop (𝓝 s) →
      Tendsto (fun n => f n (x n)) atTop (𝓝 (g s))) : Uniformly f g := by
  by_contra hno
  unfold Uniformly at hno
  push Not at hno
  -- for infinitely many `n` there is a bad point
  obtain ⟨ε, hε, bad⟩ := hno
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (frequently_atTop.2 bad)
  choose t ht using hbad
  -- a part of these points converges to a point `s` of the interval
  obtain ⟨s, -, ψ, hψ, hs⟩ := isCompact_univ.tendsto_subseq fun k => mem_univ (t k)
  have mono : StrictMono (φ ∘ ψ) := hφ.comp hψ
  -- for all other `n` we put `s`
  let x : ℕ → Icc (0 : ℝ) 1 := Function.extend (φ ∘ ψ) (t ∘ ψ) fun _ => s
  have hx (k : ℕ) : x (φ (ψ k)) = t (ψ k) := mono.injective.extend_apply _ _ k
  have lim : Tendsto x atTop (𝓝 s) := by
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hs.eventually hU)
    filter_upwards [eventually_ge_atTop (φ (ψ K))] with n hn
    by_cases hk : ∃ k, (φ ∘ ψ) k = n
    · obtain ⟨k, rfl⟩ := hk
      change x (φ (ψ k)) ∈ U
      rw [hx]
      exact hK k (mono.le_iff_le.1 hn)
    · change Function.extend (φ ∘ ψ) (t ∘ ψ) (fun _ => s) n ∈ U
      rw [Function.extend_apply' _ _ _ hk]
      exact mem_of_mem_nhds hU
  -- so the errors at these points go to 0, but they are at least `ε`
  have err := ((h s x lim).dist ((hg.tendsto s).comp lim)).comp mono.tendsto_atTop
  rw [dist_self] at err
  obtain ⟨k, hk⟩ := (err.eventually (gt_mem_nhds hε)).exists
  simp only [Function.comp_apply, hx] at hk
  exact hk.not_ge (ht (ψ k))

/-- The claim `m8`. -/
theorem certificate :
    -- uniform convergence and a moving point
    (∀ (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (g : Icc (0 : ℝ) 1 → ℝ), Continuous g → Uniformly f g →
      ∀ (s : Icc (0 : ℝ) 1) (x : ℕ → Icc (0 : ℝ) 1), Tendsto x atTop (𝓝 s) →
        Tendsto (fun n => f n (x n)) atTop (𝓝 (g s))) ∧
    -- for the tents, which converge to 0 at each point, this fails at the points `1/n`
    ((∀ x : Icc (0 : ℝ) 1, Tendsto (fun n => tent n x) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) ∧ ∀ n : ℕ, 1 ≤ n → tent n (1 / n) = 1) ∧
    -- if it holds for every convergent sequence of points, the convergence is uniform
    (∀ (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (g : Icc (0 : ℝ) 1 → ℝ), Continuous g →
      (∀ (s : Icc (0 : ℝ) 1) (x : ℕ → Icc (0 : ℝ) 1), Tendsto x atTop (𝓝 s) →
        Tendsto (fun n => f n (x n)) atTop (𝓝 (g s))) → Uniformly f g) ∧
    -- on (0,1] the tents satisfy the condition and do not converge uniformly
    ((∀ (s : Ioc (0 : ℝ) 1) (x : ℕ → Ioc (0 : ℝ) 1), Tendsto x atTop (𝓝 s) →
        Tendsto (fun n => tent n (x n)) atTop (𝓝 0)) ∧
      ¬ Uniformly (fun n (x : Ioc (0 : ℝ) 1) => tent n x) fun _ => 0) := by
  refine ⟨fun f g hg h s x hx => moving_point h hg.continuousAt hx,
    ⟨fun x => tent_tendsto x.2.1, tendsto_const_div_atTop_nhds_zero_nat 1, fun n => tent_top⟩,
    fun f g hg h => uniform_of_moving hg h, fun s x hx => ?_, fun h => ?_⟩
  · -- the limit is positive, and from some place on the tent number `n` has passed by the point `x n`
    have ps : (0 : ℝ) < s := s.2.1
    have near : ∀ᶠ n in atTop, (s : ℝ) / 2 < x n :=
      ((continuous_subtypeVal.tendsto s).comp hx).eventually (lt_mem_nhds (half_lt_self ps))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [near, eventually_ge_atTop ⌈2 / ((s : ℝ) / 2)⌉₊] with n hn hN
    refine (tent_eventually (x n).2.1 ?_).symm
    exact (div_le_div_of_nonneg_left zero_le_two (half_pos ps) hn.le).trans (Nat.ceil_le.1 hN)
  · obtain ⟨N, hN⟩ := h 1 one_pos
    have hn : 1 ≤ N + 1 := by omega
    have p : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have := hN (N + 1) (by omega) ⟨1 / ((N + 1 : ℕ) : ℝ), one_div_pos.2 p, (top_mem hn).2⟩
    simp only [tent_top hn] at this
    norm_num at this

end Arche.Developments.SyrupAndWater.Claim8
