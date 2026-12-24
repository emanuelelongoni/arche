import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.Topology.Sequences

set_option autoImplicit false

/-!
On a finite-dimensional space there is one nearness: the proof by compactness.

If the lengths of the vectors with `|v|₁ = 1` came arbitrarily near to `0`, then a subsequence would
converge in every coordinate, to a vector that has the length `0` and is not `0`.

Mathlib's theorems on finite-dimensional normed spaces are not used. What is taken as known is that
bounded sequences of real numbers have convergent subsequences, and that `𝕜` is complete.
-/

namespace Arche.Lessons.First.W5Near.FiniteDimension

open NormMetric Filter Topology

/-- The theorem of Bolzano and Weierstrass for real numbers, as the prose cites it. -/
theorem real_subsequence {x : ℕ → ℝ} (h : ∀ k, |x k| ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t, Tendsto (x ∘ φ) atTop (𝓝 t) := by
  obtain ⟨t, -, φ, hφ, ht⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).tendsto_subseq fun k => abs_le.mp (h k)
  exact ⟨φ, hφ, t, ht⟩

section
variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ} {N : V → ℝ}

/-- The same for scalars in `𝕜`: treat real and imaginary parts one after the other. -/
theorem scalar_subsequence {x : ℕ → 𝕜} (h : ∀ k, ‖x k‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t, Tendsto (x ∘ φ) atTop (𝓝 t) := by
  obtain ⟨φ, hφ, a, ha⟩ := real_subsequence (x := fun k => RCLike.re (x k))
    fun k => (RCLike.abs_re_le_norm _).trans (h k)
  obtain ⟨ψ, hψ, b, hb⟩ := real_subsequence (x := fun k => RCLike.im (x (φ k)))
    fun k => (RCLike.abs_im_le_norm _).trans (h _)
  refine ⟨φ ∘ ψ, hφ.comp hψ, (a : 𝕜) + (b : 𝕜) * RCLike.I, ?_⟩
  have ha' := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp
    (ha.comp hψ.tendsto_atTop)
  have hb' := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hb
  refine (ha'.add (hb'.mul_const RCLike.I)).congr fun k => ?_
  simp [RCLike.re_add_im]

/-- Choose a subsequence for the first coordinate, a subsequence of it for the second, and so on. -/
theorem coordinate_subsequence {x : ℕ → Fin n → 𝕜} (h : ∀ k i, ‖x k i‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ t, Tendsto (fun k => x (φ k) i) atTop (𝓝 t) := by
  suffices H : ∀ s : Finset (Fin n), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ t, Tendsto (fun k => x (φ k) i) atTop (𝓝 t) by
    obtain ⟨φ, hφ, H⟩ := H Finset.univ
    exact ⟨φ, hφ, fun i => H i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i s _ ih =>
    obtain ⟨φ, hφ, H⟩ := ih
    obtain ⟨ψ, hψ, t, ht⟩ := scalar_subsequence (x := fun k => x (φ k) i) fun k => h _ i
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨t, ht⟩
    · obtain ⟨u, hu⟩ := H j hj
      exact ⟨u, hu.comp hψ.tendsto_atTop⟩

/-- Step 2, the argument: the lengths of the vectors with `|v|₁ = 1` do not come near to `0`. -/
theorem no_short_vectors (h : IsNorm 𝕜 N) (b : Module.Basis (Fin n) 𝕜 V) {v : ℕ → V}
    (h1 : ∀ k, coordSum b (v k) = 1) (hv : ∀ k : ℕ, N (v k) < 1 / ((k : ℝ) + 1)) : False := by
  -- Along a subsequence all coordinates converge. Let `w` have the limits as coordinates.
  obtain ⟨φ, hφ, hc⟩ := coordinate_subsequence (x := fun k i => b.repr (v k) i)
    fun k i => (le_coordSum b (v k) i).trans (h1 k).le
  choose t ht using hc
  let w : V := ∑ i, t i • b i
  have hw : ∀ i, b.repr w i = t i := fun i => by simp only [w, b.repr_sum_self]
  have conv : ConvergesTo (coordSum b) (fun k => v (φ k)) w :=
    (coordSum_convergesTo_iff b _ _).mpr fun i => by rw [hw]; exact ht i
  -- `|w|₁ = 1`, because `1 = |v_k|₁ ≤ |v_k - w|₁ + |w|₁` and `|w|₁ ≤ |w - v_k|₁ + 1`.
  have hS := coordSum_isNorm b
  have w1 : coordSum b w = 1 := by
    have lim : Tendsto (fun k => coordSum b (v (φ k))) atTop (𝓝 (coordSum b w)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) conv
      have a1 := hS.add_le (v (φ k) - w) w
      have a2 := hS.add_le (w - v (φ k)) (v (φ k))
      rw [sub_add_cancel] at a1 a2
      rw [hS.sub_comm] at a2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [h1] at lim
    exact tendsto_nhds_unique lim tendsto_const_nhds
  -- `N w ≤ C |v_k - w|₁ + 1/k → 0`.
  obtain ⟨C, -, hC⟩ := easy h b
  have w0 : N w ≤ 0 := by
    have r1 : Tendsto (fun k => C * coordSum b (v (φ k) - w)) atTop (𝓝 (C * 0)) :=
      conv.const_mul C
    have r2 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ge_of_tendsto' (by simpa using r1.add r2) fun k => ?_
    have a := h.add_le (w - v (φ k)) (v (φ k))
    rw [sub_add_cancel, h.sub_comm] at a
    have c := hC (v (φ k) - w)
    have d := hv (φ k)
    rw [one_div] at d
    linarith
  have : w = 0 := h.eq_zero w (le_antisymm w0 (h.nonneg w))
  rw [this, hS.zero] at w1
  exact zero_ne_one w1

/-- Step 2. Part (a), written with `|v|₁`. -/
theorem lower (h : IsNorm 𝕜 N) (b : Module.Basis (Fin n) 𝕜 V) :
    ∃ c > 0, ∀ v, c * coordSum b v ≤ N v := by
  by_contra! H
  have hS := coordSum_isNorm b
  choose u hu using fun k : ℕ => H (1 / ((k : ℝ) + 1)) (by positivity)
  have pos : ∀ k, 0 < coordSum b (u k) := fun k => by
    have : 0 < 1 / ((k : ℝ) + 1) * coordSum b (u k) := (h.nonneg _).trans_lt (hu k)
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  -- Divide by `|u_k|₁`.
  have scale : ∀ {M : V → ℝ}, IsNorm 𝕜 M → ∀ k,
      M ((((coordSum b (u k))⁻¹ : ℝ) : 𝕜) • u k) = (coordSum b (u k))⁻¹ * M (u k) := by
    intro M hM k
    rw [hM.smul, RCLike.norm_of_nonneg (inv_nonneg.mpr (pos k).le)]
  refine no_short_vectors h b (v := fun k => (((coordSum b (u k))⁻¹ : ℝ) : 𝕜) • u k)
    (fun k => ?_) fun k => ?_
  · rw [scale hS, inv_mul_cancel₀ (pos k).ne']
  · rw [scale h, inv_mul_eq_div, div_lt_iff₀ (pos k)]
    exact hu k

/-- Step 3, part (d). The coordinates of a Cauchy sequence are Cauchy sequences by (a), and the
vector with their limits as coordinates is the limit. -/
theorem complete (b : Module.Basis (Fin n) 𝕜 V) {c : ℝ} (hc : 0 < c)
    (hl : ∀ v, c * coordSum b v ≤ N v)
    (hcoord : ∀ x v, ConvergesTo N x v ↔
      ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i))) : IsCompleteFor N := by
  intro x hx
  have cau : ∀ i, CauchySeq fun k => b.repr (x k) i := fun i => by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨M, hM⟩ := hx (c * ε) (by positivity)
    refine ⟨M, fun j hj k hk => ?_⟩
    have a := le_coordSum b (x j - x k) i
    have e := (hl (x j - x k)).trans_lt (hM j hj k hk)
    rw [map_sub, sub_apply] at a
    rw [dist_eq_norm]
    exact a.trans_lt (lt_of_mul_lt_mul_left e hc.le)
  choose t ht using fun i => cauchySeq_tendsto_of_complete (cau i)
  exact ⟨∑ i, t i • b i, (hcoord _ _).mpr fun i => by rw [b.repr_sum_self]; exact ht i⟩

/-- Certifies `ana.near.finite-dimension.proof-by-compactness`: parts (a), (b), (c) and (d), for
every `n ≥ 0`. -/
theorem byCompactness (b : Module.Basis (Fin n) 𝕜 V) (N : V → ℝ) (h : IsNorm 𝕜 N) :
    (∃ c > 0, ∀ t : Fin n → 𝕜, c * ∑ i, ‖t i‖ ≤ N (∑ i, t i • b i)) ∧
    (∀ N' : V → ℝ, IsNorm 𝕜 N' → Equivalent N N') ∧
    (∀ x : ℕ → V,
      (∀ v, ConvergesTo N x v ↔ ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i))) ∧
      ((∃ v, ConvergesTo N x v) ↔ ∀ i, ∃ t, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 t))) ∧
    IsCompleteFor N := by
  obtain ⟨C, hC, hu⟩ := easy h b
  obtain ⟨c, hc, hl⟩ := lower h b
  have hS := coordSum_isNorm b
  have hcoord : ∀ x v, ConvergesTo N x v ↔
      ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i)) := fun x v => by
    rw [← coordSum_convergesTo_iff]
    exact (Equivalent.convergesTo_iff hS.nonneg h.nonneg
      ⟨c, C, hc, hC, fun v => ⟨hl v, hu v⟩⟩ x v).symm
  refine ⟨⟨c, hc, fun t => ?_⟩, fun N' h' => ?_, fun x => ⟨hcoord x, ?_, fun H => ?_⟩,
    complete b hc hl hcoord⟩
  · simpa only [coordSum, b.repr_sum_self] using hl (∑ i, t i • b i)
  · obtain ⟨C', hC', hu'⟩ := easy h' b
    obtain ⟨c', hc', hl'⟩ := lower h' b
    exact equivalent_of_bounds hc hC hc' hC' (fun v => ⟨hl v, hu v⟩) fun v => ⟨hl' v, hu' v⟩
  · rintro ⟨v, hv⟩ i
    exact ⟨_, (hcoord x v).mp hv i⟩
  · choose t ht using H
    exact ⟨∑ i, t i • b i, (hcoord _ _).mpr fun i => by rw [b.repr_sum_self]; exact ht i⟩

end

end Arche.Lessons.First.W5Near.FiniteDimension
