import Mathlib
import Arche.Lessons.Conformal.GridCauchy
import Arche.Lessons.Conformal.MovingPoles

open Set Metric Complex
noncomputable section
namespace Arche.Lessons.Conformal.Runge
open ComplexAnalysis.Primitive SquareCauchy GridCauchy MovingPoles

variable {K U : Set ℂ} {f g : ℂ → ℂ}

/-- The combination of simple fractions `∑ c/(w-z)` over a list of pairs `(w, c)`. -/
def fractions (L : List (ℂ × ℂ)) (z : ℂ) : ℂ := (L.map fun p => p.2/(p.1-z)).sum

/-- `f` can be uniformly approximated on `K` by combinations of functions `1/(w-z)`, `w ∉ K`. -/
def Fractional (K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ L : List (ℂ × ℂ), (∀ p ∈ L, p.1 ∉ K) ∧ ∀ z ∈ K, ‖f z - fractions L z‖ ≤ ε

lemma Fractional.add (hf : Fractional K f) (hg : Fractional K g) :
    Fractional K fun z => f z + g z := by
  intro ε he
  obtain ⟨L, hL, aL⟩ := hf (ε/2) (by positivity)
  obtain ⟨M, hM, aM⟩ := hg (ε/2) (by positivity)
  refine ⟨L ++ M, fun p hp => (List.mem_append.mp hp).elim (hL p) (hM p), fun z hz => ?_⟩
  have e : fractions (L ++ M) z = fractions L z + fractions M z := by simp [fractions]
  rw [e, add_sub_add_comm]
  linarith [norm_add_le (f z - fractions L z) (g z - fractions M z), aL z hz, aM z hz]

lemma scale (a : ℂ) (L : List (ℂ × ℂ)) (z : ℂ) :
    fractions (L.map fun p => (p.1, a*p.2)) z = a * fractions L z := by
  induction L with
  | nil => simp [fractions]
  | cons p L ih =>
    simp only [fractions, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma Fractional.const_mul (hf : Fractional K f) (a : ℂ) : Fractional K fun z => a * f z := by
  intro ε he
  obtain ⟨L, hL, aL⟩ := hf (ε/(‖a‖+1)) (by positivity)
  refine ⟨L.map fun p => (p.1, a*p.2), fun p hp => ?_, fun z hz => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hL q hq
  · rw [scale, ← mul_sub, norm_mul]
    have h := mul_le_mul_of_nonneg_left (aL z hz) (by positivity : 0 ≤ ‖a‖+1)
    rw [mul_div_cancel₀ _ (by positivity)] at h
    nlinarith [norm_nonneg (f z - fractions L z)]

/-- An integral over `[0,1]` whose integrand is uniformly continuous on `[0,1] × K` is a uniform
limit of finite sums. -/
lemma riemann (hK : IsCompact K) {F : ℝ → ℂ → ℂ}
    (c : ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Icc 0 1 ×ˢ K)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ K,
      ‖(∫ t in (0:ℝ)..1, F t z) - ∑ k ∈ Finset.range N, F (k/N) z * (1/N)‖ ≤ ε := by
  obtain ⟨η, hη, H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous c) ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1/η)
  have Np : (0:ℝ) < N := (by positivity : 0 < 1/η).trans hN
  have small : 1/(N:ℝ) < η := (one_div_lt hη Np).mp hN
  refine ⟨N, by exact_mod_cast Np, fun z hz => ?_⟩
  let a := fun k : ℕ => (k:ℝ)/N
  have a01 (k : ℕ) (hk : k ≤ N) : a k ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one Np).mpr (by exact_mod_cast hk)⟩
  have len (k : ℕ) : a (k+1) - a k = 1/N := by simp only [a]; push_cast; ring
  have mono (k : ℕ) : a k ≤ a (k+1) := by linarith [len k, (by positivity : 0 < 1/(N:ℝ))]
  have cz : ContinuousOn (fun t => F t z) (Icc 0 1) :=
    c.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t, z)) _) fun t ht => ⟨ht, hz⟩
  have piece (k : ℕ) (hk : k < N) : uIcc (a k) (a (k+1)) ⊆ Icc 0 1 := by
    rw [uIcc_of_le (mono k)]
    exact Icc_subset_Icc (a01 k hk.le).1 (a01 (k+1) hk).2
  have int (k : ℕ) (hk : k < N) :
      IntervalIntegrable (fun t => F t z) MeasureTheory.volume (a k) (a (k+1)) :=
    (cz.mono (piece k hk)).intervalIntegrable
  have cut := intervalIntegral.sum_integral_adjacent_intervals int
  have a0 : a 0 = 0 := by simp [a]
  have a1 : a N = 1 := div_self Np.ne'
  rw [a0, a1] at cut
  rw [← cut, ← Finset.sum_sub_distrib]
  have one (k : ℕ) (hk : k ∈ Finset.range N) :
      ‖(∫ t in a k..a (k+1), F t z) - F (k/N) z * (1/N)‖ ≤ ε * (1/N) := by
    have hk := Finset.mem_range.mp hk
    have con : F (k/N) z * (1/N) = ∫ _ in a k..a (k+1), F (k/N) z := by
      rw [intervalIntegral.integral_const, len, real_smul]
      push_cast
      ring
    rw [con, ← intervalIntegral.integral_sub (int k hk) intervalIntegrable_const]
    have B := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k+1))
      (f := fun t => F t z - F (k/N) z) (C := ε) fun t ht => by
        have tI := piece k hk (uIoc_subset_uIcc ht)
        rw [uIoc_of_le (mono k)] at ht
        have near : dist ((t, z) : ℝ × ℂ) (a k, z) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_pos (by linarith [ht.1])]
          linarith [ht.2, len k]
        have := H (t, z) ⟨tI, hz⟩ (a k, z) ⟨a01 k hk.le, hz⟩ near
        rw [dist_eq_norm] at this
        exact this.le
    rwa [len, abs_of_pos (by positivity)] at B
  refine (norm_sum_le_of_le _ one).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma listRange (N : ℕ) (u : ℕ → ℂ) : ∑ k ∈ Finset.range N, u k = ((List.range N).map u).sum := by
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ, List.range_succ, ih]

/-- The integral along a segment that does not meet `K` is a limit of simple fractions. -/
lemma side (hK : IsCompact K) {x y : ℂ} (c : ContinuousOn f (segment ℝ x y))
    (off : ∀ w ∈ segment ℝ x y, w ∉ K) :
    Fractional K fun z => seg (fun w => f w/(w-z)) x y := by
  let γ := fun t : ℝ => (AffineMap.lineMap x y t : ℂ)
  have on (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ segment ℝ x y := onSegment x y ht
  have cF : ContinuousOn (fun q : ℝ × ℂ => f (γ q.1)/(γ q.1 - q.2) * (y-x)) (Icc 0 1 ×ˢ K) := by
    have cγ : Continuous fun q : ℝ × ℂ => γ q.1 := (lineCont x y).comp continuous_fst
    have cf : ContinuousOn (fun q : ℝ × ℂ => f (γ q.1)) (Icc 0 1 ×ˢ K) :=
      c.comp cγ.continuousOn fun q hq => on q.1 (mem_prod.mp hq).1
    refine (cf.div (cγ.sub continuous_snd).continuousOn fun q hq =>
      sub_ne_zero.mpr fun e => ?_).mul continuousOn_const
    have qK : q.2 ∈ K := (mem_prod.mp hq).2
    rw [← e] at qK
    exact off _ (on q.1 (mem_prod.mp hq).1) qK
  intro ε he
  obtain ⟨N, hN, H⟩ := riemann (F := fun t z => f (γ t)/(γ t - z) * (y-x)) hK cF he
  refine ⟨(List.range N).map fun k : ℕ => (γ (k/N), f (γ (k/N)) * (y-x) * (1/N)), ?_, fun z hz => ?_⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hk : (k:ℝ) ≤ N := by exact_mod_cast (List.mem_range.mp hk).le
    exact off _ (on _ ⟨by positivity, div_le_one_of_le₀ hk (by positivity)⟩)
  · have h := H z hz
    rw [intervalIntegral.integral_mul_const] at h
    have e : fractions ((List.range N).map fun k : ℕ =>
        (γ (k/N), f (γ (k/N)) * (y-x) * (1/N))) z =
        ∑ k ∈ Finset.range N, f (γ (k/N))/(γ (k/N) - z) * (y-x) * (1/N) := by
      rw [fractions, List.map_map, listRange]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply]
      ring
    rw [e]
    exact h

/-- ana.conformal.runge.proof, Step 1: `f` can be uniformly approximated on `K` by
combinations of functions `1/(w-z)` with `w ∉ K`. -/
theorem simple (hK : IsCompact K) (o : IsOpen U) (sub : K ⊆ U) (d : DifferentiableOn ℂ f U) :
    Fractional K f := by
  obtain ⟨Γ, hΓ, formula⟩ := gridFormula hK o sub d
  have T : ∀ Δ : List (ℂ × ℂ), (∀ s ∈ Δ, segment ℝ s.1 s.2 ⊆ U \ K) →
      Fractional K fun z => total (fun w => f w/(w-z)) Δ := by
    intro Δ
    induction Δ with
    | nil => exact fun _ ε he => ⟨[], by simp, fun z _ => by simpa [total, fractions] using he.le⟩
    | cons s Δ ih =>
      intro h
      have hs := h s List.mem_cons_self
      simpa only [total, List.map_cons, List.sum_cons] using
        (side hK (d.continuousOn.mono fun w hw => (hs hw).1) fun w hw => (hs hw).2).add
          (ih fun r hr => h r (List.mem_cons_of_mem s hr))
  intro ε he
  obtain ⟨L, hL, aL⟩ := (T Γ hΓ).const_mul (1/(2*Real.pi*I)) ε he
  exact ⟨L, hL, fun z hz => by rw [formula z hz]; exact aL z hz⟩

/-- ana.conformal.runge.proof. Step 1 is `simple`, Step 2 is `MovingPoles.moving`. -/
theorem runge (hK : IsCompact K) (conn : IsConnected Kᶜ) (o : IsOpen U) (sub : K ⊆ U)
    (d : DifferentiableOn ℂ f U) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖f z - p.eval z‖ ≤ ε := by
  have poles : ∀ L : List (ℂ × ℂ), (∀ p ∈ L, p.1 ∉ K) → Limit K (fractions L) := by
    intro L
    induction L with
    | nil => exact fun _ => (Limit.poly 0).congr fun z _ => by simp [fractions]
    | cons p L ih =>
      intro h
      have one := (Limit.poly (K := K) (Polynomial.C p.2)).mul hK
        (moving hK conn (h p List.mem_cons_self))
      refine (one.add (ih fun q hq => h q (List.mem_cons_of_mem p hq))).congr fun z _ => ?_
      simp only [fractions, List.map_cons, List.sum_cons, Polynomial.eval_C, mul_one_div]
  refine Limit.closed (fun η hη => ?_) ε he
  obtain ⟨L, hL, aL⟩ := simple hK o sub d η hη
  exact ⟨fractions L, poles L hL, aL⟩

end Arche.Lessons.Conformal.Runge
