import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic
open Polynomial Filter Topology
/-!
Steps 2, 3 and 4 of `ana.control.routh-hurwitz.proof`: the path from `p` to Routh's polynomial.
-/
noncomputable section
namespace Arche.Lessons.Control.RouthPath

/-- A real polynomial is stable if it is not zero and all its complex zeros have negative real
part. -/
def Stable (p : ℝ[X]) : Prop := p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.re < 0

/-- The polynomial `a₀Xⁿ + a₁Xⁿ⁻¹ + ⋯ + aₙ`. -/
def poly (n : ℕ) (a : ℕ → ℝ) : ℝ[X] := ∑ i ∈ Finset.range (n+1), C (a i) * X^(n-i)

/-- The polynomial `h = a₁Xⁿ⁻¹ + a₃Xⁿ⁻³ + ⋯`; the last index is at most `n`. -/
def odd (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range ((n+1)/2), C (a (2*j+1)) * X^(n-1-2*j)

/-- The polynomial `g = a₀Xⁿ + a₂Xⁿ⁻² + ⋯`. -/
def even (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range ((n+2)/2), C (a (2*j)) * X^(n-2*j)

/-- Routh's polynomial `q = p - (a₀/a₁)(a₁Xⁿ + a₃Xⁿ⁻² + a₅Xⁿ⁻⁴ + ⋯)`. -/
def routh (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  poly n a - C (a 0 / a 1) * ∑ j ∈ Finset.range ((n+1)/2), C (a (2*j+1)) * X^(n-2*j)

/-! ### Step 2 -/

private lemma parity (f : ℕ → ℝ[X]) (N : ℕ) : ∑ i ∈ Finset.range N, f i =
    ∑ j ∈ Finset.range ((N+1)/2), f (2*j) + ∑ j ∈ Finset.range (N/2), f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · rw [show (2*k+1+1)/2 = k+1 by omega, show (2*k+1)/2 = k by omega,
        show 2*k/2 = k by omega, Finset.sum_range_succ]
      ring
    · rw [show (2*k+1+1+1)/2 = k+1 by omega, show (2*k+1+1)/2 = k+1 by omega,
        show (2*k+1)/2 = k by omega, Finset.sum_range_succ (fun j => f (2*j+1))]
      ring

lemma parts (n : ℕ) (a : ℕ → ℝ) : poly n a = even n a + odd n a := by
  rw [poly, parity, even, odd]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n - (2*j+1) = n-1-2*j by omega]

/-- The path `p_s = p - sXh`. -/
def path (n : ℕ) (a : ℕ → ℝ) (s : ℝ) : ℝ[X] := poly n a - C s * (X * odd n a)

lemma shift {n : ℕ} (_ : 0 < n) (a : ℕ → ℝ) :
    X * odd n a = ∑ j ∈ Finset.range ((n+1)/2), C (a (2*j+1)) * X^(n-2*j) := by
  rw [odd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [mul_left_comm, ← pow_succ', show n-1-2*j+1 = n-2*j by omega]

lemma power {n j : ℕ} (h : 2*j ≤ n) (w : ℝ) :
    ((w:ℂ) * Complex.I)^(n-2*j) = ((w^(n-2*j) * (-1)^j : ℝ) : ℂ) * Complex.I^n := by
  conv_rhs => rw [show n = (n-2*j) + 2*j by omega, pow_add, pow_mul, Complex.I_sq]
  rw [show n - 2*j + 2*j - 2*j = n - 2*j by omega, mul_pow]
  push_cast
  have : ((-1:ℂ)^j) * (-1)^j = 1 := by rw [← mul_pow]; simp
  linear_combination (-(w:ℂ)^(n-2*j) * Complex.I^(n-2*j)) * this

/-- `g(iω)` is a real multiple of `iⁿ`, and `h(iω)` one of `iⁿ⁻¹`. -/
lemma evenAxis (n : ℕ) (a : ℕ → ℝ) (w : ℝ) :
    ∃ G : ℝ, aeval ((w:ℂ) * Complex.I) (even n a) = G * Complex.I^n := by
  refine ⟨∑ j ∈ Finset.range ((n+2)/2), a (2*j) * (w^(n-2*j) * (-1)^j), ?_⟩
  rw [even, map_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [map_mul, aeval_C, map_pow, aeval_X, power (by omega), Complex.coe_algebraMap,
    Complex.ofReal_mul (a _), mul_assoc]

lemma oddAxis (n : ℕ) (a : ℕ → ℝ) (w : ℝ) :
    ∃ H : ℝ, aeval ((w:ℂ) * Complex.I) (odd n a) = H * Complex.I^(n-1) := by
  refine ⟨∑ j ∈ Finset.range ((n+1)/2), a (2*j+1) * (w^(n-1-2*j) * (-1)^j), ?_⟩
  rw [odd, map_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [map_mul, aeval_C, map_pow, aeval_X, power (by omega), Complex.coe_algebraMap,
    Complex.ofReal_mul (a _), mul_assoc]

/-- Step 2. On the axis `p_s` vanishes exactly where `g` and `h` do. -/
lemma axis {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (s w : ℝ) :
    aeval ((w:ℂ) * Complex.I) (path n a s) = 0 ↔
      aeval ((w:ℂ) * Complex.I) (odd n a) = 0 ∧ aeval ((w:ℂ) * Complex.I) (even n a) = 0 := by
  obtain ⟨G, hG⟩ := evenAxis n a w
  obtain ⟨H, hH⟩ := oddAxis n a w
  have I0 (k : ℕ) : Complex.I^k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have e : aeval ((w:ℂ) * Complex.I) (path n a s) =
      ((H : ℂ) + ((G - s*w*H : ℝ) : ℂ) * Complex.I) * Complex.I^(n-1) := by
    rw [path, parts, map_sub, map_add, map_mul, map_mul, aeval_C, aeval_X, hG, hH,
      Complex.coe_algebraMap]
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast; ring
  rw [e, hG, hH, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [I0, or_false, Complex.ofReal_eq_zero]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    subst h1
    exact ⟨rfl, by simpa using h2⟩
  · rintro ⟨rfl, rfl⟩; simp

/-! ### The first two coefficients -/

/-- `p_s = (a₀ - s a₁)Xᵐ⁺² + a₁Xᵐ⁺¹ + (U - sV)` with `U`, `V` of degree at most `m`. -/
lemma shape (m : ℕ) (a : ℕ → ℝ) : ∃ U V : ℝ[X], U.natDegree ≤ m ∧ V.natDegree ≤ m ∧
    ∀ s, path (m+2) a s = C (a 0 - s * a 1) * X^(m+2) + C (a 1) * X^(m+1) + (U - C s * V) := by
  refine ⟨∑ i ∈ Finset.range (m+1), C (a (i+1+1)) * X^(m+2-(i+1+1)),
    ∑ j ∈ Finset.range ((m+1)/2), C (a (2*(j+1)+1)) * X^(m+2-2*(j+1)), ?_, ?_, fun s => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [path, shift (by omega), poly, Finset.sum_range_succ', Finset.sum_range_succ',
      show (m+2+1)/2 = (m+1)/2+1 by omega,
      Finset.sum_range_succ' (fun j => C (a (2*j+1)) * X^(m+2-2*j))]
    simp only [C_sub, C_mul, Nat.mul_zero, Nat.zero_add, Nat.sub_zero,
      show m+2-1 = m+1 by omega]
    ring

lemma tail {m : ℕ} {U : ℝ[X]} (h : U.natDegree ≤ m) :
    ∃ M ≥ 0, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖aeval z U‖ ≤ M * ‖z‖^m := by
  refine ⟨∑ i ∈ Finset.range (m+1), |U.coeff i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun z hz => ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)

section Path
variable {m : ℕ} {a : ℕ → ℝ}

/-- One bound for the lower terms of all `p_s` with `0 ≤ s ≤ s₁`. -/
lemma rest (m : ℕ) (a : ℕ → ℝ) (s₁ : ℝ) : ∃ M ≥ 0, ∀ s, 0 ≤ s → s ≤ s₁ → ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖aeval z (path (m+2) a s) - (((a 0 - s * a 1 : ℝ) : ℂ) * z + a 1) * z^(m+1)‖ ≤ M * ‖z‖^m := by
  obtain ⟨U, V, hU, hV, e⟩ := shape m a
  obtain ⟨M, hM, bU⟩ := tail hU
  obtain ⟨N, hN, bV⟩ := tail hV
  refine ⟨M + |s₁| * N, by positivity, fun s h0 h1 z hz => ?_⟩
  have : aeval z (path (m+2) a s) - (((a 0 - s * a 1 : ℝ) : ℂ) * z + a 1) * z^(m+1) =
      aeval z U - s * aeval z V := by
    rw [e]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
    push_cast
    ring
  rw [this]
  have hs : ‖(s:ℂ)‖ ≤ |s₁| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1.trans (le_abs_self _)
  calc _ ≤ ‖aeval z U‖ + ‖(s:ℂ)‖ * ‖aeval z V‖ := by rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ M * ‖z‖^m + |s₁| * (N * ‖z‖^m) :=
      add_le_add (bU z hz) (mul_le_mul hs (bV z hz) (norm_nonneg _) (abs_nonneg _))
    _ = _ := by ring

lemma pathDegree (m : ℕ) (a : ℕ → ℝ) {s : ℝ} (h : a 0 - s * a 1 ≠ 0) :
    (path (m+2) a s).natDegree = m+2 ∧ (path (m+2) a s).leadingCoeff = a 0 - s * a 1 := by
  obtain ⟨U, V, hU, hV, e⟩ := shape m a
  have low : (U - C s * V).natDegree ≤ m :=
    (natDegree_sub_le_of_le hU ((natDegree_C_mul_le _ _).trans hV)).trans (max_self m).le
  have c : (path (m+2) a s).coeff (m+2) = a 0 - s * a 1 := by
    rw [e, coeff_add, coeff_add, coeff_eq_zero_of_natDegree_lt (low.trans_lt (by omega))]
    simp only [coeff_C_mul_X_pow]
    simp
  have d : (path (m+2) a s).natDegree = m+2 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rwa [c]))
    rw [e]
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
      (low.trans (by omega))
  exact ⟨d, by rw [leadingCoeff, d, c]⟩

lemma pathEnd (m : ℕ) (a : ℕ → ℝ) {s : ℝ} (h : a 0 - s * a 1 = 0) (h1 : a 1 ≠ 0) :
    (path (m+2) a s).natDegree = m+1 ∧ (path (m+2) a s).leadingCoeff = a 1 := by
  obtain ⟨U, V, hU, hV, e⟩ := shape m a
  have low : (U - C s * V).natDegree ≤ m :=
    (natDegree_sub_le_of_le hU ((natDegree_C_mul_le _ _).trans hV)).trans (max_self m).le
  replace e := e s
  rw [h, C_0, zero_mul, zero_add] at e
  have c : (path (m+2) a s).coeff (m+1) = a 1 := by
    rw [e, coeff_add, coeff_eq_zero_of_natDegree_lt (low.trans_lt (by omega))]
    simp
  have d : (path (m+2) a s).natDegree = m+1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rwa [c]))
    rw [e]
    exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) (low.trans (by omega))
  exact ⟨d, by rw [leadingCoeff, d, c]⟩

lemma pathContinuous (n : ℕ) (a : ℕ → ℝ) :
    Continuous fun x : ℝ × ℂ => aeval x.2 (path n a x.1) := by
  simp only [path, map_sub, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
  have (p : ℝ[X]) : Continuous fun x : ℝ × ℂ => aeval x.2 p := p.continuous_aeval.comp continuous_snd
  have c1 := this (poly n a)
  have c2 := this (odd n a)
  fun_prop

/-- Limits of zeros in the closed right half-plane are such zeros. -/
lemma limitZero {n : ℕ} {s : ℕ → ℝ} {t R : ℝ} {z : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 t))
    (bd : ∀ k, ‖z k‖ ≤ R) (hz : ∀ k, aeval (z k) (path n a (s k)) = 0)
    (re : ∀ k, 0 ≤ (z k).re) : ∃ w : ℂ, 0 ≤ w.re ∧ aeval w (path n a t) = 0 := by
  obtain ⟨w, -, φ, mono, lim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R)) (x := z) (fun k => by simpa using bd k)
  refine ⟨w, ge_of_tendsto' ((Complex.continuous_re.tendsto w).comp lim) (fun k => re _), ?_⟩
  have := ((pathContinuous n a).tendsto (t, w)).comp
    ((hs.comp mono.tendsto_atTop).prodMk_nhds lim)
  exact tendsto_nhds_unique this (by
    refine tendsto_const_nhds.congr fun k => ?_
    exact (hz (φ k)).symm)

lemma eval_prod (p : ℝ[X]) (z : ℂ) : aeval z p =
    p.leadingCoeff * ((p.map (algebraMap ℝ ℂ)).roots.map (z - ·)).prod := by
  rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map]
  rfl

lemma rootMem {p : ℝ[X]} (hp : Stable p) {b : ℂ} (h : b ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    b.re < 0 := by
  refine hp.2 b ?_
  rw [← eval_map_algebraMap]
  exact (mem_roots'.mp h).2

lemma card (p : ℝ[X]) : (p.map (algebraMap ℝ ℂ)).roots.card = p.natDegree := by
  rw [← (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots, natDegree_map]

lemma distance {z b : ℂ} (hb : b.re < 0) : z.re ≤ ‖z - b‖ := by
  have := (le_abs_self _).trans (Complex.abs_re_le_norm (z-b))
  rw [Complex.sub_re] at this
  linarith

/-- Each zero has distance at least `Re z` from `z`. -/
lemma lower {p : ℝ[X]} (hp : Stable p) {z : ℂ} (hz : 0 < z.re) :
    |p.leadingCoeff| * z.re^p.natDegree ≤ ‖aeval z p‖ := by
  rw [eval_prod, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← card p]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have key : ∀ S : Multiset ℂ, (∀ b ∈ S, b.re < 0) →
      z.re^S.card ≤ ‖(S.map (z - ·)).prod‖ := by
    intro S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons b S ih =>
      intro h
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (distance (h b (by simp)))
        (ih fun c hc => h c (Multiset.mem_cons_of_mem hc)) (by positivity) (norm_nonneg _)
  exact key _ fun b hb => rootMem hp hb

/-- Comparison of the values at a real point `r` and at `z`. -/
lemma compare {p : ℝ[X]} (hp : Stable p) {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    ‖aeval (r:ℂ) p‖ ≤ (1 + ‖(r:ℂ) - z‖ / z.re)^p.natDegree * ‖aeval z p‖ := by
  set κ := 1 + ‖(r:ℂ) - z‖ / z.re
  have κ0 : 0 ≤ κ := by positivity
  rw [eval_prod, eval_prod, norm_mul, norm_mul, ← card p, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have key : ∀ S : Multiset ℂ, (∀ b ∈ S, b.re < 0) →
      ‖(S.map ((r:ℂ) - ·)).prod‖ ≤ κ^S.card * ‖(S.map (z - ·)).prod‖ := by
    intro S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons b S ih =>
      intro h
      have one : ‖(r:ℂ) - b‖ ≤ κ * ‖z - b‖ := by
        have t : ‖(r:ℂ) - b‖ ≤ ‖(r:ℂ) - z‖ + ‖z - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have d := mul_le_mul_of_nonneg_left (distance (z := z) (h b (by simp)))
          (show 0 ≤ ‖(r:ℂ) - z‖ / z.re by positivity)
        rw [div_mul_cancel₀ _ hz.ne'] at d
        linarith [show κ * ‖z-b‖ = ‖z-b‖ + ‖(r:ℂ) - z‖ / z.re * ‖z-b‖ by ring]
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
      calc _ ≤ (κ * ‖z-b‖) * (κ^S.card * ‖(S.map (z - ·)).prod‖) :=
            mul_le_mul one (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
  exact key _ fun b hb => rootMem hp hb

/-- The first coefficient of `p_s` is positive before the end. -/
lemma before (h1 : 0 < a 1) {s : ℝ} (h : s < a 0 / a 1) : 0 < a 0 - s * a 1 := by
  rw [lt_div_iff₀ h1] at h; linarith

lemma noAxis {n : ℕ} (hn : 0 < n) {s t : ℝ} (st : Stable (path n a s)) {z : ℂ}
    (hz : aeval z (path n a t) = 0) : z.re ≠ 0 := by
  intro re
  have e : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [re]) (by simp)
  have := (axis hn a s z.im).mpr ((axis hn a t z.im).mp (e ▸ hz))
  exact absurd (st.2 _ this) (by simp)

/-- Step 3. Stability is an open and closed condition on `[0, s₁)`. -/
lemma along (h1 : 0 < a 1) {s t : ℝ} (hs : s ∈ Set.Ico 0 (a 0 / a 1)) (ht : t ∈ Set.Ico 0 (a 0 / a 1))
    (st : Stable (path (m+2) a s)) : Stable (path (m+2) a t) := by
  have nz {s : ℝ} (h : s < a 0 / a 1) : path (m+2) a s ≠ 0 := by
    intro e
    have := (pathDegree m a (before h1 h).ne').1
    rw [e, natDegree_zero] at this; omega
  let Z : Set (Set.Ico 0 (a 0 / a 1)) := {s | Stable (path (m+2) a s)}
  have closed : IsClosed Z := by
    refine IsSeqClosed.isClosed fun u l hu hl => ⟨nz l.2.2, fun z hz => ?_⟩
    have hl' : Tendsto (fun k => (u k : ℝ)) atTop (𝓝 (l:ℝ)) := (continuous_subtypeVal.tendsto l).comp hl
    by_contra! re
    have re' : 0 < z.re := lt_of_le_of_ne re (noAxis (by omega) st hz).symm
    have bound (k) : (a 0 - u k * a 1) * z.re^(m+2) ≤ ‖aeval z (path (m+2) a (u k))‖ := by
      have pos := before h1 (u k).2.2
      obtain ⟨d, c⟩ := pathDegree m a pos.ne'
      have := lower (hu k) re'
      rwa [d, c, abs_of_pos pos] at this
    have lim := le_of_tendsto_of_tendsto'
      (((tendsto_const_nhds (x := a 0)).sub (hl'.mul_const (a 1))).mul_const (z.re^(m+2)))
      (((pathContinuous (m+2) a).tendsto ((l:ℝ), z)).comp
        (hl'.prodMk_nhds tendsto_const_nhds)).norm bound
    simp only [hz, norm_zero] at lim
    have := mul_pos (before h1 l.2.2) (pow_pos re' (m+2))
    linarith
  have opened : IsOpen Z := by
    rw [← isClosed_compl_iff]
    refine IsSeqClosed.isClosed fun u l hu hl => ?_
    have hl' : Tendsto (fun k => (u k : ℝ)) atTop (𝓝 (l:ℝ)) := (continuous_subtypeVal.tendsto l).comp hl
    have ex (k) : ∃ z : ℂ, aeval z (path (m+2) a (u k)) = 0 ∧ 0 ≤ z.re := by
      by_contra! no
      exact hu k ⟨nz (u k).2.2, no⟩
    choose z hz re using ex
    obtain ⟨M, M0, bd⟩ := rest m a (a 0 / a 1)
    let δ := (a 0 - l * a 1) / 2
    have δ0 : 0 < δ := half_pos (before h1 l.2.2)
    have ev : ∀ᶠ k in atTop, δ < a 0 - u k * a 1 :=
      ((tendsto_const_nhds (x := a 0)).sub (hl'.mul_const (a 1))).eventually_const_lt
        (half_lt_self (before h1 l.2.2))
    obtain ⟨K, hK⟩ := eventually_atTop.mp ev
    -- the first coefficients stay away from zero and the others are bounded
    have zb (k) (hk : K ≤ k) : ‖z k‖ ≤ max 1 ((a 1 + M) / δ) := by
      rcases le_total ‖z k‖ 1 with h | h
      · exact h.trans (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      have b := bd (u k) (u k).2.1 (u k).2.2.le (z k) h
      rw [hz, zero_sub, norm_neg, norm_mul, norm_pow] at b
      have zp : 0 < ‖z k‖^m := by positivity
      have b' : ‖((a 0 - u k * a 1 : ℝ) : ℂ) * z k + a 1‖ * ‖z k‖ ≤ M := by
        rw [pow_succ', ← mul_assoc] at b
        exact le_of_mul_le_mul_right b zp
      have c : ‖((a 0 - u k * a 1 : ℝ) : ℂ) * z k + a 1‖ ≤ M :=
        (le_mul_of_one_le_right (norm_nonneg _) h).trans b'
      have t := norm_sub_le (((a 0 - u k * a 1 : ℝ) : ℂ) * z k + a 1) (a 1 : ℂ)
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos h1, abs_of_pos (δ0.trans (hK k hk))] at t
      rw [le_div_iff₀ δ0]
      nlinarith [mul_le_mul_of_nonneg_right (hK k hk).le (norm_nonneg (z k))]
    obtain ⟨w, wr, w0⟩ := limitZero (hl'.comp (tendsto_add_atTop_nat K))
      (z := fun k => z (k+K)) (fun k => zb _ (by omega)) (fun k => hz _) (fun k => re _)
    exact fun h => absurd (h.2 w w0) (not_lt.mpr wr)
  have : PreconnectedSpace (Set.Ico 0 (a 0 / a 1)) :=
    Subtype.preconnectedSpace isPreconnected_Ico
  have all := IsClopen.eq_univ ⟨closed, opened⟩ ⟨⟨s, hs⟩, st⟩
  exact (Set.eq_univ_iff_forall.mp all ⟨t, ht⟩ : _)

/-- Step 4. Pass to the end `s₁ = a₀/a₁` of the path. -/
lemma theEnd (h0 : 0 < a 0) (h1 : 0 < a 1) : Stable (path (m+2) a 0) ↔ Stable (path (m+2) a (a 0 / a 1)) := by
  set s₁ := a 0 / a 1 with hs₁
  have s0 : 0 < s₁ := div_pos h0 h1
  have z1 : a 0 - s₁ * a 1 = 0 := by rw [hs₁, div_mul_cancel₀ _ h1.ne', sub_self]
  have q0 : path (m+2) a s₁ ≠ 0 := by
    intro e
    have := (pathEnd m a z1 h1.ne').1
    rw [e, natDegree_zero] at this; omega
  let s : ℕ → ℝ := fun k => s₁ - s₁ / (k+1)
  have sI (k) : s k ∈ Set.Ico 0 s₁ := by
    have : s₁ / ((k:ℝ)+1) ≤ s₁ := div_le_self s0.le (by linarith [k.cast_nonneg (α := ℝ)])
    have : 0 < s₁ / ((k:ℝ)+1) := by positivity
    constructor <;> simp only [s] <;> linarith
  have sl : Tendsto s atTop (𝓝 s₁) := by
    have := (tendsto_const_nhds (x := s₁)).sub
      ((tendsto_const_nhds (x := s₁)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1:ℝ)))))
    simpa [s] using this
  constructor
  · intro hp
    refine ⟨q0, fun z hz => ?_⟩
    by_contra! re
    have re' : 0 < z.re := lt_of_le_of_ne re (noAxis (by omega) hp hz).symm
    -- choose a real `r > 0` with `q(r) ≠ 0`
    obtain ⟨r, -, hr⟩ : ∃ r : ℝ, 0 < r ∧ (path (m+2) a s₁).eval r ≠ 0 := by
      by_contra! all
      exact q0 (eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite 0).mono fun r hr => all r hr))
    have bound (k) := compare (along h1 (Set.left_mem_Ico.mpr s0) (sI k) hp) re' r
    simp only [fun k => (pathDegree m a (before h1 (sI k).2).ne').1] at bound
    have cont (w : ℂ) := (((pathContinuous (m+2) a).tendsto (s₁, w)).comp
      (sl.prodMk_nhds tendsto_const_nhds)).norm
    have lim := le_of_tendsto_of_tendsto' (cont r) ((cont z).const_mul _) bound
    simp only [hz, norm_zero, mul_zero] at lim
    have e := norm_le_zero_iff.mp lim
    rw [show (r:ℂ) = algebraMap ℝ ℂ r from rfl, aeval_algebraMap_apply, coe_aeval_eq_eval] at e
    exact hr ((algebraMap ℝ ℂ).injective (e.trans (map_zero _).symm))
  · intro hq
    -- some `p_s` with `s < s₁` is stable
    obtain ⟨k, hk⟩ : ∃ k, Stable (path (m+2) a (s k)) := by
      by_contra! no
      have ex (k) : ∃ z : ℂ, aeval z (path (m+2) a (s k)) = 0 ∧ 0 ≤ z.re := by
        by_contra! no'
        refine no k ⟨fun e => ?_, no'⟩
        have := (pathDegree m a (before h1 (sI k).2).ne').1
        rw [e, natDegree_zero] at this; omega
      choose z hz re using ex
      obtain ⟨M, M0, bd⟩ := rest m a s₁
      -- the real part of `(a₀ - s a₁)z + a₁` is at least `a₁`, so the zeros are bounded
      have zb (k) : ‖z k‖ ≤ max 1 (M / a 1) := by
        rcases le_total ‖z k‖ 1 with h | h
        · exact h.trans (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have b := bd (s k) (sI k).1 (sI k).2.le (z k) h
        rw [hz, zero_sub, norm_neg, norm_mul, norm_pow, pow_succ', ← mul_assoc] at b
        have b' := le_of_mul_le_mul_right b (by positivity : 0 < ‖z k‖^m)
        have c : a 1 ≤ ‖((a 0 - s k * a 1 : ℝ) : ℂ) * z k + a 1‖ := by
          refine le_trans ?_ (Complex.re_le_norm _)
          rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
          linarith [mul_nonneg (before h1 (sI k).2).le (re k)]
        rw [le_div_iff₀ h1, mul_comm]
        exact (mul_le_mul_of_nonneg_right c (norm_nonneg _)).trans b'
      obtain ⟨w, wr, w0⟩ := limitZero sl zb hz re
      exact absurd (hq.2 w w0) (not_lt.mpr wr)
    exact along h1 (sI k) (Set.left_mem_Ico.mpr s0) hk

end Path

end Arche.Lessons.Control.RouthPath
