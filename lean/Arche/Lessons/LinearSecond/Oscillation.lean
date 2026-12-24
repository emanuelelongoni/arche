import Arche.Lessons.RealLine.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Perron's theorem: a positive matrix brings the greatest and the least ratio of two
positive columns closer together by a fixed factor. -/

namespace Arche.Lessons.LinearSecond.Oscillation
open Finset Matrix Filter Topology

variable {n : Type*} [Fintype n] [Nonempty n]

/-- The least ratio `m(x,y)`. -/
noncomputable def lo (x y : n → ℝ) : ℝ := univ.inf' univ_nonempty fun i => x i / y i
/-- The greatest ratio `M(x,y)`. -/
noncomputable def hi (x y : n → ℝ) : ℝ := univ.sup' univ_nonempty fun i => x i / y i

lemma lo_le (x y : n → ℝ) (i : n) : lo x y ≤ x i / y i := inf'_le _ (mem_univ i)
lemma le_hi (x y : n → ℝ) (i : n) : x i / y i ≤ hi x y :=
  le_sup' (fun i => x i / y i) (mem_univ i)

lemma lo_pos {x y : n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : 0 < lo x y :=
  (lt_inf'_iff _).mpr fun i _ => div_pos (hx i) (hy i)

variable {A : Matrix n n ℝ} {α β : ℝ}

omit [Nonempty n] in
/-- For `z ≥ 0` all entries of `Az` lie between `α σ(z)` and `β σ(z)`. -/
lemma entries (hA : ∀ i j, α ≤ A i j ∧ A i j ≤ β) {z : n → ℝ} (hz : ∀ i, 0 ≤ z i) (i : n) :
    α * ∑ j, z j ≤ (A *ᵥ z) i ∧ (A *ᵥ z) i ≤ β * ∑ j, z j := by
  simp only [mulVec, dotProduct, mul_sum]
  exact ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).1 (hz j),
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).2 (hz j)⟩

lemma image_pos (hα : 0 < α) (hA : ∀ i j, α ≤ A i j ∧ A i j ≤ β) {z : n → ℝ}
    (hz : ∀ i, 0 < z i) (i : n) : 0 < (A *ᵥ z) i :=
  (mul_pos hα (sum_pos (fun j _ => hz j) univ_nonempty)).trans_le
    (entries hA (fun j => (hz j).le) i).1

/-- Step 1. One application of `A` narrows the interval of the ratios by `1 - α/β`. -/
lemma oneApplication (hα : 0 < α) (hA : ∀ i j, α ≤ A i j ∧ A i j ≤ β) {x y : n → ℝ}
    (hy : ∀ i, 0 < y i) :
    lo x y ≤ lo (A *ᵥ x) (A *ᵥ y) ∧ lo (A *ᵥ x) (A *ᵥ y) ≤ hi (A *ᵥ x) (A *ᵥ y) ∧
    hi (A *ᵥ x) (A *ᵥ y) ≤ hi x y ∧
    hi (A *ᵥ x) (A *ᵥ y) - lo (A *ᵥ x) (A *ᵥ y) ≤ (1 - α / β) * (hi x y - lo x y) := by
  let i₀ := Classical.arbitrary n
  have hβ : 0 < β := hα.trans_le ((hA i₀ i₀).1.trans (hA i₀ i₀).2)
  set m := lo x y
  set M := hi x y
  let u : n → ℝ := x - m • y
  let w : n → ℝ := M • y - x
  have hu (i) : 0 ≤ u i := by
    simpa [u] using (le_div_iff₀ (hy i)).mp (lo_le x y i)
  have hw (i) : 0 ≤ w i := by
    simpa [w] using (div_le_iff₀ (hy i)).mp (le_hi x y i)
  have sy : 0 < ∑ j, y j := sum_pos (fun j _ => hy j) univ_nonempty
  have su : 0 ≤ ∑ j, u j := sum_nonneg fun j _ => hu j
  have sw : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => hw j
  have total : ∑ j, u j + ∑ j, w j = (M - m) * ∑ j, y j := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by simp [u, w]; ring
  have py (i) : 0 < (A *ᵥ y) i := image_pos hα hA hy i
  -- A nonnegative column divided by `Ay` is at least `α σ(z) / (β σ(y))`.
  have gain {z : n → ℝ} (hz : ∀ i, 0 ≤ z i) (i : n) :
      α * (∑ j, z j) / (β * ∑ j, y j) ≤ (A *ᵥ z) i / (A *ᵥ y) i :=
    div_le_div₀ ((mul_nonneg hα.le (sum_nonneg fun j _ => hz j)).trans (entries hA hz i).1)
      (entries hA hz i).1 (py i) (entries hA (fun j => (hy j).le) i).2
  have low (i) : m + α * (∑ j, u j) / (β * ∑ j, y j) ≤ (A *ᵥ x) i / (A *ᵥ y) i := by
    have e : (A *ᵥ x) i / (A *ᵥ y) i = m + (A *ᵥ u) i / (A *ᵥ y) i := by
      have := (py i).ne'
      simp only [u, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e]
    linarith [gain hu i]
  have high (i) : (A *ᵥ x) i / (A *ᵥ y) i ≤ M - α * (∑ j, w j) / (β * ∑ j, y j) := by
    have e : (A *ᵥ x) i / (A *ᵥ y) i = M - (A *ᵥ w) i / (A *ᵥ y) i := by
      have := (py i).ne'
      simp only [w, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e]
    linarith [gain hw i]
  have L : m + α * (∑ j, u j) / (β * ∑ j, y j) ≤ lo (A *ᵥ x) (A *ᵥ y) :=
    le_inf' _ _ fun i _ => low i
  have H : hi (A *ᵥ x) (A *ᵥ y) ≤ M - α * (∑ j, w j) / (β * ∑ j, y j) :=
    sup'_le _ _ fun i _ => high i
  have gu : 0 ≤ α * (∑ j, u j) / (β * ∑ j, y j) := by positivity
  have gw : 0 ≤ α * (∑ j, w j) / (β * ∑ j, y j) := by positivity
  refine ⟨by linarith, (lo_le _ _ i₀).trans (le_hi _ _ i₀), by linarith, ?_⟩
  have e : α * (∑ j, u j) / (β * ∑ j, y j) + α * (∑ j, w j) / (β * ∑ j, y j) =
      α / β * (M - m) := by
    rw [← add_div, ← mul_add, total]
    field_simp
  linarith

/-- The columns `x_k = A^k x₀`. -/
def iter (A : Matrix n n ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ iter A x₀ k

lemma iter_pos (hα : 0 < α) (hA : ∀ i j, α ≤ A i j ∧ A i j ≤ β) {x₀ : n → ℝ}
    (h₀ : ∀ i, 0 < x₀ i) (k : ℕ) : ∀ i, 0 < iter A x₀ k i := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact image_pos hα hA ih

/-- Step 2. The least and the greatest ratios of consecutive columns enclose a number `ρ > 0`,
and all ratios differ from it by at most `C c^k`. -/
lemma theNumber (hα : 0 < α) (hA : ∀ i j, α ≤ A i j ∧ A i j ≤ β) {x₀ : n → ℝ}
    (h₀ : ∀ i, 0 < x₀ i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k,
      lo (iter A x₀ (k+1)) (iter A x₀ k) ≤ ρ ∧ ρ ≤ hi (iter A x₀ (k+1)) (iter A x₀ k) ∧
      ∀ i, |iter A x₀ (k+1) i / iter A x₀ k i - ρ| ≤
        (hi (iter A x₀ 1) x₀ - lo (iter A x₀ 1) x₀) * (1 - α / β) ^ k := by
  let i₀ := Classical.arbitrary n
  have ab : α ≤ β := (hA i₀ i₀).1.trans (hA i₀ i₀).2
  have c0 : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one (hα.trans_le ab)).mpr ab)
  have c1 : 1 - α / β < 1 := sub_lt_self _ (div_pos hα (hα.trans_le ab))
  let x := iter A x₀
  have px := iter_pos hα hA h₀
  let m := fun k => lo (x (k+1)) (x k)
  let M := fun k => hi (x (k+1)) (x k)
  have step (k) := oneApplication hα hA (x := x (k+1)) (y := x k) (px k)
  have mono : Monotone m := monotone_nat_of_le_succ fun k => (step k).1
  have anti : Antitone M := antitone_nat_of_succ_le fun k => (step k).2.2.1
  have mM (k) : m k ≤ M k := (lo_le _ _ i₀).trans (le_hi _ _ i₀)
  have gap (k) : M k - m k ≤ (M 0 - m 0) * (1 - α / β) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc M (k+1) - m (k+1) ≤ (1 - α / β) * (M k - m k) := (step k).2.2.2
        _ ≤ (1 - α / β) * ((M 0 - m 0) * (1 - α / β) ^ k) := mul_le_mul_of_nonneg_left ih c0
        _ = _ := by ring
  have cross (j k) : m j ≤ M k :=
    (mono (le_max_left j k)).trans ((mM _).trans (anti (le_max_right j k)))
  have bm : BddAbove (Set.range m) := ⟨M 0, by rintro _ ⟨j, rfl⟩; exact cross j 0⟩
  have bM : BddBelow (Set.range M) := ⟨m 0, by rintro _ ⟨k, rfl⟩; exact cross 0 k⟩
  have limm := (RealLine.Sequences.monotoneLimits m).1 mono bm
  have limM := (RealLine.Sequences.monotoneLimits M).2 anti bM
  -- Both sequences have the same limit.
  have same : sInf (Set.range M) - sSup (Set.range m) = 0 := by
    refine tendsto_nhds_unique (limM.sub limm) (squeeze_zero (fun k => sub_nonneg.mpr (mM k)) gap ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).const_mul (M 0 - m 0)
  let ρ := sSup (Set.range m)
  have lowρ (k) : m k ≤ ρ := le_csSup bm ⟨k, rfl⟩
  have highρ (k) : ρ ≤ M k := by
    rw [show ρ = sInf (Set.range M) from (sub_eq_zero.mp same).symm]
    exact csInf_le bM ⟨k, rfl⟩
  refine ⟨ρ, (lo_pos (px 1) (px 0)).trans_le (lowρ 0), fun k => ⟨lowρ k, highρ k, fun i => ?_⟩⟩
  have a : m k ≤ x (k+1) i / x k i := lo_le _ _ i
  have b : x (k+1) i / x k i ≤ M k := le_hi _ _ i
  exact (abs_le.mpr ⟨by linarith [highρ k], by linarith [lowρ k]⟩ :
    |x (k+1) i / x k i - ρ| ≤ M k - m k).trans (gap k)

/-- Step 3. The columns `ρ^{-k} x_k` converge to a positive column `v` with `Av = ρv`. -/
lemma theVector (hα : 0 < α) (hA : ∀ i j, α ≤ A i j ∧ A i j ≤ β) {x₀ : n → ℝ}
    (h₀ : ∀ i, 0 < x₀ i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : n → ℝ, (∀ i, 0 < v i) ∧
      Tendsto (fun k => (ρ ^ k)⁻¹ • iter A x₀ k) atTop (𝓝 v) ∧ A *ᵥ v = ρ • v := by
  obtain ⟨ρ, hρ, bound⟩ := theNumber hα hA h₀
  let i₀ := Classical.arbitrary n
  have ab : α ≤ β := (hA i₀ i₀).1.trans (hA i₀ i₀).2
  have c0 : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one (hα.trans_le ab)).mpr ab)
  have c1 : 1 - α / β < 1 := sub_lt_self _ (div_pos hα (hα.trans_le ab))
  have px := iter_pos hα hA h₀
  let v : ℕ → n → ℝ := fun k => (ρ ^ k)⁻¹ • iter A x₀ k
  have pv (k i) : 0 < v k i := mul_pos (inv_pos.mpr (pow_pos hρ k)) (px k i)
  let δ : n → ℕ → ℝ := fun i k => v (k+1) i / v k i - 1
  have hδ (i k) : |δ i k| ≤
      (hi (iter A x₀ 1) x₀ - lo (iter A x₀ 1) x₀) / ρ * (1 - α / β) ^ k := by
    have e : δ i k = (iter A x₀ (k+1) i / iter A x₀ k i - ρ) / ρ := by
      have := (px k i).ne'
      simp only [δ, v, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hρ, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((bound k).2.2 i) hρ.le
  have sδ (i) : Summable (δ i) := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one c0 c1).mul_left _) (hδ i)
  -- The infinite product of the positive numbers `1 + δ` converges to a positive number.
  let l : n → ℕ → ℝ := fun i k => Real.log (1 + δ i k)
  have product (i k) : v k i = v 0 i * Real.exp (∑ j ∈ range k, l i j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 1 + δ i k = v (k+1) i / v k i := by simp [δ]
      rw [sum_range_succ, Real.exp_add, ← mul_assoc, ← ih]
      simp only [l]
      rw [e, Real.exp_log (div_pos (pv _ i) (pv _ i)), mul_div_cancel₀ _ (pv k i).ne']
  let a : n → ℝ := fun i => v 0 i * Real.exp (∑' j, l i j)
  have lim : Tendsto v atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i => by
    have s := (Real.summable_log_one_add_of_summable (sδ i)).hasSum.tendsto_sum_nat
    exact ((Real.continuous_exp.tendsto _).comp s |>.const_mul (v 0 i)).congr
      fun k => (product i k).symm
  refine ⟨ρ, hρ, a, fun i => mul_pos (pv 0 i) (Real.exp_pos _), lim, ?_⟩
  -- Pass to the limit in `A v_k = ρ v_{k+1}`.
  have eq (k) : A *ᵥ v k = ρ • v (k+1) := by
    simp only [v, mulVec_smul, smul_smul]
    rw [show iter A x₀ (k+1) = A *ᵥ iter A x₀ k from rfl]
    congr 1
    field_simp
    ring
  have left : Tendsto (fun k => A *ᵥ v k) atTop (𝓝 (A *ᵥ a)) :=
    ((continuous_const.matrix_mulVec continuous_id).tendsto a).comp lim
  exact tendsto_nhds_unique (left.congr eq) ((lim.comp (tendsto_add_atTop_nat 1)).const_smul ρ)

/-- lin.positive.perron.proof-by-oscillation. A real matrix with positive entries has a positive
number `ρ` and a column `v` with positive entries such that `Av = ρv`. -/
theorem perron (A : Matrix n n ℝ) (pos : ∀ i j, 0 < A i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = ρ • v := by
  -- `α` is the least and `β` the greatest entry of `A`.
  obtain ⟨p, hp⟩ := Finite.exists_min fun q : n × n => A q.1 q.2
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : n × n => A q.1 q.2
  obtain ⟨ρ, hρ, v, hv, -, eq⟩ := theVector (pos p.1 p.2)
    (fun i j => ⟨hp (i, j), hq (i, j)⟩) (x₀ := fun _ => 1) (fun _ => one_pos)
  exact ⟨ρ, hρ, v, hv, eq⟩

end Arche.Lessons.LinearSecond.Oscillation
