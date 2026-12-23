import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Rigidity.Arm
open Real Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit vector with the direction `a`. -/
noncomputable def dir (a : ℝ) : Plane := !₂[cos a, sin a]

/-- `p 0, …, p n` is a chain whose `i`-th segment has the length `l i` and the
direction `θ i`, for `1 ≤ i ≤ n`. -/
def IsChain (n : ℕ) (l θ : ℕ → ℝ) (p : ℕ → Plane) : Prop :=
  ∀ i, i < n → p (i + 1) = p i + l (i + 1) • dir (θ (i + 1))

noncomputable def sumCos (n : ℕ) (l θ : ℕ → ℝ) : ℝ := ∑ i ∈ Icc 1 n, l i * cos (θ i)
noncomputable def sumSin (n : ℕ) (l θ : ℕ → ℝ) : ℝ := ∑ i ∈ Icc 1 n, l i * sin (θ i)

lemma chainSum {n : ℕ} {l θ : ℕ → ℝ} {p : ℕ → Plane} (h : IsChain n l θ p) :
    p n - p 0 = !₂[sumCos n l θ, sumSin n l θ] := by
  induction n with
  | zero => ext i; fin_cases i <;> simp [sumCos, sumSin]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    rw [h n (by omega), add_sub_right_comm, this]
    ext i; fin_cases i <;> simp [sumCos, sumSin, dir, sum_Icc_succ_top]

lemma chainNormSq {n : ℕ} {l θ : ℕ → ℝ} {p : ℕ → Plane} (h : IsChain n l θ p) :
    ‖p n - p 0‖ ^ 2 = sumCos n l θ ^ 2 + sumSin n l θ ^ 2 := by
  rw [chainSum h, EuclideanSpace.norm_eq, sq_sqrt (by positivity)]
  simp [sq_abs]

/-- A rotation adds one number to all directions and keeps the distance of the ends. -/
lemma rotation (n : ℕ) (l θ : ℕ → ℝ) (τ : ℝ) :
    sumCos n l (fun i => θ i + τ) ^ 2 + sumSin n l (fun i => θ i + τ) ^ 2 =
      sumCos n l θ ^ 2 + sumSin n l θ ^ 2 := by
  have c : sumCos n l (fun i => θ i + τ) = sumCos n l θ * cos τ - sumSin n l θ * sin τ := by
    simp only [sumCos, sumSin, sum_mul, ← sum_sub_distrib, cos_add]
    exact sum_congr rfl fun i _ => by ring
  have s : sumSin n l (fun i => θ i + τ) = sumSin n l θ * cos τ + sumCos n l θ * sin τ := by
    simp only [sumCos, sumSin, sum_mul, ← sum_add_distrib, sin_add]
    exact sum_congr rfl fun i _ => by ring
  rw [c, s]
  linear_combination (sumCos n l θ ^ 2 + sumSin n l θ ^ 2) * sin_sq_add_cos_sq τ

/-- If all directions are in `[-π, 0)` and the sum of the `l i * sin (θ i)` is `0`, then all
directions are `-π`, and the chain runs to the left. -/
lemma allLeft {n : ℕ} (hn : 1 ≤ n) {l θ : ℕ → ℝ} (hl : ∀ i ∈ Icc 1 n, 0 < l i)
    (h : ∀ i ∈ Icc 1 n, -π ≤ θ i ∧ θ i < 0) (hs : sumSin n l θ = 0) :
    sumCos n l θ < 0 := by
  have le : ∀ i ∈ Icc 1 n, l i * sin (θ i) ≤ 0 := fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (hl i hi).le
      (sin_nonpos_of_nonpos_of_neg_pi_le (h i hi).2.le (h i hi).1)
  have zero := (sum_eq_zero_iff_of_nonpos le).mp hs
  have pi : ∀ i ∈ Icc 1 n, θ i = -π := by
    intro i hi
    by_contra ne
    have : sin (θ i) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (h i hi).2 (lt_of_le_of_ne (h i hi).1 (Ne.symm ne))
    exact absurd (zero i hi) (mul_neg_of_pos_of_neg (hl i hi) this).ne
  apply sum_neg
  · intro i hi
    rw [pi i hi, cos_neg, cos_pi]
    linarith [hl i hi]
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩

/-- The same for directions in `(0, π]`. -/
lemma allLeft' {n : ℕ} (hn : 1 ≤ n) {l θ : ℕ → ℝ} (hl : ∀ i ∈ Icc 1 n, 0 < l i)
    (h : ∀ i ∈ Icc 1 n, 0 < θ i ∧ θ i ≤ π) (hs : sumSin n l θ = 0) :
    sumCos n l θ < 0 := by
  have := allLeft hn (θ := fun i => -θ i) hl
    (fun i hi => ⟨by linarith [(h i hi).2], by linarith [(h i hi).1]⟩)
    (by simpa [sumSin] using hs)
  simpa [sumCos] using this

/-- Adding the inequalities for the turning angles. -/
lemma telescope {n : ℕ} {θ θ' : ℕ → ℝ}
    (h : ∀ i, 1 ≤ i → i < n → |θ' (i + 1) - θ' i| ≤ θ (i + 1) - θ i) {i j : ℕ}
    (hi : 1 ≤ i) (ij : i ≤ j) (hj : j ≤ n) : |θ' j - θ' i| ≤ θ j - θ i := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have a := ih (by omega)
    have b := h j (by omega) (by omega)
    have := abs_sub_le (θ' (j + 1)) (θ' j) (θ' i)
    linarith

/-- Step 1: a suitable rotation of the new chain. -/
lemma suitableRotation {n : ℕ} (hn : 1 ≤ n) {l θ θ' : ℕ → ℝ}
    (hl : ∀ i ∈ Icc 1 n, 0 < l i) (lo : -π ≤ θ 1) (hi : θ n ≤ π)
    (hc : 0 < sumCos n l θ) (hs : sumSin n l θ = 0)
    (h : ∀ i, 1 ≤ i → i < n → |θ' (i + 1) - θ' i| ≤ θ (i + 1) - θ i) :
    ∃ τ, ∀ i ∈ Icc 1 n, |θ' i + τ| ≤ |θ i| := by
  have mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → θ i ≤ θ j := fun i j a b c => by
    linarith [telescope h a b c, abs_nonneg (θ' j - θ' i)]
  have first : θ 1 ≤ 0 := by
    by_contra pos
    push Not at pos
    refine absurd (allLeft' hn hl (fun i hi' => ?_) hs) (not_lt.mpr hc.le)
    obtain ⟨a, b⟩ := mem_Icc.mp hi'
    exact ⟨pos.trans_le (mono 1 i le_rfl a b), (mono i n a b le_rfl).trans hi⟩
  -- the largest index `k` with `θ k ≤ 0`
  obtain ⟨k, k1, kn, hk, max⟩ : ∃ k, 1 ≤ k ∧ k ≤ n ∧ θ k ≤ 0 ∧ (k < n → 0 < θ (k + 1)) := by
    classical
    let P := fun k => 1 ≤ k ∧ θ k ≤ 0
    have spec : P (Nat.findGreatest P n) := Nat.findGreatest_spec (P := P) hn ⟨le_rfl, first⟩
    refine ⟨Nat.findGreatest P n, spec.1, Nat.findGreatest_le n, spec.2, fun lt => ?_⟩
    by_contra le
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) lt
      ⟨by omega, not_lt.mp le⟩
  rcases kn.eq_or_lt with rfl | lt
  · -- all directions are at most `0`, and the last one is `0`
    have last : θ k = 0 := by
      by_contra ne
      have neg : θ k < 0 := lt_of_le_of_ne hk ne
      refine absurd (allLeft hn hl (fun i hi' => ?_) hs) (not_lt.mpr hc.le)
      obtain ⟨a, b⟩ := mem_Icc.mp hi'
      exact ⟨lo.trans (mono 1 i le_rfl a b), (mono i k a b le_rfl).trans_lt neg⟩
    refine ⟨-θ' k, fun i hi' => ?_⟩
    obtain ⟨a, b⟩ := mem_Icc.mp hi'
    have t := telescope h a b le_rfl
    rw [abs_sub_comm] at t
    rw [← sub_eq_add_neg, abs_of_nonpos ((mono i k a b le_rfl).trans hk)]
    linarith
  · have pos := max lt
    let δ := θ' (k + 1) - θ' k
    have hδ : |δ| ≤ θ (k + 1) - θ k := h k k1 lt
    -- the two intervals have a common point
    obtain ⟨t, t1, t2⟩ : ∃ t, |t| ≤ -θ k ∧ |t + δ| ≤ θ (k + 1) := by
      obtain ⟨d1, d2⟩ := abs_le.mp hδ
      refine ⟨Max.max (θ k) (-δ - θ (k + 1)), abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
      · linarith [le_max_left (θ k) (-δ - θ (k + 1))]
      · exact max_le (by linarith) (by linarith)
      · linarith [le_max_right (θ k) (-δ - θ (k + 1))]
      · have : Max.max (θ k) (-δ - θ (k + 1)) ≤ θ (k + 1) - δ :=
          max_le (by linarith) (by linarith)
        linarith
    refine ⟨t - θ' k, fun i hi' => ?_⟩
    obtain ⟨a, b⟩ := mem_Icc.mp hi'
    rcases le_or_gt i k with ik | ki
    · have s := telescope h a ik kn
      rw [abs_sub_comm] at s
      have := abs_add_le t (θ' i - θ' k)
      rw [abs_of_nonpos ((mono i k a ik kn).trans hk),
        show θ' i + (t - θ' k) = t + (θ' i - θ' k) by ring]
      linarith
    · have s := telescope h (by omega : 1 ≤ k + 1) ki b
      have := abs_add_le (t + δ) (θ' i - θ' (k + 1))
      rw [abs_of_pos (pos.trans_le (mono (k + 1) i (by omega) ki b)),
        show θ' i + (t - θ' k) = t + δ + (θ' i - θ' (k + 1)) by simp only [δ]; ring]
      linarith

/-- Step 2, for each segment: the cosine is even and decreases on `[0, π]`. -/
lemma cosLe {x y : ℝ} (h : |x| ≤ |y|) (hy : |y| ≤ π) : cos y ≤ cos x := by
  rw [← cos_abs x, ← cos_abs y]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy h

/-- Step 3, the case in which the last direction has changed its sign. -/
lemma lastSign {n : ℕ} (hn : 1 ≤ n) {l θ φ : ℕ → ℝ} (hl : ∀ i ∈ Icc 1 n, 0 < l i)
    (bound : ∀ i ∈ Icc 1 n, |θ i| ≤ π) (mono : ∀ i ∈ Icc 1 n, θ i ≤ θ n)
    (mono' : ∀ i ∈ Icc 1 n, φ i ≤ φ n) (le : ∀ i ∈ Icc 1 n, |φ i| ≤ |θ i|)
    (hs : sumSin n l θ = 0) (hc : 0 < sumCos n l θ)
    (hs' : sumSin n l φ = 0) (hc' : 0 < sumCos n l φ)
    (sign : φ n = -θ n) (ne : φ n ≠ θ n) : False := by
  have ne0 : θ n ≠ 0 := fun h => ne (by rw [sign, h, neg_zero])
  rcases lt_or_gt_of_ne ne0 with neg | pos
  · exact absurd (allLeft hn hl (fun i hi =>
      ⟨(abs_le.mp (bound i hi)).1, (mono i hi).trans_lt neg⟩) hs) (not_lt.mpr hc.le)
  · exact absurd (allLeft hn hl (fun i hi =>
      ⟨(abs_le.mp ((le i hi).trans (bound i hi))).1, (mono' i hi).trans_lt (by linarith)⟩)
      hs') (not_lt.mpr hc'.le)

/-- Reversal of the order. -/
lemma reverseSum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 n, f (n + 1 - i) = ∑ i ∈ Icc 1 n, f i := by
  refine sum_nbij' (fun i => n + 1 - i) (fun i => n + 1 - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [mem_Icc] at * <;> omega

/-- geo.rigidity.arm.proof, (a) and (b). -/
theorem arm {n : ℕ} (hn : 1 ≤ n) {l θ θ' : ℕ → ℝ} (hl : ∀ i, 1 ≤ i → i ≤ n → 0 < l i)
    (lo : -π ≤ θ 1) (inc : ∀ i, 1 ≤ i → i < n → θ i ≤ θ (i + 1)) (hi : θ n ≤ π)
    {p q : ℕ → Plane} (p0 : p 0 = 0) (hp : IsChain n l θ p) (hq : IsChain n l θ' q)
    {D : ℝ} (hD : 0 < D) (pn : p n = !₂[D, 0]) :
    ((∀ i, 1 ≤ i → i < n → |θ' (i + 1) - θ' i| ≤ θ (i + 1) - θ i) →
      ‖p n - p 0‖ ≤ ‖q n - q 0‖) ∧
    ((∀ i, 1 ≤ i → i < n →
        0 ≤ θ' (i + 1) - θ' i ∧ θ' (i + 1) - θ' i ≤ θ (i + 1) - θ i) →
      (∃ i, 1 ≤ i ∧ i < n ∧ θ' (i + 1) - θ' i < θ (i + 1) - θ i) →
      ‖p n - p 0‖ < ‖q n - q 0‖) := by
  have hl' : ∀ i ∈ Icc 1 n, 0 < l i := fun i h => hl i (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have ends := chainSum hp
  rw [pn, p0, sub_zero] at ends
  have hc : sumCos n l θ = D := by simpa using (congrArg (fun v : Plane => v 0) ends).symm
  have hs : sumSin n l θ = 0 := by simpa using (congrArg (fun v : Plane => v 1) ends).symm
  have len : ‖p n - p 0‖ = D := by
    have := chainNormSq hp
    rw [hc, hs] at this
    exact (sq_eq_sq₀ (norm_nonneg _) hD.le).mp (by linarith)
  have mono : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → θ i ≤ θ j := by
    intro i hi' j hj ij
    have := telescope (θ' := fun _ => 0) (θ := θ) (n := n)
      (fun i a b => by simpa using inc i a b) (mem_Icc.mp hi').1 ij (mem_Icc.mp hj).2
    simpa using this
  have one : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn⟩
  have top : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn, le_rfl⟩
  have bound : ∀ i ∈ Icc 1 n, |θ i| ≤ π := fun i h => abs_le.mpr
    ⟨lo.trans (mono 1 one i h (mem_Icc.mp h).1), (mono i h n top (mem_Icc.mp h).2).trans hi⟩
  rw [len]
  -- Step 2, with the rotated directions `θ' i + τ`
  have compare {τ : ℝ} (hτ : ∀ i ∈ Icc 1 n, |θ' i + τ| ≤ |θ i|) :
      D ≤ sumCos n l (fun i => θ' i + τ) := by
    rw [← hc]
    exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left (cosLe (hτ i h) (bound i h))
      (hl' i h).le
  have square (τ : ℝ) := (chainNormSq hq).trans (rotation n l θ' τ).symm
  have partA (h : ∀ i, 1 ≤ i → i < n → |θ' (i + 1) - θ' i| ≤ θ (i + 1) - θ i) :
      D ≤ ‖q n - q 0‖ := by
    obtain ⟨τ, hτ⟩ := suitableRotation hn hl' lo hi (hc ▸ hD) hs h
    have := compare hτ
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [square τ]
    nlinarith [sq_nonneg (sumSin n l fun i => θ' i + τ)]
  refine ⟨partA, fun h strict => ?_⟩
  -- Step 3
  have h' : ∀ i, 1 ≤ i → i < n → |θ' (i + 1) - θ' i| ≤ θ (i + 1) - θ i := fun i a b => by
    rw [abs_of_nonneg (h i a b).1]; exact (h i a b).2
  refine lt_of_le_of_ne (partA h') fun eq => ?_
  obtain ⟨τ, hτ⟩ := suitableRotation hn hl' lo hi (hc ▸ hD) hs h'
  let φ := fun i => θ' i + τ
  have ge : D ≤ sumCos n l φ := compare hτ
  have sq : D ^ 2 = sumCos n l φ ^ 2 + sumSin n l φ ^ 2 := by rw [eq]; exact square τ
  have hc' : sumCos n l φ = D := le_antisymm
    (le_of_sq_le_sq (by nlinarith [sq_nonneg (sumSin n l φ)]) hD.le) ge
  have hs' : sumSin n l φ = 0 := by rw [hc'] at sq; nlinarith
  have same : ∀ i ∈ Icc 1 n, φ i = θ i ∨ φ i = -θ i := by
    intro i hi'
    have := (sum_eq_sum_iff_of_le fun i h => mul_le_mul_of_nonneg_left
      (cosLe (hτ i h) (bound i h)) (hl' i h).le).mp (hc.trans hc'.symm) i hi'
    have c := mul_left_cancel₀ (hl' i hi').ne' this
    rw [← cos_abs, ← cos_abs (θ' i + τ)] at c
    exact abs_eq_abs.mp (injOn_cos ⟨abs_nonneg _, bound i hi'⟩
      ⟨abs_nonneg _, (hτ i hi').trans (bound i hi')⟩ c).symm
  have mono' : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → φ i ≤ φ j := by
    intro i hi' j hj ij
    have := telescope (θ' := fun _ => 0) (θ := θ') (n := n)
      (fun i a b => by simpa using (h i a b).1) (mem_Icc.mp hi').1 ij (mem_Icc.mp hj).2
    simpa [φ] using this
  -- adding the inequalities in (b)
  have total : φ n - φ 1 < θ n - θ 1 := by
    obtain ⟨i, a, b, c⟩ := strict
    have u := (abs_le.mp (telescope h' le_rfl a b.le)).2
    have v := (abs_le.mp (telescope h' (by omega : 1 ≤ i + 1) b le_rfl)).2
    simp only [φ]
    linarith
  by_cases last : φ n = θ n
  · have first : φ 1 ≠ θ 1 := fun e => by rw [last, e] at total; exact lt_irrefl _ total
    -- a reflection in the first axis and a reversal of the order
    have mem : ∀ i ∈ Icc 1 n, n + 1 - i ∈ Icc 1 n := fun i h => by
      simp only [mem_Icc] at *; omega
    have rs (ψ : ℕ → ℝ) : sumSin n (fun i => l (n + 1 - i)) (fun i => -ψ (n + 1 - i)) =
        -sumSin n l ψ := by
      simp only [sumSin, sin_neg, mul_neg, sum_neg_distrib]
      rw [reverseSum n fun i => l i * sin (ψ i)]
    have rc (ψ : ℕ → ℝ) : sumCos n (fun i => l (n + 1 - i)) (fun i => -ψ (n + 1 - i)) =
        sumCos n l ψ := by
      simp only [sumCos, cos_neg]
      rw [reverseSum n fun i => l i * cos (ψ i)]
    have e : n + 1 - n = 1 := by omega
    refine lastSign hn (l := fun i => l (n + 1 - i)) (θ := fun i => -θ (n + 1 - i))
      (φ := fun i => -φ (n + 1 - i)) (fun i h => hl' _ (mem i h))
      (fun i h => by simpa using bound _ (mem i h)) (fun i h => ?_) (fun i h => ?_)
      (fun i h => by simpa using hτ _ (mem i h)) (by rw [rs, hs, neg_zero]) (by rwa [rc, hc])
      (by rw [rs, hs', neg_zero]) (by rwa [rc, hc']) ?_ ?_
    · simpa only [e, neg_le_neg_iff] using
        mono 1 one _ (mem i h) (mem_Icc.mp (mem i h)).1
    · simpa only [e, neg_le_neg_iff] using
        mono' 1 one _ (mem i h) (mem_Icc.mp (mem i h)).1
    · simpa only [e, neg_inj] using (same 1 one).resolve_left first
    · simpa only [e, ne_eq, neg_inj] using first
  · exact lastSign hn hl' bound (fun i h => mono i h n top (mem_Icc.mp h).2)
      (fun i h => mono' i h n top (mem_Icc.mp h).2) hτ hs (hc ▸ hD) hs' (hc' ▸ hD)
      ((same n top).resolve_left last) last

end Arche.Lessons.Rigidity.Arm
