import Mathlib

open Filter Topology Finset
namespace Arche.Lessons.Ergodic.VanDerCorput

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def avg [NormedSpace ℝ E] (N : ℕ) (u : ℕ → E) := (N : ℝ)⁻¹ • ∑ n ∈ range N, u n

private lemma bound [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N)
    (u : ℕ → E) (B : ℝ) (h : ∀ i < N, ‖u i‖ ≤ B) : ‖avg N u‖ ≤ B := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn]
  simpa using norm_sum_le_of_le (range N) (n := fun _ => B)
    (fun i hi => h i (mem_range.mp hi))

private lemma shift [NormedSpace ℝ E] (u : ℕ → E) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B)
    (k N : ℕ) : ‖avg N (fun n => u (k+n)) - avg N u‖ ≤ 2*k*B / N := by
  have e := sum_range_add u k N
  rw [Nat.add_comm k N, sum_range_add] at e
  have eq : (∑ n ∈ range N, u (k+n)) - ∑ n ∈ range N, u n =
      (∑ n ∈ range k, u (N+n)) - ∑ n ∈ range k, u n := by
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← e, add_comm])
  have b (m : ℕ) : ‖∑ n ∈ range k, u (m+n)‖ ≤ k*B := by
    simpa using norm_sum_le_of_le (range k) (n := fun _ => B) (fun i _ => hb (m+i))
  rw [avg, avg, ← smul_sub, eq, norm_smul, Real.norm_of_nonneg (by positivity),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b0 := b 0
  simp only [zero_add] at b0
  exact (norm_sub_le _ _).trans (by linarith [b N])

private lemma shiftedZero (u : ℕ → ℝ) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B)
    (hu : Tendsto (fun N => avg N u) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N => avg N (fun n => u (k+n))) atTop (𝓝 0) := by
  have e := squeeze_zero (fun N => norm_nonneg _) (shift u hb k)
    (tendsto_const_div_atTop_nhds_zero_nat (2*k*B))
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr e).add hu

section RealSpace
variable [InnerProductSpace ℝ E] (u : ℕ → E) {B : ℝ}

private lemma windows (hb : ∀ n, ‖u n‖ ≤ B) {H : ℕ} (hH : 0 < H) (N : ℕ) :
    ‖avg N (fun n => avg H (fun i => u (i+1+n))) - avg N u‖ ≤ 2*H*B/N := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have b := bound hH (fun i => avg N (fun n => u (i+1+n)) - avg N u)
    (2*H*B/N) (by
      intro i hi
      apply (shift u hb (i+1) N).trans
      have hB := (norm_nonneg _).trans (hb 0)
      have hi' : ((i+1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hi
      gcongr)
  simp only [avg, sum_sub_distrib, sum_const, card_range, ← smul_sum,
    smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hp.ne'] at b ⊢
  rw [sum_comm, smul_comm]
  exact b

private lemma schwarz (v : ℕ → E) {N : ℕ} (hn : 0 < N) :
    ‖avg N v‖^2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖v n‖^2 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  have b := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun i => ‖v i‖)
  rw [card_range] at b
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n ∈ range N, ‖v n‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) b
    _ = _ := by field_simp

private noncomputable def corr (i j N : ℕ) :=
  avg N (fun n => inner ℝ (u (i+1+n)) (u (j+1+n)))

private lemma expansion (H N : ℕ) :
    (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖avg H (fun i => u (i+1+n))‖^2 =
    (H : ℝ)⁻¹ ^ 2 * ∑ i ∈ range H, ∑ j ∈ range H, corr u i j N := by
  simp only [← real_inner_self_eq_norm_sq, avg, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, corr, smul_eq_mul, ← mul_sum]
  rw [sum_comm (s := range N)]
  simp_rw [sum_comm (s := range N) (t := range H)]
  rw [sum_comm (s := range H) (t := range H)]
  ring

private lemma offDiag (hb : ∀ n, ‖u n‖ ≤ B)
    (hc : ∀ d : ℕ, 0 < d → Tendsto (fun N => avg N
      (fun n => inner ℝ (u (n+d)) (u n))) atTop (𝓝 0))
    (i j : ℕ) (hij : i ≠ j) : Tendsto (corr u i j) atTop (𝓝 0) := by
  have aux (a b : ℕ) (h : b < a) : Tendsto (corr u a b) atTop (𝓝 0) := by
    have e := shiftedZero (fun n => inner ℝ (u (n+(a-b))) (u n)) (B := B*B)
      (by
        intro n
        apply (norm_inner_le_norm _ _).trans
        exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb 0)))
      (hc _ (by omega)) (b+1)
    simp only [show ∀ n, b+1+n+(a-b) = a+1+n from fun n => by omega] at e
    exact e
  rcases lt_or_gt_of_ne hij with h|h
  · unfold corr
    simp_rw [real_inner_comm (u (j+1+_))]
    exact aux j i h
  exact aux i j h

private lemma realLimit (hb : ∀ n, ‖u n‖ ≤ B)
    (hc : ∀ d : ℕ, 0 < d → Tendsto (fun N => avg N
      (fun n => inner ℝ (u (n+d)) (u n))) atTop (𝓝 0)) :
    Tendsto (fun N => avg N u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨H,hH,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (B^2)).eventually
      (gt_mem_nhds (show (0 : ℝ) < (ε/2)^2 by positivity)))).exists
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  let c (i j N : ℕ) := if i = j then B^2 else corr u i j N
  let l (i j : ℕ) := if i = j then B^2 else 0
  have cl (i j : ℕ) : Tendsto (c i j) atTop (𝓝 (l i j)) := by
    by_cases h : i = j
    · simp [c, l, h]
    simpa [c, l, h] using offDiag u hb hc i j h
  have lim : Tendsto (fun N => (H : ℝ)⁻¹ ^ 2 *
      ∑ i ∈ range H, ∑ j ∈ range H, c i j N) atTop (𝓝 (B^2/H)) := by
    have e : (H : ℝ)⁻¹ ^ 2 * (∑ i ∈ range H, ∑ j ∈ range H, l i j) = B^2/H := by
      simp +contextual [l]
      field_simp
    rw [← e]
    exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => cl i j)
  filter_upwards [eventually_gt_atTop (0 : ℕ), lim.eventually (gt_mem_nhds hs),
    (tendsto_const_div_atTop_nhds_zero_nat (2*H*B)).eventually
      (gt_mem_nhds (half_pos he))] with N hn small edge
  let v (n : ℕ) := avg H (fun i => u (i+1+n))
  have diag (i j : ℕ) : corr u i j N ≤ c i j N := by
    unfold c
    split
    · rename_i h
      subst j
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs]
      apply bound hn
      intro n _
      rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _
    exact le_rfl
  have sq : ‖avg N v‖^2 < (ε/2)^2 := by
    apply lt_of_le_of_lt (schwarz v hn)
    unfold v
    rw [expansion]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      sum_le_sum fun j _ => diag i j) (sq_nonneg _)) small
  have err : ‖avg N v - avg N u‖ < ε/2 := lt_of_le_of_lt (windows u hb hH N) edge
  rw [dist_zero_right]
  nlinarith [norm_sub_norm_le (avg N u) (avg N v), norm_sub_rev (avg N u) (avg N v),
    norm_nonneg (avg N v)]

end RealSpace

/-- ana.ergodic.van-der-corput.proof. Index zero denotes the first vector. -/
theorem vanDerCorput {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    (u : ℕ → E) (hb : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B)
    (hc : ∀ d : ℕ, 0 < d → Tendsto (fun N : ℕ => (N : ℝ)⁻¹ •
      ∑ n ∈ range N, inner 𝕜 (u (n+d)) (u n)) atTop (𝓝 0)) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 E
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ range N, u n) atTop (𝓝 0) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  obtain ⟨B,h⟩ := hb
  apply realLimit u h
  intro d hd
  have e := (RCLike.continuous_re.tendsto _).comp (hc d hd)
  simpa [Function.comp_def, avg, real_inner_eq_re_inner 𝕜, RCLike.smul_re] using e

end Arche.Lessons.Ergodic.VanDerCorput
