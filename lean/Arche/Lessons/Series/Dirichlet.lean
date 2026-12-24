import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Series.Dirichlet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def prefixSum {F : Type} [AddCommMonoid F] (u : ℕ → F) (n : ℕ) := ∑ i ∈ range n, u i

lemma step {F : Type} [AddCommMonoid F] (u : ℕ → F) (n : ℕ) :
    prefixSum u (n+1) = prefixSum u n + u n := sum_range_succ _ _

def diff (b : ℕ → ℝ) (a : ℕ → E) (i : ℕ) := (b i - b (i+1)) • prefixSum a (i+1)

omit [CompleteSpace E] in
private lemma byParts (b : ℕ → ℝ) (a : ℕ → E) (n : ℕ) :
    prefixSum (fun i => b i • a i) (n+1) =
      b n • prefixSum a (n+1) + prefixSum (diff b a) n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have e : a (n+1) = prefixSum a (n+2) - prefixSum a (n+1) := by
      rw [step a (n+1), add_sub_cancel_left]
    rw [step _ (n+1), ih, e, step (diff b a) n]
    unfold diff
    module

-- Apply the block criterion both to the norms and to the vector series.
private lemma compareBlocks {F : Type} [NormedAddCommGroup F] [CompleteSpace F]
    (u : ℕ → F) (v : ℕ → ℝ) (hv : Summable v) (h : ∀ i, ‖u i‖ ≤ v i) :
    ∃ L, Tendsto (prefixSum u) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε he
  obtain ⟨m,hm⟩ := Metric.cauchySeq_iff'.1 hv.hasSum.tendsto_sum_nat.cauchySeq ε he
  refine ⟨m, fun n hn => ?_⟩
  have small := hm n hn
  rw [Real.dist_eq, ← sum_range_add_sum_Ico v hn, add_sub_cancel_left] at small
  unfold prefixSum
  rw [dist_eq_norm, ← sum_range_add_sum_Ico u hn, add_sub_cancel_left]
  exact lt_of_le_of_lt ((norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    h i).trans (le_abs_self _))) small

private lemma test (b : ℕ → ℝ) (hd : Antitone b) (hz : Tendsto b atTop (𝓝 0))
    (a : ℕ → E) (M : ℝ) (ha : ∀ n, ‖prefixSum a (n+1)‖ ≤ M) :
    ∃ L, Tendsto (prefixSum (fun i => b i • a i)) atTop (𝓝 L) := by
  have pos (i : ℕ) : 0 ≤ b i := le_of_tendsto hz
    ((eventually_ge_atTop i).mono fun _ h => hd h)
  have tail : Tendsto (fun n => b n • prefixSum a (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => b n * M)
    · intro n
      rw [norm_smul, Real.norm_of_nonneg (pos n)]
      exact mul_le_mul_of_nonneg_left (ha n) (pos n)
    · simpa using hz.mul_const M
  have dp (i : ℕ) := sub_nonneg.mpr (hd (Nat.le_succ i))
  have tel : HasSum (fun i => b i - b (i+1)) (b 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg dp _).2
    have e (n : ℕ) : ∑ i ∈ range n, (b i - b (i+1)) = b 0 - b n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := b 0) (f := atTop)).sub hz
  have bound (i : ℕ) : ‖diff b a i‖ ≤ (b i - b (i+1))*M := by
    rw [diff, norm_smul, Real.norm_of_nonneg (dp i)]
    exact mul_le_mul_of_nonneg_left (ha i) (dp i)
  have major := tel.summable.mul_right M
  have absolute : Summable (fun i => ‖diff b a i‖) := by
    obtain ⟨l,hl⟩ := compareBlocks (fun i => ‖diff b a i‖) _ major (by simpa using bound)
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun i => norm_nonneg (diff b a i)) l).2 hl).summable
  obtain ⟨l,hl⟩ := compareBlocks (diff b a) _ absolute (fun _ => le_rfl)
  refine ⟨l, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  simp_rw [byParts]
  simpa using tail.add hl

def alt (b : ℕ → ℝ) (i : ℕ) := (-1:ℝ)^i * b i

private lemma alternating (b : ℕ → ℝ) (hd : Antitone b) (hz : Tendsto b atTop (𝓝 0)) :
    ∃ S, Tendsto (prefixSum (alt b)) atTop (𝓝 S) ∧
      ∀ n, |S - prefixSum (alt b) n| ≤ b n := by
  let a := fun i : ℕ => (-1:ℝ)^i
  have pair (n : ℕ) : prefixSum a (n+2) = prefixSum a n := by
    rw [step _ (n+1), step _ n]
    unfold a
    rw [pow_succ]
    ring
  have values (n : ℕ) : prefixSum a n = 0 ∨ prefixSum a n = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [prefixSum]
    | one => simp [prefixSum, a]
    | more n h _ => rw [pair]; exact h
  obtain ⟨S,hS⟩ := test b hd hz a 1 (by
    intro n
    rcases values (n+1) with h | h <;> simp [h])
  have ht : Tendsto (prefixSum (alt b)) atTop (𝓝 S) := by
    have eq : alt b = fun i => b i • a i := by
      funext i
      simp [alt, a, mul_comm]
    rw [eq]
    exact hS
  refine ⟨S, ht, fun n => ?_⟩
  have grouped (m k : ℕ) :
      0 ≤ (-1:ℝ)^m * (prefixSum (alt b) (m+2*k) - prefixSum (alt b) m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m+2*(k+1) = m+2*k+1+1 by omega, step _ (m+2*k+1), step _ (m+2*k)]
      have sign : (-1:ℝ)^(m+2*k) = (-1:ℝ)^m := by rw [pow_add, pow_mul]; norm_num
      have sq : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp only [alt, pow_succ (-1:ℝ) (m+2*k), sign] at *
      linear_combination ih + (hd (Nat.le_succ (m+2*k))) +
        (b (m+2*k+1) - b (m+2*k)) * sq
  have lower (m : ℕ) : 0 ≤ (-1:ℝ)^m * (S - prefixSum (alt b) m) := by
    have cofinal : Tendsto (fun k : ℕ => m+2*k) atTop atTop :=
      tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => by omega) tendsto_id
    exact ge_of_tendsto (((ht.comp cofinal).sub_const _).const_mul _) (Eventually.of_forall (grouped m))
  have lo := lower n
  have hi := lower (n+1)
  rw [step, alt, pow_succ] at hi
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] at lo hi <;>
    apply abs_le.mpr <;> constructor <;> linarith

/-- ana.series.dirichlet-test.proof. Index zero corresponds to the first term. -/
theorem dirichlet (b : ℕ → ℝ) (hd : Antitone b) (hz : Tendsto b atTop (𝓝 0)) :
    (∀ (a : ℕ → E) (M : ℝ), (∀ n, ‖prefixSum a (n+1)‖ ≤ M) →
      ∃ L, Tendsto (prefixSum (fun i => b i • a i)) atTop (𝓝 L)) ∧
    ∃ S, Tendsto (prefixSum (alt b)) atTop (𝓝 S) ∧
      ∀ n, |S - prefixSum (alt b) n| ≤ b n :=
  ⟨test b hd hz, alternating b hd hz⟩

end Arche.Lessons.Series.Dirichlet
