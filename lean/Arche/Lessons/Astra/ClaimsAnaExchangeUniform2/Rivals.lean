import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Rivals

open Filter Set
open scoped Topology

variable {S : Type*}

/-- The second table's infinitely many good indices at each tolerance. -/
def Often (F : ℕ → S → ℝ) (f : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {n : ℕ | ∀ x, |F n x - f x| < ε}.Infinite

/-- At stage n choose an index beyond the previous one with error below 1/(n+1). -/
private theorem subsequence (F : ℕ → S → ℝ) (f : S → ℝ) (h : Often F f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (F ∘ φ) f atTop := by
  have pick (n t : ℕ) : ∃ k, (∀ x, |F k x - f x| < 1 / ((n : ℝ)+1)) ∧ t < k :=
    (h (1 / ((n : ℝ)+1)) (by positivity)).exists_gt t
  choose k good later using pick
  let φ : ℕ → ℕ := Nat.rec (k 0 0) (fun n v => k (n+1) v)
  have bound (n : ℕ) (x : S) : |F (φ n) x - f x| < 1 / ((n : ℝ)+1) := by
    cases n with
    | zero => exact good 0 0 x
    | succ m => exact good (m+1) (φ m) x
  refine ⟨φ, strictMono_nat_of_lt_succ (fun n => later (n+1) (φ n)), ?_⟩
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
    with n hn x
  rw [dist_comm, Real.dist_eq]
  exact (bound n x).trans hn

/-- Even indices are exact, but at every odd index the error is one. -/
private theorem alternating (T : Type*) :
    let F : ℕ → T → ℝ := fun n _ => if Even n then 0 else 1
    Often F (fun _ => 0) ∧ ∀ x, ¬ Tendsto (F · x) atTop (𝓝 0) := by
  dsimp only
  constructor
  · intro ε hε
    refine Set.infinite_iff_exists_gt.mpr fun n => ⟨2*(n+1),?_,by omega⟩
    intro x
    simpa [even_two_mul] using hε
  · intro x hx
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.eventually (gt_mem_nhds zero_lt_one))
    have h := hN (2*N+1) (by omega)
    simp at h

/-- A uniformly Cauchy family has a unique uniform limit by completeness at
each argument. Conversely, any uniformly convergent family is uniformly Cauchy. -/
private theorem cauchy (F : ℕ → S → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x, |F n x - F m x| < ε) ↔
      ∃! f, TendstoUniformly F f atTop := by
  have eq : UniformCauchySeqOn F atTop univ ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x, |F n x - F m x| < ε := by
    simp [Metric.uniformCauchySeqOn_iff, Real.dist_eq]
  rw [← eq]
  constructor
  · intro hc
    choose f hf using fun x => cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ x))
    refine ⟨f,tendstoUniformlyOn_univ.mp
      (hc.tendstoUniformlyOn_of_tendsto (fun x _ => hf x)),?_⟩
    exact fun g hg => funext fun x => tendsto_nhds_unique (hg.tendsto_at x) (hf x)
  · rintro ⟨f,hf,-⟩
    exact (tendstoUniformlyOn_univ.mpr hf).uniformCauchySeqOn

private theorem bounded (s : Set ℝ) (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x/n) (fun _ => 0) atTop s := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hs
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat R).eventually (gt_mem_nhds hε)]
    with n hn x hx
  rw [Real.dist_eq, zero_sub, abs_neg, abs_div, Nat.abs_cast]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hR x hx : |x| ≤ R) (by positivity)) hn

/-- All the changes of quantifiers in the second table. For x/n the local
conclusion holds on every bounded subset, and the last part only needs closed
bounded intervals. -/
theorem certificate (S : Type*) :
    (∀ (F : ℕ → S → ℝ) (f : S → ℝ) (N : ℕ),
      (∀ ε : ℝ, 0 < ε → ∀ x, ∀ n ≥ N, |F n x - f x| < ε) → ∀ n ≥ N, F n = f) ∧
    (∀ (F : ℕ → S → ℝ) (f : S → ℝ), Often F f →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (F ∘ φ) f atTop) ∧
    (Nonempty S →
      let F : ℕ → S → ℝ := fun n _ => if Even n then 0 else 1
      Often F (fun _ => 0) ∧ (∀ x, ¬ Tendsto (F · x) atTop (𝓝 0)) ∧
      ¬ TendstoUniformly F (fun _ => 0) atTop) ∧
    (∀ F : ℕ → S → ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x, |F n x - F m x| < ε) ↔
        ∃! f, TendstoUniformly F f atTop) ∧
    (∀ s : Set ℝ, Bornology.IsBounded s →
      TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x/n) (fun _ => 0) atTop s) ∧
    (¬ TendstoUniformly (fun (n : ℕ) (x : ℝ) => x/n) (fun _ => 0) atTop) ∧
    (∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, Continuous (F n)) →
      (∀ a b, TendstoUniformlyOn F f atTop (Icc a b)) → Continuous f) := by
  refine ⟨?_,subsequence,?_,cauchy,bounded,?_,?_⟩
  · intro F f N h n hn
    funext x
    by_contra ne
    have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
    exact lt_irrefl _ (h _ pos x n hn)
  · rintro ⟨x⟩
    obtain ⟨ho,hn⟩ := alternating S
    exact ⟨ho,hn,fun hu => hn x (hu.tendsto_at x)⟩
  · intro h
    obtain ⟨n,hn,hpos⟩ := ((Metric.tendstoUniformly_iff.mp h 1 one_pos).and
      (eventually_gt_atTop 0)).exists
    have ne : (n : ℝ) ≠ 0 := by positivity
    simpa [Real.dist_eq,div_self ne] using hn n
  · intro F f hc hl
    have h : TendstoLocallyUniformly F f atTop := by
      intro u hu x
      exact ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),hl _ _ u hu⟩
    exact h.continuous (Frequently.of_forall hc)

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Rivals
