import Arche.Lessons.PadicAnalysis.Sums

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Strassmann
open Shared Sums

variable {K : Type*} [NormedField K]

/-- `N` is the largest index at which `‖a n‖` takes its maximum, and this maximum is not zero. -/
def Last (a : ℕ → K) (N : ℕ) : Prop :=
  a N ≠ 0 ∧ (∀ n, ‖a n‖ ≤ ‖a N‖) ∧ ∀ n, N < n → ‖a n‖ < ‖a N‖

/-- The zeros of `∑ a n * x ^ n` in the closed unit ball. -/
def zeros (a : ℕ → K) : Set K := {x | ‖x‖ ≤ 1 ∧ Sums (fun n => a n * x^n) 0}

/-- If the coefficients tend to zero and are not all zero, the index `N` exists, and it is unique. -/
theorem exists_last (a : ℕ → K) (ha : Tendsto a atTop (𝓝 0)) (nz : ∃ n, a n ≠ 0) :
    ∃! N, Last a N := by
  obtain ⟨k, hk⟩ := nz
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ha _ (norm_pos_iff.mpr hk)
  simp only [dist_zero_right] at hM
  have kM : k < M := by
    by_contra! h
    exact lt_irrefl _ (hM k h)
  obtain ⟨m, hm, top⟩ := exists_max_image (range M) (fun n => ‖a n‖) ⟨k, mem_range.mpr kM⟩
  have all (n : ℕ) : ‖a n‖ ≤ ‖a m‖ := by
    by_cases h : n < M
    · exact top n (mem_range.mpr h)
    · exact (hM n (not_lt.mp h)).le.trans (top k (mem_range.mpr kM))
  let S := (range M).filter fun n => ‖a n‖ = ‖a m‖
  have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  have mem := (mem_filter.mp (S.max'_mem hS)).2
  refine ⟨S.max' hS, ⟨?_, fun n => mem ▸ all n, fun n hn => ?_⟩, ?_⟩
  · rw [← norm_pos_iff, mem]
    exact (norm_pos_iff.mpr hk).trans_le (all k)
  · rw [mem]
    refine (all n).lt_of_ne fun e => ?_
    have : n < M := by
      by_contra! h
      exact ((hM n h).trans_le (all k)).ne e
    exact (S.le_max' n (mem_filter.mpr ⟨mem_range.mpr this, e⟩)).not_gt hn
  · rintro L ⟨-, l1, l2⟩
    rcases lt_trichotomy L (S.max' hS) with h | h | h
    · exact absurd (l2 _ h) (mem ▸ (all L)).not_gt
    · exact h
    · have : ‖a L‖ = ‖a m‖ := (all L).antisymm (l1 m)
      have lt : L < M := by
        by_contra! h
        exact ((hM L h).trans_le (all k)).ne this
      exact absurd (S.le_max' L (mem_filter.mpr ⟨mem_range.mpr lt, this⟩)) h.not_ge

lemma term_le {a : ℕ → K} {x : K} (hx : ‖x‖ ≤ 1) (n m : ℕ) : ‖a n * x^m‖ ≤ ‖a n‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

lemma term_tendsto {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {x : K} (hx : ‖x‖ ≤ 1) :
    Tendsto (fun n => a n * x^n) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => term_le hx n n) (tendsto_zero_iff_norm_tendsto_zero.mp ha)

variable [IsUltrametricDist K] [CompleteSpace K]

/-- Division by `x - α`. The coefficients are `b j = ∑_{n>j} a n * α ^ (n-1-j)`, and
`f(x) - f(α) = (x - α) * ∑ b j * x ^ j` by the theorem on double series. -/
theorem divide {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {α : K} (hα : ‖α‖ ≤ 1) :
    ∃ b : ℕ → K, Tendsto b atTop (𝓝 0) ∧
      (∀ j, Sums (fun n => if j < n then a n * α^(n-1-j) else 0) (b j)) ∧
      ∀ x u v, ‖x‖ ≤ 1 → Sums (fun n => a n * x^n) u → Sums (fun n => a n * α^n) v →
        ∃ g, Sums (fun j => b j * x^j) g ∧
          Sums (fun n => ∑ j ∈ range n, a n * α^(n-1-j) * x^j) g ∧ u - v = (x - α) * g := by
  have few (x : K) (hx : ‖x‖ ≤ 1) :
      FewLarge fun j n => if j < n then a n * α^(n-1-j) * x^j else 0 := by
    apply fewLarge (tendsto_zero_iff_norm_tendsto_zero.mp ha)
    · intro j n
      split_ifs
      · exact (term_le (a := fun _ => a n * α^(n-1-j)) hx 0 j).trans (term_le hα n _)
      · simp
    · intro j n h
      rw [ite_eq_right (by omega)]
  have one := few 1 norm_one.le
  simp only [one_pow, mul_one] at one
  choose b hb using fun j => converges (row_tendsto one j)
  refine ⟨b, rows_tendsto one hb, hb, fun x u v hx hu hv => ?_⟩
  obtain ⟨r, c, g, hr, hc, hs, ht⟩ := double _ (few x hx)
  have er (j : ℕ) : r j = b j * x^j := (hr j).unique
    (((hb j).mul_right (x^j)).congr fun n => by split_ifs <;> simp)
  have eb (n : ℕ) : c n = ∑ j ∈ range n, a n * α^(n-1-j) * x^j := by
    rw [(hc n).unique (sums_finite n fun j hj => ite_eq_right (by omega))]
    exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  have ec (n : ℕ) : (x - α) * c n = a n * x^n - a n * α^n := by
    rw [eb, ← mul_sub, ← geom_sum₂_mul, mul_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  exact ⟨g, hs.congr er, ht.congr eb, ((hu.sub hv).unique ((ht.mul_left (x - α)).congr ec))⟩

omit [CompleteSpace K] in
/-- Step 1. For `N = 0` there is no zero. -/
theorem no_zero {a : ℕ → K} (h : Last a 0) {x l : K} (hx : ‖x‖ ≤ 1)
    (hl : Sums (fun n => a n * x^n) l) : l ≠ 0 := by
  have := hl.norm_eq 0 fun n hn => by
    simpa using (term_le hx n n).trans_lt (h.2.2 n (Nat.pos_of_ne_zero hn))
  rw [← norm_pos_iff, this]
  simpa using h.1

omit [CompleteSpace K] in
/-- Step 2, the coefficients. The quotient by `x - α` belongs to `N` if the series belongs
to `N + 1`. -/
theorem quotient_last {a b : ℕ → K} {N : ℕ} (h : Last a (N+1)) {α : K} (hα : ‖α‖ ≤ 1)
    (hb : ∀ j, Sums (fun n => if j < n then a n * α^(n-1-j) else 0) (b j)) : Last b N := by
  have pos := norm_pos_iff.mpr h.1
  have top : ‖b N‖ = ‖a (N+1)‖ := by
    have := (hb N).norm_eq (N+1) fun n hn => by
      split_ifs with c d d
      · simpa using (term_le hα n _).trans_lt (h.2.2 n (by omega))
      · omega
      · simpa using h.1
      · omega
    simpa using this
  refine ⟨norm_pos_iff.mp (top ▸ pos), fun j => ?_, fun j hj => ?_⟩
  · rw [top]
    refine (hb j).norm_le fun n => ?_
    split_ifs
    · exact (term_le hα n _).trans (h.2.1 n)
    · simp
  · rw [top]
    refine (hb j).norm_lt fun n => ?_
    split_ifs
    · exact (term_le hα n _).trans_lt (h.2.2 n (by omega))
    · simpa using h.1

/-- Step 2, the induction. -/
theorem encard_le (N : ℕ) (a : ℕ → K) (ha : Tendsto a atTop (𝓝 0)) (h : Last a N) :
    (zeros a).encard ≤ N := by
  induction N generalizing a with
  | zero =>
    have : zeros a = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => no_zero h hx.1 hx.2 rfl
    simp [this]
  | succ N ih =>
    rcases (zeros a).eq_empty_or_nonempty with e | ⟨α, hα, zero⟩
    · simp [e]
    obtain ⟨b, tb, hb, div⟩ := divide ha hα
    have sub : zeros a ⊆ insert α (zeros b) := by
      rintro x ⟨hx, hz⟩
      obtain ⟨g, hg, -, e⟩ := div x 0 0 hx hz zero
      rw [sub_zero, eq_comm, mul_eq_zero, sub_eq_zero] at e
      rcases e with e | rfl
      · exact Or.inl e
      · exact Or.inr ⟨hx, hg⟩
    calc (zeros a).encard ≤ (insert α (zeros b)).encard := Set.encard_le_encard sub
      _ ≤ (zeros b).encard + 1 := Set.encard_insert_le _ _
      _ ≤ ↑(N+1) := by
        push_cast
        gcongr
        exact ih b tb (quotient_last h hα hb)

/-- The largest index `N` of the largest coefficient exists,
the series converges on the closed unit ball, and it has at most `N` zeros there. -/
theorem at_most (a : ℕ → K) (ha : Tendsto a atTop (𝓝 0)) (nz : ∃ n, a n ≠ 0) :
    (∀ x : K, ‖x‖ ≤ 1 → ∃ l, Sums (fun n => a n * x^n) l) ∧
    ∃ N, Last a N ∧ (∀ M, Last a M → M = N) ∧ (zeros a).Finite ∧ (zeros a).ncard ≤ N := by
  refine ⟨fun x hx => converges (term_tendsto ha hx), ?_⟩
  obtain ⟨N, hN, uniq⟩ := exists_last a ha nz
  have le := encard_le N a ha hN
  have fin : (zeros a).Finite := Set.finite_of_encard_le_coe le
  refine ⟨N, hN, uniq, fin, ?_⟩
  rwa [← fin.cast_ncard_eq, Nat.cast_le] at le

/-- Two series that agree at infinitely many
points of the closed unit ball have the same coefficients. -/
theorem same_coefficients (a b : ℕ → K) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (h : {x : K | ‖x‖ ≤ 1 ∧ ∃ l, Sums (fun n => a n * x^n) l ∧ Sums (fun n => b n * x^n) l}.Infinite) :
    a = b := by
  by_contra ne
  obtain ⟨n, hn⟩ := Function.ne_iff.mp ne
  obtain ⟨-, N, -, -, fin, -⟩ := at_most (fun n => a n - b n) (by simpa using ha.sub hb)
    ⟨n, sub_ne_zero.mpr hn⟩
  refine h (fin.subset ?_)
  rintro x ⟨hx, l, h1, h2⟩
  exact ⟨hx, (sub_self l ▸ h1.sub h2).congr fun n => (sub_mul _ _ _).symm⟩

/-- nt.padic-analysis.strassmann.proof: the bound for the number of zeros, and the uniqueness of the
coefficients. `Last a N` says that `N` is the largest index of a largest coefficient. -/
theorem strassmann (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    (∀ a : ℕ → K, Tendsto a atTop (𝓝 0) → (∃ n, a n ≠ 0) →
      (∀ x : K, ‖x‖ ≤ 1 → ∃ l, Sums (fun n => a n * x^n) l) ∧
      ∃ N, Last a N ∧ (∀ M, Last a M → M = N) ∧ (zeros a).Finite ∧ (zeros a).ncard ≤ N) ∧
    (∀ a b : ℕ → K, Tendsto a atTop (𝓝 0) → Tendsto b atTop (𝓝 0) →
      {x : K | ‖x‖ ≤ 1 ∧ ∃ l, Sums (fun n => a n * x^n) l ∧ Sums (fun n => b n * x^n) l}.Infinite →
      a = b) :=
  ⟨at_most, same_coefficients⟩

end Arche.Lessons.PadicAnalysis.Strassmann
