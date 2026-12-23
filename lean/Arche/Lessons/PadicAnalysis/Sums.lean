import Arche.Lessons.PadicAnalysis.Shared

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Sums
open Shared

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- For each `ε > 0` only finitely many terms of the double series are larger than `ε`. -/
def FewLarge (x : ℕ → ℕ → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → {q : ℕ × ℕ | ε < ‖x q.1 q.2‖}.Finite

omit [IsUltrametricDist K] in
theorem FewLarge.swap {x : ℕ → ℕ → K} (h : FewLarge x) : FewLarge fun n m => x m n := by
  intro ε he
  exact ((h ε he).image Prod.swap).subset fun q hq => ⟨q.swap, hq, rfl⟩

omit [IsUltrametricDist K] in
/-- In each row the terms tend to zero. -/
lemma row_tendsto {x : ℕ → ℕ → K} (h : FewLarge x) (m : ℕ) : Tendsto (x m) atTop (𝓝 0) := by
  rw [← Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
  intro ε he
  refine ((h (ε/2) (half_pos he)).image Prod.snd).subset fun n hn => ⟨(m,n), ?_, rfl⟩
  have : ε ≤ ‖x m n‖ := by simpa using hn
  exact (half_lt_self he).trans_le this

/-- Step 1 for the rows: if `r m` is the sum of the row `m`, then `r m` tends to zero. -/
lemma rows_tendsto {x : ℕ → ℕ → K} (h : FewLarge x) {r : ℕ → K} (hr : ∀ m, Sums (x m) (r m)) :
    Tendsto r atTop (𝓝 0) := by
  rw [← Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
  intro ε he
  refine ((h (ε/2) (half_pos he)).image Prod.fst).subset fun m hm => ?_
  -- a row without a pair of `E` has a sum of size at most `ε/2`
  by_contra none
  apply hm
  have : ‖r m‖ ≤ ε/2 := (hr m).norm_le fun n => by
    by_contra! big
    exact none ⟨(m,n), big, rfl⟩
  simpa using this.trans_lt (half_lt_self he)

/-- Step 1 for the rows: up to `ε` the sum of the rows is the sum of the large terms. -/
lemma rows_close {x : ℕ → ℕ → K} {r : ℕ → K} {s : K} (hr : ∀ m, Sums (x m) (r m))
    (hs : Sums r s) {ε : ℝ} (he : 0 < ε) (N : ℕ)
    (hN : ∀ m n, ε < ‖x m n‖ → m < N ∧ n < N) :
    ‖s - ∑ m ∈ range N, ∑ n ∈ range N, if ε < ‖x m n‖ then x m n else 0‖ ≤ ε := by
  refine (hs.sub (sums_finite (x := fun m => ∑ n ∈ range N, if ε < ‖x m n‖ then x m n else 0) N
    fun m hm => sum_eq_zero fun n _ => ite_eq_right fun a => (hN m n a).1.not_ge hm)).norm_le fun m => ?_
  refine ((hr m).sub (sums_finite (x := fun n => if ε < ‖x m n‖ then x m n else 0) N
    fun n hn => ite_eq_right fun a => (hN m n a).2.not_ge hn)).norm_le fun n => ?_
  split_ifs with a
  · simpa using he.le
  · simpa using not_lt.mp a

/-- Step 1, part (b): the rows, the columns and both outer series converge,
and the two sums agree. -/
theorem double [CompleteSpace K] (x : ℕ → ℕ → K) (h : FewLarge x) :
    ∃ (r c : ℕ → K) (s : K), (∀ m, Sums (fun n => x m n) (r m)) ∧
      (∀ n, Sums (fun m => x m n) (c n)) ∧ Sums r s ∧ Sums c s := by
  choose r hr using fun m => converges (row_tendsto h m)
  choose c hc using fun n => converges (row_tendsto h.swap n)
  obtain ⟨s, hs⟩ := converges (rows_tendsto h hr)
  obtain ⟨t, ht⟩ := converges (rows_tendsto h.swap hc)
  have close (ε : ℝ) (he : 0 < ε) : ‖s - t‖ ≤ ε := by
    obtain ⟨M, hM⟩ := ((h ε he).image Prod.fst).bddAbove
    obtain ⟨N, hN⟩ := ((h ε he).image Prod.snd).bddAbove
    have bound (m n : ℕ) (a : ε < ‖x m n‖) : m < M+N+1 ∧ n < M+N+1 := by
      have := hM ⟨(m,n), a, rfl⟩
      have := hN ⟨(m,n), a, rfl⟩
      dsimp at *
      omega
    have a := rows_close hr hs he _ bound
    have b := rows_close hc ht he _ fun n m g => (bound m n g).symm
    rw [sum_comm] at b
    rw [← sub_sub_sub_cancel_right s t]
    exact norm_sub_le a b
  have : s = t := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact le_of_forall_pos_le_add fun ε he => by simpa using close ε he
  exact ⟨r, c, s, hr, hc, hs, this ▸ ht⟩

/-- Step 2, part (a), from part (b): any order gives the same sum. -/
theorem rearrange [CompleteSpace K] (x : ℕ → K) (h : Tendsto x atTop (𝓝 0)) (π : ℕ → ℕ)
    (hπ : π.Bijective) : ∃ s, Sums x s ∧ Sums (fun n => x (π n)) s := by
  have few : FewLarge fun m n => if n = π m then x n else 0 := by
    intro ε he
    have fin : {n | ε < ‖x n‖}.Finite := by
      rw [← Nat.cofinite_eq_atTop, Metric.tendsto_nhds] at h
      exact (h ε he).subset fun n hn => by simpa using (le_of_lt hn : ε ≤ ‖x n‖)
    refine Set.Finite.of_finite_image (f := Prod.snd) (fin.subset ?_) ?_
    · rintro _ ⟨⟨m,n⟩, hq, rfl⟩
      by_cases e : n = π m
      · simpa [e] using hq
      · simp [e, he.not_gt] at hq
    · rintro ⟨m,n⟩ hq ⟨m',n'⟩ hq' (rfl : n = n')
      have e : n = π m := by by_contra e; simp [e, he.not_gt] at hq
      have e' : n = π m' := by by_contra e; simp [e, he.not_gt] at hq'
      rw [hπ.1 (e.symm.trans e')]
  obtain ⟨r, c, s, hr, hc, hs, ht⟩ := double _ few
  refine ⟨s, ht.congr fun n => ?_, hs.congr fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := hπ.2 n
    apply (hc _).unique
    have := sums_finite (x := fun k => if π m = π k then x (π m) else 0) (m+1)
      fun k hk => ite_eq_right fun e => by have := hπ.1 e; omega
    simpa [hπ.1.eq_iff] using this
  · apply (hr m).unique
    have := sums_finite (x := fun n => if n = π m then x n else 0) (π m + 1)
      fun n hn => ite_eq_right (by omega)
    simpa using this

/-- nt.padic-analysis.sums.proof. A series is always summed in the given order. In (b) the inner
series and both outer series converge, and the two sums agree. -/
theorem sums [CompleteSpace K] :
    (∀ x : ℕ → K, Tendsto x atTop (𝓝 0) → ∀ π : ℕ → ℕ, π.Bijective →
      ∃ s, Sums x s ∧ Sums (fun n => x (π n)) s) ∧
    (∀ x : ℕ → ℕ → K, (∀ ε : ℝ, 0 < ε → {q : ℕ × ℕ | ε < ‖x q.1 q.2‖}.Finite) →
      ∃ (r c : ℕ → K) (s : K), (∀ m, Sums (fun n => x m n) (r m)) ∧
        (∀ n, Sums (fun m => x m n) (c n)) ∧ Sums r s ∧ Sums c s) :=
  ⟨rearrange, double⟩

omit [IsUltrametricDist K] in
/-- A double series supported on `m ≤ n` has few large terms if the terms with the second index `n`
are bounded by a sequence that tends to zero. -/
theorem fewLarge {x : ℕ → ℕ → K} {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ m n, ‖x m n‖ ≤ B n) (z : ∀ m n, n < m → x m n = 0) : FewLarge x := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds he))
  refine ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset ?_
  rintro ⟨m,n⟩ (hq : ε < ‖x m n‖)
  have a : n < N := by
    by_contra! a
    exact (hq.trans_le (h m n)).not_gt (hN n a)
  have b : m ≤ n := by
    by_contra! b
    rw [z m n b, norm_zero] at hq
    exact hq.not_gt he
  exact ⟨b.trans_lt a, a⟩

end Arche.Lessons.PadicAnalysis.Sums
