import Arche.Lessons.First.W5Exchange.Shared
import Mathlib.Data.Nat.Pairing

/-!
# Adding a table by rows or by columns

Certificate for `ana.exchange.double-sum.proof`. Rows and columns are numbered from `0`. The table is
a map `b` on `ℕ × ℕ`; `double_sum` states the result for `a j k`, and `double_sum_pairs` for `b`.
Steps 1 and 2 use only the finite sets of indices. Step 1 is written for any index type, and Step 2 for any
two enumerations of an index type.
-/

namespace Arche.Lessons.First.W5Exchange.DoubleSum

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange.Shared

variable {V : Type*} [NormedAddCommGroup V]

section Index

variable {ι : Type*} {b : ι → V} {M : ℝ}

/-- Step 1. Outside a suitable finite set `F₀` every finite sum of lengths is less than `ε`. Here
`A` is the least upper bound of the finite sums of lengths. -/
theorem rest_small (hM : ∀ F : Finset ι, ∑ p ∈ F, ‖b p‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ : Finset ι, ∀ F : Finset ι, Disjoint F F₀ → ∑ p ∈ F, ‖b p‖ < ε := by
  classical
  set A := sSup (Set.range fun F : Finset ι => ∑ p ∈ F, ‖b p‖) with hA
  have hbdd : BddAbove (Set.range fun F : Finset ι => ∑ p ∈ F, ‖b p‖) :=
    ⟨M, by rintro _ ⟨F, rfl⟩; exact hM F⟩
  obtain ⟨_, ⟨F₀, rfl⟩, hF₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (sub_lt_self A hε)
  refine ⟨F₀, fun F hF => ?_⟩
  have h1 : ∑ p ∈ F ∪ F₀, ‖b p‖ ≤ A := le_csSup hbdd ⟨F ∪ F₀, rfl⟩
  rw [sum_union hF] at h1
  simp only at hF₀
  linarith

/-- A finite sum that contains `F₀` differs from the sum over `F₀` by less than `ε`. -/
theorem near_of_subset {ε : ℝ} {F₀ F : Finset ι}
    (h₀ : ∀ F : Finset ι, Disjoint F F₀ → ∑ p ∈ F, ‖b p‖ < ε) (h : F₀ ⊆ F) :
    ‖∑ p ∈ F, b p - ∑ p ∈ F₀, b p‖ < ε := by
  classical
  rw [← sum_sdiff h, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans_lt (h₀ _ sdiff_disjoint)

/-- The first `n` indices of an enumeration, as a finite set. -/
def first (σ : ℕ ≃ ι) (n : ℕ) : Finset ι := (range n).map σ.toEmbedding

theorem sum_first {W : Type*} [AddCommMonoid W] (σ : ℕ ≃ ι) (g : ι → W) (n : ℕ) :
    ∑ p ∈ first σ n, g p = ∑ i ∈ range n, g (σ i) := by
  simp [first]

/-- For large `n` the first `n` indices of an enumeration contain a given finite set. -/
theorem first_contains (σ : ℕ ≃ ι) (F₀ : Finset ι) : ∀ᶠ n in atTop, F₀ ⊆ first σ n := by
  obtain ⟨N, hN⟩ := (F₀.map σ.symm.toEmbedding).exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  refine mem_map.2 ⟨σ.symm p, mem_range.2 ?_, by simp⟩
  exact (mem_range.1 (hN (mem_map_of_mem _ hp))).trans_le hn

/-- Step 2. Every enumeration gives an absolutely convergent series. -/
theorem enumeration_absolutely (hM : ∀ F : Finset ι, ∑ p ∈ F, ‖b p‖ ≤ M) (σ : ℕ ≃ ι) :
    ConvergesAbsolutely fun i => b (σ i) :=
  absolutely_of_bounded (M := M) fun n => by
    rw [← sum_first σ (fun p => ‖b p‖)]
    exact hM _

/-- Step 2. The sum of an enumeration differs from the sum over `F₀` by at most `ε`. -/
theorem enumeration_near {ε : ℝ} {F₀ : Finset ι}
    (h₀ : ∀ F : Finset ι, Disjoint F F₀ → ∑ p ∈ F, ‖b p‖ < ε) {σ : ℕ ≃ ι} {s : V}
    (hs : ConvergesTo (fun i => b (σ i)) s) : ‖s - ∑ p ∈ F₀, b p‖ ≤ ε := by
  refine le_of_tendsto (hs.sub_const _).norm ?_
  filter_upwards [first_contains σ F₀] with n hn
  rw [← sum_first σ b]
  exact (near_of_subset h₀ hn).le

/-- Step 2. The sums of two enumerations are equal. -/
theorem enumeration_unique (hM : ∀ F : Finset ι, ∑ p ∈ F, ‖b p‖ ≤ M) {σ σ' : ℕ ≃ ι} {s s' : V}
    (hs : ConvergesTo (fun i => b (σ i)) s) (hs' : ConvergesTo (fun i => b (σ' i)) s') :
    s = s' := by
  have key : ∀ ε > 0, ‖s - s'‖ ≤ 2 * ε := fun ε hε => by
    obtain ⟨F₀, h₀⟩ := rest_small hM hε
    calc ‖s - s'‖ = ‖(s - ∑ p ∈ F₀, b p) - (s' - ∑ p ∈ F₀, b p)‖ := by congr 1; abel
      _ ≤ ‖s - ∑ p ∈ F₀, b p‖ + ‖s' - ∑ p ∈ F₀, b p‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith [enumeration_near h₀ hs, enumeration_near h₀ hs']
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  linarith [key (ε / 2) (half_pos hε)]

end Index

variable {b : ℕ × ℕ → V} {M : ℝ}

/-- The sum of `b` over the pairs with `j < J` and `k < K`, row by row. -/
theorem sum_box {W : Type*} [AddCommMonoid W] (g : ℕ × ℕ → W) (J K : ℕ) :
    ∑ p ∈ range J ×ˢ range K, g p = ∑ j ∈ range J, ∑ k ∈ range K, g (j, k) :=
  sum_product _ _ _

/-- For large `J` and all large `K` the box with `j < J` and `k < K` contains `F₀`. -/
theorem box_contains (F₀ : Finset (ℕ × ℕ)) :
    ∃ N, ∀ J ≥ N, ∀ K ≥ N, F₀ ⊆ range J ×ˢ range K := by
  obtain ⟨N₁, h₁⟩ := (F₀.image Prod.fst).exists_nat_subset_range
  obtain ⟨N₂, h₂⟩ := (F₀.image Prod.snd).exists_nat_subset_range
  refine ⟨max N₁ N₂, fun J hJ K hK p hp => mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩⟩
  · exact (mem_range.1 (h₁ (mem_image_of_mem _ hp))).trans_le ((le_max_left _ _).trans hJ)
  · exact (mem_range.1 (h₂ (mem_image_of_mem _ hp))).trans_le ((le_max_right _ _).trans hK)

/-- The table `b` may be added row by row, with the sum `s`: every row converges absolutely, to `r j`
say, the series of the `r j` converges absolutely, and its sum is `s`. -/
def RowsSumTo (b : ℕ × ℕ → V) (s : V) : Prop :=
  ∃ r : ℕ → V, (∀ j, ConvergesAbsolutely (fun k => b (j, k)) ∧
    ConvergesTo (fun k => b (j, k)) (r j)) ∧ ConvergesAbsolutely r ∧ ConvergesTo r s

/-- Step 3. Rows first gives the sum of any enumeration. -/
theorem rows [CompleteSpace V] (hM : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖b p‖ ≤ M)
    {σ : ℕ ≃ ℕ × ℕ} {s : V} (hs : ConvergesTo (fun i => b (σ i)) s) : RowsSumTo b s := by
  -- each row converges absolutely
  have hrow : ∀ j, ConvergesAbsolutely fun k => b (j, k) := fun j =>
    absolutely_of_bounded (M := M) fun K => by
      have := hM ({j} ×ˢ range K)
      rwa [sum_product, sum_singleton] at this
  choose L hL using hrow
  choose r hr using fun j => converges ⟨L j, hL j⟩
  -- let `K → ∞` in the bound for the box
  have hbound : ∀ J, ∑ j ∈ range J, ‖r j‖ ≤ M := fun J => by
    have h1 : ∑ j ∈ range J, L j ≤ M :=
      le_of_tendsto' (tendsto_finsetSum (range J) fun j _ => hL j) fun K => by
        rw [← sum_box fun p => ‖b p‖]
        exact hM _
    exact (sum_le_sum fun j _ => norm_sum_le_sum (hr j) (hL j)).trans h1
  refine ⟨r, fun j => ⟨⟨L j, hL j⟩, hr j⟩, absolutely_of_bounded hbound, ?_⟩
  -- the partial sums of the rows come near to `s`
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨F₀, h₀⟩ := rest_small hM (ε := ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := box_contains F₀
  refine ⟨N, fun J hJ => ?_⟩
  have h1 : ‖∑ j ∈ range J, r j - ∑ p ∈ F₀, b p‖ ≤ ε / 3 := by
    refine le_of_tendsto
      ((tendsto_finsetSum (range J) fun j _ => hr j).sub_const (∑ p ∈ F₀, b p)).norm ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    rw [← sum_box b]
    exact (near_of_subset h₀ (hN J hJ K hK)).le
  have h2 := enumeration_near h₀ hs
  rw [dist_eq_norm]
  calc ‖∑ j ∈ range J, r j - s‖
      = ‖(∑ j ∈ range J, r j - ∑ p ∈ F₀, b p) - (s - ∑ p ∈ F₀, b p)‖ := by congr 1; abel
    _ ≤ ‖∑ j ∈ range J, r j - ∑ p ∈ F₀, b p‖ + ‖s - ∑ p ∈ F₀, b p‖ := norm_sub_le _ _
    _ < ε := by linarith

/-- `ana.exchange.double-sum.proof`, for a table given as a map on `ℕ × ℕ`. If all finite sums of
lengths are at most `M`, there is one vector `s` which is the sum (a) of every enumeration of the
pairs, (b) of the rows, (c) of the columns, and all these series converge absolutely. -/
theorem double_sum_pairs [CompleteSpace V] (hM : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖b p‖ ≤ M) :
    ∃ s : V,
      (∀ σ : ℕ ≃ ℕ × ℕ, ConvergesAbsolutely (fun i => b (σ i)) ∧
        ConvergesTo (fun i => b (σ i)) s) ∧
      RowsSumTo b s ∧ RowsSumTo (fun p => b p.swap) s := by
  -- Step 2, with one enumeration that exists
  obtain ⟨s, hs⟩ := converges (enumeration_absolutely hM Nat.pairEquiv.symm)
  refine ⟨s, fun σ => ⟨enumeration_absolutely hM σ, ?_⟩, rows hM hs, ?_⟩
  · obtain ⟨s', hs'⟩ := converges (enumeration_absolutely hM σ)
    rwa [enumeration_unique hM hs hs']
  -- Step 4. Exchange rows and columns: neither the hypothesis nor `s` changes.
  · have hM' : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖b p.swap‖ ≤ M := fun F => by
      have := hM (F.map (Equiv.prodComm ℕ ℕ).toEmbedding)
      rwa [sum_map] at this
    refine rows hM' (σ := Nat.pairEquiv.symm.trans (Equiv.prodComm ℕ ℕ)) ?_
    simpa using hs

/-- `ana.exchange.double-sum.proof`. Let `V` be complete, and let `∑_{(j,k) ∈ F} ‖a j k‖ ≤ M` for
every finite set `F` of pairs. Then the following series converge absolutely and have one sum `s`:
(a) `∑ᵢ a_{σ(i)}` for every bijection `σ` onto the pairs; (b) `∑ⱼ (∑ₖ a j k)`, with absolutely
convergent inner series; (c) `∑ₖ (∑ⱼ a j k)`, with absolutely convergent inner series. -/
theorem double_sum [CompleteSpace V] {a : ℕ → ℕ → V}
    (hM : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖a p.1 p.2‖ ≤ M) :
    ∃ s : V,
      (∀ σ : ℕ ≃ ℕ × ℕ, ConvergesAbsolutely (fun i => a (σ i).1 (σ i).2) ∧
        ConvergesTo (fun i => a (σ i).1 (σ i).2) s) ∧
      (∃ r : ℕ → V, (∀ j, ConvergesAbsolutely (fun k => a j k) ∧
        ConvergesTo (fun k => a j k) (r j)) ∧ ConvergesAbsolutely r ∧ ConvergesTo r s) ∧
      (∃ c : ℕ → V, (∀ k, ConvergesAbsolutely (fun j => a j k) ∧
        ConvergesTo (fun j => a j k) (c k)) ∧ ConvergesAbsolutely c ∧ ConvergesTo c s) :=
  double_sum_pairs (b := fun p => a p.1 p.2) hM

end Arche.Lessons.First.W5Exchange.DoubleSum
