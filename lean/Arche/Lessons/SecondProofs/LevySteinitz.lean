import Arche.Lessons.SecondProofs.Rearrangement
import Arche.Lessons.SecondProofs.SteinitzLemma
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.SecondProofs.LevySteinitz

open Filter Finset Module
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directions in which the series converges absolutely; a linear subspace by the triangle
inequality. -/
def Gamma (x : ℕ → E) : Submodule ℝ E where
  carrier := {y | Summable (fun n => |⟪x n, y⟫|)}
  zero_mem' := by simp
  add_mem' {y z} hy hz := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (Summable.add hy hz)
    rw [inner_add_right]; exact abs_add_le _ _
  smul_mem' c y hy := by
    refine (Summable.mul_left |c| hy).congr (fun n => ?_)
    rw [inner_smul_right, abs_mul]

/-- The set of the sums of all convergent rearrangements. -/
def sums (x : ℕ → E) : Set E :=
  {S' | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 S')}

variable {x : ℕ → E} {S : E}

/-! ### Step 1 -/

lemma inner_tendsto {z : ℕ → E} {T : E} (h : Tendsto (fun n => ∑ i ∈ range n, z i) atTop (𝓝 T))
    (y : E) : Tendsto (fun n => ∑ i ∈ range n, ⟪z i, y⟫) atTop (𝓝 ⟪T, y⟫) := by
  simp_rw [← sum_inner]
  exact h.inner tendsto_const_nhds

/-- Step 1. The sums of all rearrangements agree in the directions of `Γ`. -/
lemma step1 (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) {S' : E}
    (h : S' ∈ sums x) {y : E} (hy : y ∈ Gamma x) : ⟪S' - S, y⟫ = 0 := by
  obtain ⟨σ, hσ⟩ := h
  have abs : Summable (fun n => ⟪x n, y⟫) := Summable.of_abs hy
  have h1 := tendsto_nhds_unique (inner_tendsto hS y) abs.hasSum.tendsto_sum_nat
  have h2 := tendsto_nhds_unique (inner_tendsto hσ y)
    ((σ.hasSum_iff (f := fun n => ⟪x n, y⟫)).mpr abs.hasSum).tendsto_sum_nat
  rw [inner_sub_left, h1, h2, sub_self]

/-! ### Step 2 -/

/-- The finite sums of terms from the index `m` on, with coefficients between zero and one. -/
def H (x : ℕ → E) (m : ℕ) : Set E :=
  {h | ∃ (N : ℕ) (l : ℕ → ℝ), (∀ i, 0 ≤ l i ∧ l i ≤ 1) ∧ (∀ i ∉ Ico m N, l i = 0) ∧
    h = ∑ i ∈ Ico m N, l i • x i}

lemma extend {m N N' : ℕ} (h : N ≤ N') {l : ℕ → ℝ} (z : ∀ i ∉ Ico m N, l i = 0) :
    ∑ i ∈ Ico m N, l i • x i = ∑ i ∈ Ico m N', l i • x i :=
  sum_subset (Ico_subset_Ico_right h) (fun i _ hi => by rw [z i hi, zero_smul])

lemma H_convex (m : ℕ) : Convex ℝ (H x m) := by
  rintro _ ⟨N, l, b, z, rfl⟩ _ ⟨N', l', b', z', rfl⟩ p q hp hq hpq
  refine ⟨max N N', fun i => p * l i + q * l' i, fun i => ⟨?_, ?_⟩, fun i hi => ?_, ?_⟩
  · have := (b i).1; have := (b' i).1; positivity
  · nlinarith [(b i).2, (b' i).2]
  · change p * l i + q * l' i = 0
    rw [z i (fun h => hi (Ico_subset_Ico_right (le_max_left _ _) h)),
      z' i (fun h => hi (Ico_subset_Ico_right (le_max_right _ _) h))]
    simp
  · rw [extend (le_max_left N N') z, extend (le_max_right N N') z', smul_sum, smul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [add_smul, mul_smul, mul_smul])

lemma H_zero (m : ℕ) : (0 : E) ∈ H x m := ⟨m, fun _ => 0, by simp, by simp, by simp⟩

/-- Step 2. Every vector orthogonal to `Γ` lies in the closure of `H x m`. -/
lemma step2 [CompleteSpace E] (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) {w : E}
    (hw : ∀ y ∈ Gamma x, ⟪w, y⟫ = 0) (m : ℕ) : w ∈ closure (H x m) := by
  by_contra no
  obtain ⟨f, c, below, above⟩ :=
    geometric_hahn_banach_closed_point (H_convex (x := x) m).closure isClosed_closure no
  set y := (InnerProductSpace.toDual ℝ E).symm f with hy
  have fy (z : E) : f z = ⟪z, y⟫ := by
    rw [real_inner_comm, hy, InnerProductSpace.toDual_symm_apply]
  have c0 : 0 < c := by simpa using below 0 (subset_closure (H_zero m))
  -- the sum of the positive numbers is at most `c`
  have bound (N : ℕ) : ∑ i ∈ Ico m N, max ⟪x i, y⟫ 0 ≤ c := by
    classical
    let l : ℕ → ℝ := fun i => if i ∈ Ico m N ∧ 0 < ⟪x i, y⟫ then 1 else 0
    have mem : ∑ i ∈ Ico m N, l i • x i ∈ H x m := by
      refine ⟨N, l, fun i => ?_, fun i hi => ?_, rfl⟩
      · simp only [l]; split_ifs <;> simp
      · simp only [l, hi, false_and, ite_false]
    have h := (below _ (subset_closure mem)).le
    rw [fy, sum_inner] at h
    refine le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_))) h
    rw [real_inner_smul_left]
    by_cases p : 0 < ⟪x i, y⟫
    · simp only [l, hi, p, and_self, ite_true, one_mul, max_eq_left p.le]
    · simp only [l, p, and_false, ite_false, zero_mul, max_eq_right (not_lt.mp p)]
  have pos : Summable (fun n => max ⟪x n, y⟫ 0) := by
    rw [← summable_nat_add_iff m]
    refine summable_of_sum_range_le (c := c) (fun _ => le_max_right _ _) (fun n => ?_)
    have h := bound (m + n)
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
    simpa only [add_comm] using h
  -- the series converges, so the negative numbers have a finite sum too
  have mem : y ∈ Gamma x := by
    by_contra h
    exact (Rearrangement.parts ⟨_, inner_tendsto hS y⟩ h).1 pos
  rw [fy, hw y mem] at above
  linarith

/-! ### Step 3 -/

omit [InnerProductSpace ℝ E] in
lemma terms (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) :
    Tendsto x atTop (𝓝 0) := by
  have h := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
  rw [sub_self] at h
  exact h.congr (fun n => by simp [sum_range_succ])

variable [FiniteDimensional ℝ E]

/-- Step 3. Finite sets of late terms reach `w` up to `ε`. -/
lemma step3 (hd : 0 < finrank ℝ E) (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) {w : E}
    (hw : ∀ y ∈ Gamma x, ⟪w, y⟫ = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (∀ i ∈ F, m ≤ i) ∧ ‖∑ i ∈ F, x i - w‖ ≤ ε := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have D : (0:ℝ) < finrank ℝ E := by exact_mod_cast hd
  set q : ℝ := ε / (2 * finrank ℝ E) with hq
  have q0 : 0 < q := by positivity
  obtain ⟨m', hm'⟩ := Metric.tendsto_atTop.mp (terms hS) q q0
  obtain ⟨_, ⟨N, l, b, -, rfl⟩, near⟩ :=
    Metric.mem_closure_iff.mp (step2 hS hw (max m m')) (ε/2) (by positivity)
  obtain ⟨μ, zeroOne, round⟩ := SteinitzLemma.rounding (Ico (max m m') N) (fun i => q⁻¹ • x i)
    (fun i hi => by
      have h := (hm' i (le_of_max_le_right (mem_Ico.mp hi).1)).le
      rw [dist_zero_right] at h
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ q0, mul_one]
      exact h) l (fun i _ => b i)
  classical
  refine ⟨{i ∈ Ico (max m m') N | μ i = 1}, fun i hi => ?_, ?_⟩
  · exact le_of_max_le_left (mem_Ico.mp (mem_filter.mp hi).1).1
  have e : ∑ i ∈ Ico (max m m') N with μ i = 1, x i = ∑ i ∈ Ico (max m m') N, μ i • x i := by
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    rcases zeroOne i with h | h <;> simp [h]
  have scaled : ‖∑ i ∈ Ico (max m m') N, l i • x i - ∑ i ∈ Ico (max m m') N, μ i • x i‖ ≤ ε/2 := by
    have back (t : ℕ → ℝ) : ∑ i ∈ Ico (max m m') N, t i • x i =
        q • ∑ i ∈ Ico (max m m') N, t i • q⁻¹ • x i := by
      rw [smul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [smul_comm q, smul_inv_smul₀ q0.ne']
    rw [back l, back μ, ← smul_sub, norm_smul, Real.norm_of_nonneg q0.le]
    calc _ ≤ q * finrank ℝ E := mul_le_mul_of_nonneg_left round q0.le
      _ = ε/2 := by rw [hq]; field_simp
  rw [e]
  rw [dist_eq_norm] at near
  rw [norm_sub_rev]
  calc _ = ‖(w - ∑ i ∈ Ico (max m m') N, l i • x i) +
        (∑ i ∈ Ico (max m m') N, l i • x i - ∑ i ∈ Ico (max m m') N, μ i • x i)‖ := by
        congr 1; abel
    _ ≤ ε/2 + ε/2 := (norm_add_le _ _).trans (add_le_add near.le scaled)
    _ = ε := by ring

/-! ### Step 4 -/

/-- The construction of the next set. -/
lemma nextSet (hd : 0 < finrank ℝ E) (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) {w : E}
    (hw : ∀ y ∈ Gamma x, ⟪w, y⟫ = 0) (k : ℕ) (B : Finset ℕ) :
    ∃ C : Finset ℕ, B ⊆ C ∧ range (k+1) ⊆ C ∧ ‖∑ i ∈ C, x i - (S + w)‖ ≤ 1 / (k+1) := by
  have p : (0:ℝ) < 1 / (2 * (k+1)) := by positivity
  obtain ⟨M₀, h₀⟩ := Metric.tendsto_atTop.mp hS _ p
  set M := max (max (k+1) M₀) (B.sup id + 1) with hM
  have m1 : k + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : M₀ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : B.sup id + 1 ≤ M := le_max_right _ _
  obtain ⟨F, hF, near⟩ := step3 hd hS hw M p
  have h := (h₀ M m2).le
  rw [dist_eq_norm] at h
  refine ⟨range M ∪ F, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have : i ≤ B.sup id := le_sup (f := id) hi
    exact mem_union_left _ (mem_range.mpr (by omega))
  · exact mem_union_left _ (mem_range.mpr ((mem_range.mp hi).trans_le m1))
  · rw [sum_union (disjoint_left.mpr (fun i hi hf => by
      have := mem_range.mp hi; have := hF i hf; omega))]
    calc _ = ‖(∑ i ∈ range M, x i - S) + (∑ i ∈ F, x i - w)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h near)
      _ = 1 / (k+1) := by field_simp; norm_num

/-- Step 4. A chain of finite sets whose sums tend to `S + w`. -/
lemma step4 (hd : 0 < finrank ℝ E) (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) {w : E}
    (hw : ∀ y ∈ Gamma x, ⟪w, y⟫ = 0) :
    ∃ A : ℕ → Finset ℕ, A 0 = ∅ ∧ (∀ k, A k ⊆ A (k+1)) ∧ (∀ k, range k ⊆ A k) ∧
      ∀ k : ℕ, 1 ≤ k → ‖∑ i ∈ A k, x i - (S + w)‖ ≤ 1 / k := by
  choose C h1 h2 h3 using nextSet hd hS hw
  let A : ℕ → Finset ℕ := fun n => Nat.rec ∅ (fun k B => C k B) n
  refine ⟨A, rfl, fun k => h1 k (A k), fun k => ?_, fun k hk => ?_⟩
  · cases k with
    | zero => simp
    | succ k => exact h2 k (A k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := h3 k (A k)
    push_cast
    exact this

/-! ### Step 5 -/

/-- The order of one block. -/
lemma block (B : Finset ℕ) {η : ℝ} (hη : 0 ≤ η) (h : ∀ i ∈ B, ‖x i‖ ≤ η) :
    ∃ L : List ℕ, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ B) ∧ ∀ j, ‖((L.take j).map x).sum‖ ≤
      finrank ℝ E * (η + ‖∑ i ∈ B, x i‖) + ‖∑ i ∈ B, x i‖ := by
  rcases B.eq_empty_or_nonempty with rfl | ne
  · refine ⟨[], List.nodup_nil, by simp, fun j => ?_⟩
    simp only [List.take_nil, List.map_nil, List.sum_nil, norm_zero, sum_empty]
    positivity
  set δ := ∑ i ∈ B, x i with hδ
  have n1 : (1:ℝ) ≤ #B := by exact_mod_cast ne.card_pos
  set c := η + ‖δ‖ with hc
  have c0 : 0 ≤ c := by positivity
  let z : ℕ → E := fun i => x i - (#B:ℝ)⁻¹ • δ
  have hz (i : ℕ) (hi : i ∈ B) : ‖z i‖ ≤ c := by
    refine (norm_sub_le _ _).trans (add_le_add (h i hi) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ n1)
  have back (i : ℕ) (hi : i ∈ B) : c • c⁻¹ • z i = z i := by
    rcases c0.eq_or_lt with e | p
    · have : z i = 0 := norm_le_zero_iff.mp (e ▸ hz i hi)
      rw [this, smul_zero, smul_zero]
    · exact smul_inv_smul₀ p.ne' _
  have zero : ∑ i ∈ B, c⁻¹ • z i = 0 := by
    rw [← smul_sum, sum_sub_distrib, sum_const, ← hδ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ (by positivity), sub_self, smul_zero]
  obtain ⟨L, nd, mem, bound⟩ := SteinitzLemma.order (v := fun i => c⁻¹ • z i) B (fun i hi => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (hz i hi) c0) zero
  refine ⟨L, nd, mem, fun j => ?_⟩
  have len : (L.take j).length ≤ #B := by
    have : #L.toFinset = #B := by congr 1; ext i; simp [mem]
    rw [List.toFinset_card_of_nodup nd] at this
    rw [List.length_take, this]
    exact min_le_right _ _
  have split (T : List ℕ) (hT : ∀ i ∈ T, i ∈ B) : (T.map x).sum =
      c • (T.map (fun i => c⁻¹ • z i)).sum + ((T.length:ℝ) * (#B:ℝ)⁻¹) • δ := by
    induction T with
    | nil => simp
    | cons i T ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, smul_add,
        back i (hT i (by simp)), ih (fun j hj => hT j (by simp [hj])), List.length_cons]
      push_cast
      generalize (T.map (fun i => c⁻¹ • z i)).sum = Q
      rw [show z i = x i - (#B:ℝ)⁻¹ • δ from rfl]
      module
  rw [split _ (fun i hi => (mem i).mp (List.mem_of_mem_take hi))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg c0, mul_comm]
    exact mul_le_mul_of_nonneg_right (bound j) c0
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [← div_eq_mul_inv, div_le_one (by linarith)]
    exact_mod_cast len

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The largest length of a term from the index `k` on. -/
lemma tails (h : Tendsto x atTop (𝓝 0)) : ∃ η : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧
    (∀ k i, k ≤ i → ‖x i‖ ≤ η k) ∧ Tendsto η atTop (𝓝 0) := by
  have hn : Tendsto (fun i => ‖x i‖) atTop (𝓝 0) := by simpa using h.norm
  obtain ⟨M, hM⟩ := hn.bddAbove_range
  have bdd (k : ℕ) : BddAbove (Set.range (fun i => ‖x (i+k)‖)) :=
    ⟨M, by rintro _ ⟨i, rfl⟩; exact hM ⟨i+k, rfl⟩⟩
  have le (k i : ℕ) (hi : k ≤ i) : ‖x i‖ ≤ ⨆ j, ‖x (j+k)‖ := by
    have := le_ciSup (bdd k) (i-k)
    simpa only [Nat.sub_add_cancel hi] using this
  have nn (k : ℕ) : 0 ≤ ⨆ j, ‖x (j+k)‖ := (norm_nonneg _).trans (le k k le_rfl)
  refine ⟨fun k => ⨆ j, ‖x (j+k)‖, nn, le, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hn (ε/2) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nn k)]
  refine lt_of_le_of_lt (ciSup_le (fun j => ?_)) (half_lt_self hε)
  simpa using (hK (j+k) (by omega)).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Lists that extend each other, without repetition and exhausting the indices, define a
bijection. -/
lemma glue {T : ℕ → List ℕ} (pre : ∀ k, T k <+: T (k+1)) (nd : ∀ k, (T k).Nodup)
    (all : ∀ k, ∀ i < k, i ∈ T k) :
    (∀ k, k ≤ (T k).length) ∧ ∃ σ : Equiv.Perm ℕ, ∀ k n, n ≤ (T k).length →
      ∀ z : ℕ → E, ∑ i ∈ range n, z (σ i) = (((T k).take n).map z).sum := by
  have mono {k k' : ℕ} (h : k ≤ k') : T k <+: T k' := by
    induction k', h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ k' _ ih => exact ih.trans (pre k')
  have len (k : ℕ) : k ≤ (T k).length := by
    have : range k ⊆ (T k).toFinset := fun i hi => List.mem_toFinset.mpr (all k i (mem_range.mp hi))
    simpa [List.toFinset_card_of_nodup (nd k)] using card_le_card this
  let f : ℕ → ℕ := fun n => (T (n+1))[n]'(len (n+1))
  have val (k n : ℕ) (h : n < (T k).length) : (T k)[n] = f n := by
    rcases le_total k (n+1) with c | c
    · exact (mono c).getElem h
    · exact ((mono c).getElem (len (n+1))).symm
  have inj : Function.Injective f := by
    intro n n' h
    have b : n < (T (max n n' + 1)).length := by have := len (max n n' + 1); omega
    have b' : n' < (T (max n n' + 1)).length := by have := len (max n n' + 1); omega
    rw [← val _ n b, ← val _ n' b'] at h
    exact (nd _).getElem_inj_iff.mp h
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem (all (i+1) i (by omega))
    exact ⟨n, (val _ n hn).symm.trans e⟩
  have bij : Function.Bijective f := ⟨inj, surj⟩
  refine ⟨len, Equiv.ofBijective f bij, fun k n hn z => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega),
      Equiv.ofBijective_apply, ← val k n (by omega), List.map_append, List.sum_append]
    congr 1
    simp

/-- Step 5. The vector `S + w` is the sum of a rearrangement. -/
lemma step5 (hd : 0 < finrank ℝ E) (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) {w : E}
    (hw : ∀ y ∈ Gamma x, ⟪w, y⟫ = 0) : S + w ∈ sums x := by
  obtain ⟨A, A0, inc, cov, near⟩ := step4 hd hS hw
  obtain ⟨η, η0, hη, ηlim⟩ := tails (terms hS)
  have late (k i : ℕ) (hi : i ∈ A (k+1) \ A k) : k ≤ i := by
    by_contra h
    exact (mem_sdiff.mp hi).2 (cov k (mem_range.mpr (not_le.mp h)))
  choose L nd mem bound using fun k =>
    block (x := x) (A (k+1) \ A k) (η0 k) (fun i hi => hη k i (late k i hi))
  -- the blocks one after the other
  let T : ℕ → List ℕ := fun n => Nat.rec [] (fun k l => l ++ L k) n
  have Ts (k : ℕ) : T (k+1) = T k ++ L k := rfl
  have Tmem (k i : ℕ) : i ∈ T k ↔ i ∈ A k := by
    induction k with
    | zero => simp [T, A0]
    | succ k ih =>
      rw [Ts, List.mem_append, ih, (mem k i).trans Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        exacts [inc k h, h.1]
      · intro h
        by_cases h' : i ∈ A k
        exacts [Or.inl h', Or.inr ⟨h, h'⟩]
  have Tnd (k : ℕ) : (T k).Nodup := by
    induction k with
    | zero => simp [T]
    | succ k ih =>
      rw [Ts, List.nodup_append]
      refine ⟨ih, nd k, fun i hi j hj e => ?_⟩
      subst e
      exact (mem_sdiff.mp ((mem k i).mp hj)).2 ((Tmem k i).mp hi)
  have Tsum (k : ℕ) : ((T k).map x).sum = ∑ i ∈ A k, x i := by
    rw [← List.sum_toFinset x (Tnd k)]
    congr 1; ext i; simp [Tmem]
  obtain ⟨len, σ, hσ⟩ := glue (E := E) (T := T) (fun k => ⟨L k, rfl⟩) Tnd
    (fun k i hi => (Tmem k i).mpr (cov k (mem_range.mpr hi)))
  refine ⟨σ, ?_⟩
  -- the bound inside block `k`
  let b : ℕ → ℝ := fun k => 1/k + (finrank ℝ E * (η k + 2/k) + 2/k)
  have inside (k n : ℕ) (hk : 1 ≤ k) (h1 : (T k).length ≤ n) (h2 : n ≤ (T (k+1)).length) :
      ‖∑ i ∈ range n, x (σ i) - (S + w)‖ ≤ b k := by
    have kp : (0:ℝ) < k := by exact_mod_cast hk
    have small : ‖∑ i ∈ A (k+1) \ A k, x i‖ ≤ 2/k := by
      have e : ∑ i ∈ A (k+1) \ A k, x i =
          (∑ i ∈ A (k+1), x i - (S+w)) - (∑ i ∈ A k, x i - (S+w)) := by
        rw [← sum_sdiff (inc k)]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add (near (k+1) (by omega)) (near k hk)).trans ?_)
      have : 1 / ((k+1 : ℕ):ℝ) ≤ 1/k := one_div_le_one_div_of_le kp (by push_cast; linarith)
      calc _ ≤ 1/(k:ℝ) + 1/k := by linarith
        _ = 2/k := by ring
    rw [hσ (k+1) n h2 x, Ts, List.take_append, List.take_of_length_le h1, List.map_append,
      List.sum_append, Tsum, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add (near k hk) ((bound k _).trans ?_))
    gcongr
  have blim : Tendsto b atTop (𝓝 0) := by
    have r (c : ℝ) : Tendsto (fun k : ℕ => c / (k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := (r 1).add (((ηlim.add (r 2)).const_mul (finrank ℝ E : ℝ)).add (r 2))
    simp only [add_zero, mul_zero] at this
    exact this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (blim.eventually_lt_const hε).exists_forall_of_atTop
  have lenmono : Monotone (fun k => (T k).length) :=
    monotone_nat_of_le_succ (fun k => by simp only [Ts, List.length_append]; omega)
  refine ⟨(T (max K 1)).length, fun n hn => ?_⟩
  have ex : ∃ k, n < (T k).length := ⟨n+1, len (n+1)⟩
  have after : max K 1 < Nat.find ex := by
    by_contra c
    have := lenmono (not_lt.mp c)
    have := Nat.find_spec ex
    simp only at *
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1, by omega⟩
  have h2 := Nat.find_spec ex
  have h1 := not_lt.mp (Nat.find_min ex (m := k) (by omega))
  rw [hk] at h2
  rw [dist_eq_norm]
  exact (inside k n (by omega) h1 h2.le).trans_lt (hK k (by omega))

/-- ana.second-proofs.levy-steinitz.proof. The set `Γ` is the subspace `Gamma x`, and the sums of
the convergent rearrangements are exactly the vectors `S + w` with `w` orthogonal to `Γ`. Index zero
is the first term. -/
theorem levySteinitz {d : ℕ} (hd : 1 ≤ d) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d)) (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) :
    (∃ Γ : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      (Γ : Set (EuclideanSpace ℝ (Fin d))) = {y | Summable (fun n => |⟪x n, y⟫|)}) ∧
    {S' | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 S')} =
      {S' | ∃ w, (∀ y, Summable (fun n => |⟪x n, y⟫|) → ⟪w, y⟫ = 0) ∧ S' = S + w} := by
  refine ⟨⟨Gamma x, rfl⟩, Set.ext fun S' => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨S' - S, fun y hy => step1 hS h hy, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    exact step5 (by rw [finrank_euclideanSpace_fin]; omega) hS hw

end Arche.Lessons.SecondProofs.LevySteinitz
