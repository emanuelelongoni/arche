import Arche.Lessons.Sparse.CoherenceRecovery
import Arche.Lessons.Sparse.RestrictedIsometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! `ana.sparse.greedy`: orthogonal matching pursuit finds the support without an error. -/

namespace Arche.Lessons.Sparse.Greedy

open Finset Matrix Shared CoherenceRecovery

variable {m n : ℕ}

/-- The column `a_j`. -/
def column (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin m → ℝ := fun k => A k j

/-- The span of the columns `a_i` with `i ∈ T`. -/
def colSpan (A : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n)) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (column A '' T)

/-- `p` is a point of `V` nearest to `y`. -/
def Nearest (V : Submodule ℝ (Fin m → ℝ)) (y p : Fin m → ℝ) : Prop :=
  p ∈ V ∧ ∀ q ∈ V, Shared.sq (y - p) ≤ Shared.sq (y - q)

/-- The index `j` is one for which `|⟨a_j, r⟩|` is largest. -/
def Largest (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (j : Fin n) : Prop :=
  ∀ i, |column A i ⬝ᵥ r| ≤ |column A j ⬝ᵥ r|

/-- The first `K` rounds of a run of orthogonal matching pursuit, with an arbitrary choice among
the largest products. A round is made only if the residual is not zero. -/
structure Run (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (K : ℕ) (S : ℕ → Finset (Fin n))
    (r : ℕ → Fin m → ℝ) : Prop where
  start_set : S 0 = ∅
  start_residual : r 0 = y
  goes_on : ∀ k < K, r k ≠ 0
  round : ∀ k < K, (∃ j, Largest A (r k) j ∧ S (k + 1) = insert j (S k)) ∧
    ∃ p, Nearest (colSpan A (S (k + 1))) y p ∧ r (k + 1) = y - p

lemma mem_colSpan {A : Matrix (Fin m) (Fin n) ℝ} {T : Finset (Fin n)} {r : Fin m → ℝ} :
    r ∈ colSpan A T ↔ ∃ c : Fin n → ℝ, ∑ i ∈ T, c i • column A i = r :=
  Submodule.mem_span_image_finset_iff_exists_fun' ℝ

lemma colSpan_mono {A : Matrix (Fin m) (Fin n) ℝ} {T U : Finset (Fin n)} (h : T ⊆ U) :
    colSpan A T ≤ colSpan A U :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

lemma measurements (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i ∈ supp x, x i • column A i = A *ᵥ x := by
  rw [sum_subset (subset_univ (supp x)) fun i _ hi => by
    rw [mem_supp, not_not] at hi
    rw [hi, zero_smul]]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, column]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The nearest point in a subspace exists. -/
lemma nearest_exists (V : Submodule ℝ (Fin m → ℝ)) (y : Fin m → ℝ) : ∃ p, Nearest V y p := by
  let W : Set (EuclideanSpace ℝ (Fin m)) := {q | q.ofLp ∈ V}
  have hW : IsClosed W := V.isClosed_of_finiteDimensional.preimage (PiLp.continuous_ofLp 2 _)
  obtain ⟨p, hp, e⟩ := hW.exists_infDist_eq_dist ⟨0, V.zero_mem⟩ (WithLp.toLp 2 y)
  have d : ∀ q : EuclideanSpace ℝ (Fin m),
      dist (WithLp.toLp 2 y) q = √(Shared.sq (y - q.ofLp)) := fun q => by
    rw [EuclideanSpace.dist_eq]
    simp [Shared.sq, Real.dist_eq]
  refine ⟨p.ofLp, hp, fun q hq => ?_⟩
  have h : Metric.infDist (WithLp.toLp 2 y) W ≤ dist (WithLp.toLp 2 y) (WithLp.toLp 2 q) :=
    Metric.infDist_le_dist_of_mem hq
  rw [e, d, d] at h
  exact (Real.sqrt_le_sqrt_iff (RestrictedIsometry.sq_nonneg' _)).mp h

/-- The residual is perpendicular to every unit vector of the subspace. -/
lemma residual_perp {V : Submodule ℝ (Fin m → ℝ)} {y p a : Fin m → ℝ} (h : Nearest V y p)
    (ha : a ∈ V) (h1 : Shared.sq a = 1) : a ⬝ᵥ (y - p) = 0 := by
  let t := a ⬝ᵥ (y - p)
  have h2 := h.2 (p + t • a) (V.add_mem h.1 (V.smul_mem t ha))
  have e : y - (p + t • a) = (1 : ℝ) • (y - p) + (-t) • a := by
    rw [one_smul, neg_smul]
    abel
  rw [e, RestrictedIsometry.sq_comb, h1, dotProduct_comm (y - p) a] at h2
  change _ ≤ 1 ^ 2 * _ + 2 * (1 * -t) * t + _ at h2
  have : t ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg t)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- Step 1: a combination of columns from `S` has a larger product with one of them than with any
column outside. -/
lemma larger_product {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) {S : Finset (Fin n)} (hs : (2 * (S.card : ℝ) - 1) * μ < 1)
    {c : Fin n → ℝ} (hc : ∃ i ∈ S, c i ≠ 0) :
    ∃ i ∈ S, 0 < |column A i ⬝ᵥ ∑ l ∈ S, c l • column A l| ∧
      ∀ j ∉ S, |column A j ⬝ᵥ ∑ l ∈ S, c l • column A l| <
        |column A i ⬝ᵥ ∑ l ∈ S, c l • column A l| := by
  have hμ0 := coherence_nonneg hμ
  have expand : ∀ j, column A j ⬝ᵥ ∑ l ∈ S, c l • column A l =
      ∑ l ∈ S, c l * Shared.col A j l := fun j => by
    rw [dotProduct_sum]
    exact sum_congr rfl fun l _ => dotProduct_smul _ _ _
  obtain ⟨i₀, hi₀, hne⟩ := hc
  obtain ⟨i, hi, hmax⟩ := exists_max_image S (fun l => |c l|) ⟨i₀, hi₀⟩
  have hpos : 0 < |c i| := (abs_pos.mpr hne).trans_le (hmax i₀ hi₀)
  -- a sum over indices different from `j` is small
  have small : ∀ (T : Finset (Fin n)) j, T ⊆ S → j ∉ T →
      |∑ l ∈ T, c l * Shared.col A j l| ≤ T.card * (μ * |c i|) := fun T j hT hj => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun l hl => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hμ.2 ⟨j, l, fun e => hj (e ▸ hl), rfl⟩) (hmax l (hT hl)) (abs_nonneg _) hμ0
  have hcard : ((S.erase i).card : ℝ) = S.card - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
  have low : |c i| - (S.card - 1) * (μ * |c i|) ≤
      |column A i ⬝ᵥ ∑ l ∈ S, c l • column A l| := by
    have hii : Shared.col A i i = 1 := by
      rw [← hA i]
      exact sum_congr rfl fun k _ => (pow_two _).symm
    have h1 := small (S.erase i) i (erase_subset _ _) (notMem_erase _ _)
    rw [hcard] at h1
    rw [expand, ← add_sum_erase _ _ hi, hii, mul_one]
    have := abs_sub_abs_le_abs_sub (c i) (-∑ l ∈ S.erase i, c l * Shared.col A i l)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have gap : S.card * (μ * |c i|) < |c i| - (S.card - 1) * (μ * |c i|) := by
    have := mul_lt_mul_of_pos_right hs hpos
    linarith
  have h0 : 0 ≤ S.card * (μ * |c i|) := by positivity
  refine ⟨i, hi, by linarith, fun j hj => ?_⟩
  have := small S j subset_rfl hj
  rw [← expand] at this
  linarith

/-- Step 2: a combination of the columns from `S` that is zero has only zero coefficients. -/
lemma independent {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) {S : Finset (Fin n)} (hs : (2 * (S.card : ℝ) - 1) * μ < 1)
    {c : Fin n → ℝ} (h : ∑ l ∈ S, c l • column A l = 0) : ∀ i ∈ S, c i = 0 := by
  by_contra! hc
  obtain ⟨i, _, hi, _⟩ := larger_product hA hμ hs hc
  rw [h, dotProduct_zero, abs_zero] at hi
  exact lt_irrefl _ hi

/-- Two combinations of the columns from `S` that agree have the same coefficients. -/
lemma unique {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) {S : Finset (Fin n)} (hs : (2 * (S.card : ℝ) - 1) * μ < 1)
    {c d : Fin n → ℝ} (h : ∑ l ∈ S, c l • column A l = ∑ l ∈ S, d l • column A l) :
    ∀ i ∈ S, c i = d i := fun i hi =>
  sub_eq_zero.mp (independent hA hμ hs (c := c - d)
    (by simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self]) i hi)

/-- Step 3: the next index is in `S` and is new. -/
lemma next_index {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) {S T : Finset (Fin n)} (hs : (2 * (S.card : ℝ) - 1) * μ < 1)
    (hT : T ⊆ S) {y r : Fin m → ℝ} (hy : y ∈ colSpan A S) (hr : Nearest (colSpan A T) y (y - r))
    (h0 : r ≠ 0) {j : Fin n} (hj : Largest A r j) : j ∈ S ∧ j ∉ T := by
  have hrS : r ∈ colSpan A S := by
    have := (colSpan A S).sub_mem hy (colSpan_mono hT hr.1)
    rwa [sub_sub_cancel] at this
  obtain ⟨c, rfl⟩ := mem_colSpan.mp hrS
  have hc : ∃ i ∈ S, c i ≠ 0 := by
    by_contra! hc
    exact h0 (sum_eq_zero fun i hi => by rw [hc i hi, zero_smul])
  obtain ⟨i, _, hpos, hout⟩ := larger_product hA hμ hs hc
  refine ⟨?_, fun hjT => ?_⟩
  · by_contra hjS
    exact absurd (hj i) (not_le.mpr (hout j hjS))
  · have perp := residual_perp hr (a := column A j)
      (Submodule.subset_span ⟨j, by exact_mod_cast hjT, rfl⟩) (hA j)
    rw [sub_sub_cancel] at perp
    have := hj i
    rw [perp, abs_zero] at this
    exact absurd this (not_le.mpr hpos)

/-- After `k` rounds the set has `k` elements and lies in the support, and `y - r_k` is the point
nearest to `y` in the span of the chosen columns. -/
lemma invariant {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) {U : Finset (Fin n)} (hs : (2 * (U.card : ℝ) - 1) * μ < 1)
    {y : Fin m → ℝ} (hy : y ∈ colSpan A U) {K : ℕ} {S : ℕ → Finset (Fin n)}
    {r : ℕ → Fin m → ℝ} (h : Run A y K S r) :
    ∀ k ≤ K, S k ⊆ U ∧ (S k).card = k ∧ Nearest (colSpan A (S k)) y (y - r k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [h.start_set, h.start_residual, sub_self]
    refine ⟨empty_subset _, card_empty, Submodule.zero_mem _, fun q hq => ?_⟩
    obtain ⟨c, rfl⟩ := mem_colSpan.mp hq
    rw [sum_empty]
  | succ k ih =>
    intro hk
    obtain ⟨hU, hc, hn⟩ := ih (by omega)
    obtain ⟨⟨j, hj, hS⟩, p, hp, hr⟩ := h.round k (by omega)
    obtain ⟨hjU, hjS⟩ := next_index hA hμ hs hU hy hn (h.goes_on k (by omega)) hj
    refine ⟨?_, ?_, by rw [hr, sub_sub_cancel]; exact hp⟩
    · rw [hS]
      exact insert_subset hjU hU
    · rw [hS, card_insert_of_notMem hjS, hc]

/-- Step 4: the residual is zero exactly when all indices of the support are found. -/
lemma stops {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) {x : Fin n → ℝ} (hs : (2 * ((supp x).card : ℝ) - 1) * μ < 1)
    {T : Finset (Fin n)} (hT : T ⊆ supp x) {r : Fin m → ℝ}
    (hr : Nearest (colSpan A T) (A *ᵥ x) (A *ᵥ x - r)) : r = 0 ↔ T = supp x := by
  constructor
  · rintro rfl
    rw [sub_zero] at hr
    obtain ⟨c, hc⟩ := mem_colSpan.mp hr.1
    refine hT.antisymm fun i hi => ?_
    by_contra hiT
    -- the coefficients `c` on `T` and `0` elsewhere would be other coefficients of `y`
    have e : ∑ l ∈ supp x, (part T c) l • column A l = ∑ l ∈ supp x, x l • column A l := by
      rw [measurements, ← hc, ← sum_subset hT fun l _ hl => by simp [part, hl]]
      exact sum_congr rfl fun l hl => by simp [part, hl]
    have := unique hA hμ hs e i hi
    exact mem_supp.mp hi (by rw [← this]; simp [part, hiT])
  · rintro rfl
    have h := hr.2 (A *ᵥ x) (mem_colSpan.mpr ⟨x, measurements A x⟩)
    rw [sub_sub_cancel, sub_self] at h
    refine RestrictedIsometry.sq_eq_zero (le_antisymm (h.trans ?_)
      (RestrictedIsometry.sq_nonneg' _))
    simp [Shared.sq]

/-- A run whose residual is not zero can make one more round. -/
lemma not_stuck [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {K : ℕ}
    {S : ℕ → Finset (Fin n)} {r : ℕ → Fin m → ℝ} (h : Run A y K S r) (h0 : r K ≠ 0) :
    ∃ S' r', Run A y (K + 1) S' r' ∧ ∀ k ≤ K, S' k = S k ∧ r' k = r k := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => |column A i ⬝ᵥ r K|)
    ⟨(0 : Fin n), mem_univ _⟩
  obtain ⟨p, hp⟩ := nearest_exists (colSpan A (insert j (S K))) y
  let S' := Function.update S (K + 1) (insert j (S K))
  let r' := Function.update r (K + 1) (y - p)
  have hS : ∀ k ≤ K, S' k = S k := fun k hk => Function.update_of_ne (by omega) _ _
  have hr : ∀ k ≤ K, r' k = r k := fun k hk => Function.update_of_ne (by omega) _ _
  have hS1 : S' (K + 1) = insert j (S K) := Function.update_self _ _ _
  have hr1 : r' (K + 1) = y - p := Function.update_self _ _ _
  refine ⟨S', r', ⟨(hS 0 (by omega)).trans h.start_set, (hr 0 (by omega)).trans h.start_residual,
    fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ⟨hS k hk, hr k hk⟩⟩
  · rw [hr k (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
    · exact h.goes_on k h1
    · exact h0
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
    · rw [hS k (by omega), hS (k + 1) (by omega), hr k (by omega), hr (k + 1) (by omega)]
      exact h.round k h1
    · rw [hS1, hr1, hS k le_rfl, hr k le_rfl]
      exact ⟨⟨j, fun i => hj i (mem_univ i), rfl⟩, p, hp, rfl⟩

/-- `ana.sparse.greedy.proof`. Let `y = Ax`, let `s` be the number of elements of the support of
`x`, and let `(2s-1) μ(A) < 1`. Whatever choices are made, a run has at most `s` rounds, it stops
exactly after round `s`, and then the chosen set is the support. A run that has not stopped can go
on, so there is a run that stops. The columns on the support are independent, and the entries of
`x` are the only coefficients of `y`. -/
theorem greedy (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) (x : Fin n → ℝ) (s : ℕ) (hx : (supp x).card = s)
    (hs : (2 * (s : ℝ) - 1) * μ < 1) :
    (∀ K S r, Run A (A *ᵥ x) K S r → K ≤ s ∧ (r K = 0 ↔ K = s) ∧ (K = s → S K = supp x)) ∧
    (∀ K S r, Run A (A *ᵥ x) K S r → r K ≠ 0 →
      ∃ S' r', Run A (A *ᵥ x) (K + 1) S' r' ∧ ∀ k ≤ K, S' k = S k ∧ r' k = r k) ∧
    (∃ S r, Run A (A *ᵥ x) s S r ∧ r s = 0 ∧ S s = supp x) ∧
    LinearIndependent ℝ (fun i : supp x => column A i) ∧
    ∀ c : Fin n → ℝ, A *ᵥ x = ∑ i ∈ supp x, c i • column A i → ∀ i ∈ supp x, c i = x i := by
  subst hx
  have : NeZero n := ⟨by omega⟩
  have hy : A *ᵥ x ∈ colSpan A (supp x) := mem_colSpan.mpr ⟨x, measurements A x⟩
  have all : ∀ K S r, Run A (A *ᵥ x) K S r → K ≤ (supp x).card ∧
      (r K = 0 ↔ K = (supp x).card) ∧ (K = (supp x).card → S K = supp x) := by
    intro K S r h
    obtain ⟨hU, hc, hr⟩ := invariant hA hμ hs hy h K le_rfl
    have full : K = (supp x).card → S K = supp x := fun e =>
      eq_of_subset_of_card_le hU (by omega)
    refine ⟨hc ▸ card_le_card hU, ?_, full⟩
    rw [stops hA hμ hs hU hr]
    exact ⟨fun e => by rw [← hc, e], full⟩
  have exist : ∀ K ≤ (supp x).card, ∃ S r, Run A (A *ᵥ x) K S r := by
    intro K
    induction K with
    | zero =>
      exact fun _ => ⟨fun _ => ∅, fun _ => A *ᵥ x, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ K ih =>
      intro hK
      obtain ⟨S, r, h⟩ := ih (by omega)
      obtain ⟨S', r', h', _⟩ := not_stuck h fun e => by
        have := (all K S r h).2.1.mp e
        omega
      exact ⟨S', r', h'⟩
  refine ⟨all, fun K S r h h0 => not_stuck h h0, ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨S, r, h⟩ := exist _ le_rfl
    exact ⟨S, r, h, (all _ S r h).2.1.mpr rfl, (all _ S r h).2.2 rfl⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    let c : Fin n → ℝ := fun j => if hj : j ∈ supp x then g ⟨j, hj⟩ else 0
    have hcg : ∀ j : supp x, c j = g j := fun j => by simp [c]
    rw [← hcg]
    refine independent hA hμ hs (c := c) ?_ i i.2
    rw [← Finset.sum_coe_sort (supp x) fun j => c j • column A j]
    simpa only [hcg] using hg
  · exact unique hA hμ hs (hc.symm.trans (measurements A x).symm)

end Arche.Lessons.Sparse.Greedy
