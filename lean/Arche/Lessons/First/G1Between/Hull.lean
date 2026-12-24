import Arche.Lessons.First.G1Affine.Averages
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

set_option autoImplicit false

/-!
Segments, convex sets and convex hulls in an affine space over an ordered field, and the certificate
for `geo.between.hull.proof`.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`. Averages are those
of `Arche.Lessons.First.G1Affine.Averages`. Mathlib's `Convex` is for modules, so segments and convex
sets are defined here for affine spaces.
-/

namespace Arche.Lessons.First.G1Between.Hull

open Finset
open Arche.Lessons.First.G1Affine.Averages

section Definitions
variable (K : Type*) {V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddTorsor V X]

/-- The segment `[P, Q]`: all points `(1 - t) P + t Q = P + t (Q - P)` with `0 ≤ t ≤ 1`. -/
def seg (P Q : X) : Set X := (fun t : K => AffineMap.lineMap P Q t) '' Set.Icc 0 1

/-- A set is convex if it contains the segment between any two of its points. -/
def IsConvex (C : Set X) : Prop := ∀ P ∈ C, ∀ Q ∈ C, seg K P Q ⊆ C

/-- The convex hull `conv S`: the set of all averages `l_1 P_1 + ... + l_n P_n` of points of `S` with
weights `l_i ≥ 0` of sum 1. (For `n = 0` the sum of the weights is not 1.) -/
def hull (S : Set X) : Set X :=
  {R | ∃ (n : ℕ) (l : Fin n → K) (P : Fin n → X),
    (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ (∀ i, P i ∈ S) ∧ R = average univ l P}

end Definitions

section Averages
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The point with the parameter `t` on the line through `P` and `Q` is the average of `P` and `Q`
with the weights `1 - t` and `t`. -/
theorem lineMap_eq_average (P Q : X) (t : K) :
    AffineMap.lineMap P Q t = average univ ![1 - t, t] ![P, Q] := by
  rw [average_two (sub_add_cancel 1 t) P Q P, AffineMap.lineMap_apply]
  simp

/-- `(1 - t) P + t Q`, computed from any origin `O`. -/
theorem lineMap_from (P Q O : X) (t : K) :
    AffineMap.lineMap P Q t = ((1 - t) • (P -ᵥ O) + t • (Q -ᵥ O)) +ᵥ O := by
  rw [lineMap_eq_average, average_two (sub_add_cancel 1 t)]

/-- The average of one point with the weight 1. -/
theorem average_single {ι : Type*} (a : ι) (l : ι → K) (h : l a = 1) (P : ι → X) :
    average {a} l P = P a := by
  simp [average, pointFrom, vectorFrom, h]

/-- Renaming the indices does not change an average. -/
theorem average_map {ι κ : Type*} (e : ι ↪ κ) (s : Finset ι) (l : κ → K) (P : κ → X) :
    average (s.map e) l P = average s (fun i => l (e i)) fun i => P (e i) := by
  simp [average, pointFrom, vectorFrom]

/-- An average over some of the indices is an average of a list. -/
theorem average_finset {n : ℕ} (s : Finset (Fin n)) (l : Fin n → K) (P : Fin n → X) :
    average s l P = average univ (fun i => l (s.orderEmbOfFin rfl i))
      fun i => P (s.orderEmbOfFin rfl i) := by
  conv_lhs => rw [← s.map_orderEmbOfFin_univ rfl]
  exact average_map _ _ _ _

/-- Points of weight 0 can be left out. -/
theorem average_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (l : ι → K) (P : ι → X)
    (h0 : ∀ i ∈ t, i ∉ s → l i = 0) : average t l P = average s l P := by
  unfold average pointFrom vectorFrom
  rw [sum_subset hst fun i hi hs => by rw [h0 i hi hs, zero_smul]]

/-- `geo.affine.grouping` for two groups `I` and `J` whose weights have the sums `a` and `b`. -/
theorem grouping_two {n : ℕ} (P : Fin n → X) (l : Fin n → K) (hl : ∑ i, l i = 1)
    {I J : Finset (Fin n)} (hdis : Disjoint I J) (hcov : ∀ i, i ∈ I ∨ i ∈ J) {a b : K}
    (ha : a = ∑ i ∈ I, l i) (hb : b = ∑ i ∈ J, l i) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    a + b = 1 ∧ ∑ i ∈ I, l i / a = 1 ∧ ∑ i ∈ J, l i / b = 1 ∧
      average univ l P = average univ ![a, b]
        ![average I (fun i => l i / a) P, average J (fun i => l i / b) P] := by
  have hI : I.Nonempty := nonempty_of_sum_ne_zero (ha ▸ ha0)
  have hJ : J.Nonempty := nonempty_of_sum_ne_zero (hb ▸ hb0)
  obtain ⟨h1, h2, h3⟩ := grouping P l hl ![I, J] (by simp [Fin.forall_fin_two, hI, hJ])
    (by simp [Fin.forall_fin_two, hdis, hdis.symm]) (by simpa [Fin.exists_fin_two] using hcov)
    ![a, b] (by simp [Fin.forall_fin_two, ← ha, ← hb])
    (by simp [Fin.forall_fin_two, ha0, hb0])
    ![average I (fun i => l i / a) P, average J (fun i => l i / b) P]
    (by simp [Fin.forall_fin_two])
  exact ⟨by simpa [Fin.sum_univ_two] using h2, h1 0, h1 1, h3⟩

end Averages

section Segments
variable {K V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The points of `[P, Q]` are the averages of `P` and `Q` with the weights `1 - t`, `t`, where
`0 ≤ t ≤ 1`. -/
theorem mem_seg {P Q R : X} :
    R ∈ seg K P Q ↔ ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ R = average univ ![1 - t, t] ![P, Q] := by
  simp only [seg, Set.mem_image, Set.mem_Icc, lineMap_eq_average, and_assoc, eq_comm]

variable [IsStrictOrderedRing K]

/-- The points of `[P, Q]` are the averages of `P` and `Q` with weights at least 0. -/
theorem average_mem_seg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (P Q : X) :
    average univ ![a, b] ![P, Q] ∈ seg K P Q := by
  obtain rfl : a = 1 - b := eq_sub_of_add_eq h
  exact mem_seg.2 ⟨b, hb, sub_nonneg.1 ha, rfl⟩

theorem left_mem_seg (P Q : X) : P ∈ seg K P Q :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero P Q⟩

theorem right_mem_seg (P Q : X) : Q ∈ seg K P Q :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one P Q⟩

omit [IsStrictOrderedRing K] in
theorem seg_self_subset (P : X) : seg K P P ⊆ {P} := by
  rintro _ ⟨t, _, rfl⟩
  simp

/-- `[P, Q] = [Q, P]`: replace `t` by `1 - t`. -/
theorem seg_comm (P Q : X) : seg K P Q = seg K Q P := by
  have key : ∀ P Q : X, seg K P Q ⊆ seg K Q P := by
    rintro P Q _ ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨sub_nonneg.2 h1, sub_le_self 1 h0⟩, AffineMap.lineMap_apply_one_sub Q P t⟩
  exact (key P Q).antisymm (key Q P)

omit [IsStrictOrderedRing K] in
/-- A single point is a convex set. -/
theorem isConvex_singleton (P : X) : IsConvex K ({P} : Set X) := by
  rintro _ rfl _ rfl
  exact seg_self_subset _

end Segments

section Hull
variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X]

/-- Step 1, part (a), by induction on the number of points. -/
theorem IsConvex.average_mem {C : Set X} (hC : IsConvex K C) : ∀ {n : ℕ} (l : Fin n → K)
    (P : Fin n → X), (∀ i, 0 ≤ l i) → ∑ i, l i = 1 → (∀ i, P i ∈ C) → average univ l P ∈ C
  | 0, l, P, _, h1, _ => absurd h1 (by simp)
  | n + 1, l, P, h0, h1, hP => by
    -- the last index, and the others
    let I : Finset (Fin (n + 1)) := univ.map Fin.castSuccEmb
    have hsum : ∑ i ∈ I, l i = ∑ i : Fin n, l i.castSucc := by simp [I]
    have h1' : ∑ i ∈ I, l i + l (Fin.last n) = 1 := by rw [hsum, ← Fin.sum_univ_castSucc, h1]
    have hnot : ∀ i, i ∉ I → i = Fin.last n := fun i hi => by
      by_contra h
      exact hi (mem_map.2 ⟨i.castPred h, mem_univ _, Fin.castSucc_castPred i h⟩)
    have hlast : Fin.last n ∉ I := by simp [I, Fin.castSucc_ne_last]
    by_cases hl1 : l (Fin.last n) = 1
    · -- the other weights are at least 0 and have the sum 0, so they are 0
      have h2 : ∑ i ∈ I, l i = 0 := by simpa [hl1] using h1'
      have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 h2
      rw [average_subset (subset_univ {Fin.last n}) l P fun i _ hi => h3 i (by
        by_contra h
        exact hi (mem_singleton.2 (hnot i h))), average_single _ _ hl1]
      exact hP _
    by_cases hl0 : l (Fin.last n) = 0
    · -- leave out the last point
      rw [average_subset (subset_univ I) l P fun i _ hi => by rw [hnot i hi, hl0], average_map]
      refine hC.average_mem _ _ (fun i => h0 _) ?_ fun i => hP _
      rw [hl0, add_zero, hsum] at h1'
      exact h1'
    · -- `m = 1 - l_n` is positive, and `M` is the average of the other points
      have hm : 0 ≤ ∑ i ∈ I, l i := sum_nonneg fun i _ => h0 i
      have hm0 : ∑ i ∈ I, l i ≠ 0 := fun h => hl1 (by simpa [h] using h1')
      obtain ⟨hab, hI, _, hgr⟩ := grouping_two P l h1 (I := I) (J := {Fin.last n})
        (disjoint_singleton_right.2 hlast)
        (fun i => or_iff_not_imp_left.2 fun hi => mem_singleton.2 (hnot i hi)) rfl
        (sum_singleton _ _).symm hm0 hl0
      rw [average_single (Fin.last n) _ (div_self hl0)] at hgr
      have hM : average I (fun i => l i / ∑ i ∈ I, l i) P ∈ C := by
        rw [average_map]
        refine hC.average_mem _ _ (fun i => div_nonneg (h0 _) hm) ?_ fun i => hP _
        rw [sum_map] at hI
        exact hI
      rw [hgr]
      exact hC _ hM _ (hP _) (average_mem_seg hm (h0 _) hab _ _)

/-- Step 2: the averages with weights at least 0 form a convex set. The point `(1 - t) P + t Q` is
the average of all `n + m` points with the weights `(1 - t) l_i` and `t m_j`. -/
theorem isConvex_hull (S : Set X) : IsConvex K (hull K S) := by
  rintro _ ⟨n, l, P, hl0, hl1, hP, rfl⟩ _ ⟨m, r, Q, hr0, hr1, hQ, rfl⟩ _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hs : ∑ i, Fin.append (fun i => (1 - t) * l i) (fun j => t * r j) i = 1 := by
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← mul_sum, hl1, hr1]
    ring
  refine ⟨n + m, Fin.append (fun i => (1 - t) * l i) (fun j => t * r j), Fin.append P Q,
    fun i => ?_, hs, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact mul_nonneg (sub_nonneg.2 ht1) (hl0 i)
    · rw [Fin.append_right]; exact mul_nonneg ht0 (hr0 j)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hP i
    · rw [Fin.append_right]; exact hQ j
  · -- compute from one origin `O`
    let O : X := Classical.arbitrary X
    change AffineMap.lineMap _ _ t = _
    rw [lineMap_from _ _ O, average_eq hl1 P O, average_eq hr1 Q O, average_eq hs _ O]
    simp only [pointFrom, vectorFrom, vadd_vsub, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, smul_sum, smul_smul]

omit [IsStrictOrderedRing K] in
/-- A point of `S` is an average of itself. -/
theorem subset_hull [ZeroLEOneClass K] (S : Set X) : S ⊆ hull K S := fun P hP =>
  ⟨1, fun _ => 1, fun _ => P, fun _ => zero_le_one, by simp, fun _ => hP,
    (average_single (0 : Fin 1) (fun _ => (1 : K)) rfl fun _ => P).symm⟩

/-- Step 3, the last claim of (b): the hull lies in every convex set that contains `S`. -/
theorem hull_subset {S C : Set X} (hC : IsConvex K C) (hS : S ⊆ C) : hull K S ⊆ C := by
  rintro _ ⟨n, l, P, h0, h1, hP, rfl⟩
  exact hC.average_mem l P h0 h1 fun i => hS (hP i)

omit [IsStrictOrderedRing K] in
/-- The hull of the empty set is empty: there is no average of no points. -/
theorem hull_empty : hull K (∅ : Set X) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨n, l, P, _, h1, hP, _⟩
  cases n with
  | zero => simp at h1
  | succ n => exact hP 0

variable (K X) in
/-- Certifies `geo.between.hull.proof`: part (a), part (b), and the hull of the empty set. -/
theorem certificate :
    (∀ C : Set X, IsConvex K C → ∀ (n : ℕ) (l : Fin n → K) (P : Fin n → X),
      (∀ i, 0 ≤ l i) → ∑ i, l i = 1 → (∀ i, P i ∈ C) → average univ l P ∈ C) ∧
    (∀ S : Set X, IsConvex K (hull K S) ∧ S ⊆ hull K S ∧
      ∀ C : Set X, IsConvex K C → S ⊆ C → hull K S ⊆ C) ∧
    hull K (∅ : Set X) = ∅ :=
  ⟨fun _ hC _ l P => hC.average_mem l P,
    fun S => ⟨isConvex_hull S, subset_hull S, fun _ => hull_subset⟩, hull_empty⟩

end Hull

end Arche.Lessons.First.G1Between.Hull
