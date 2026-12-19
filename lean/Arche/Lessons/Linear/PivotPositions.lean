import Mathlib
import Arche.Lessons.Linear.Pivots

set_option autoImplicit false

namespace Arche.Lessons.Linear.PivotPositions

open Arche.Pivots (Leads Reduced)

variable {K : Type*} [Field K] {m n : ℕ}

def rowSpace (R : Matrix (Fin m) (Fin n) K) : Set (Fin n → K) :=
  {v | ∃ c : Fin m → K, ∀ b, v b = ∑ i, c i * R i b}

def FirstAt (v : Fin n → K) (j : Fin n) : Prop :=
  v j ≠ 0 ∧ ∀ b < j, v b = 0

def positions (R : Matrix (Fin m) (Fin n) K) : Set (Fin n) :=
  {j | ∃ v ∈ rowSpace R, FirstAt v j}

def pivots (R : Matrix (Fin m) (Fin n) K) : Set (Fin n) :=
  {j | ∃ i, Leads R i j}

variable {R : Matrix (Fin m) (Fin n) K} {i k : Fin m} {j p : Fin n}
  {v : Fin n → K} {c : Fin m → K}

-- occurs: take the row itself with a single coefficient one.
lemma occurs (h : Leads R i j) : R i ∈ rowSpace R ∧ FirstAt (R i) j := by
  refine ⟨⟨fun a => if a = i then 1 else 0, fun b => ?_⟩, ?_, h.2.1⟩
  · simp [ite_mul]
  · rw [h.1 i, ite_eq_left rfl]
    exact one_ne_zero

-- later: the higher row has already started before the lower pivot.
lemma later (hi : Leads R i j) (hk : Leads R k p) (hik : i < k) : j < p := by
  obtain ⟨b, hbp, hb⟩ := hk.2.2 i hik
  exact lt_of_le_of_lt (le_of_not_gt fun h => hb (hi.2.1 b h)) hbp

-- least: discard zero rows as well as zero coefficients.
lemma least (hv : v ≠ 0) (sum : ∀ b, v b = ∑ a, c a * R a b) :
    ∃ i, R i ≠ 0 ∧ c i ≠ 0 ∧ ∀ k, R k ≠ 0 → c k ≠ 0 → i ≤ k := by
  classical
  let I := Finset.univ.filter fun a => R a ≠ 0 ∧ c a ≠ 0
  have ne : I.Nonempty := by
    by_contra empty
    apply hv
    funext b
    rw [sum]
    apply Finset.sum_eq_zero
    intro a ha
    by_cases h : R a = 0
    · simp [h]
    · have hc : c a = 0 := by
        by_contra hn
        exact empty ⟨a, Finset.mem_filter.mpr ⟨ha, h, hn⟩⟩
      rw [hc, zero_mul]
  obtain ⟨_, hr, hc⟩ := Finset.mem_filter.mp (I.min'_mem ne)
  exact ⟨I.min' ne, hr, hc, fun a ha ca =>
    I.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ca⟩)⟩

-- alone: through column j every other summand vanishes.
lemma alone (hR : Reduced R) (sum : ∀ b, v b = ∑ a, c a * R a b)
    (hi : Leads R i j) (minimal : ∀ k, R k ≠ 0 → c k ≠ 0 → i ≤ k) :
    ∀ b ≤ j, v b = c i * R i b := by
  intro b hb
  rw [sum]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro a _ hai
  by_cases ca : c a = 0
  · rw [ca, zero_mul]
  by_cases ha : R a = 0
  · simp [ha]
  obtain ⟨q, hq⟩ := (hR a).resolve_left (fun h => ha (funext h))
  have hia := lt_of_le_of_ne (minimal a ha ca) (Ne.symm hai)
  rw [hq.2.1 b (lt_of_le_of_lt hb (later hi hq hia)), mul_zero]

-- position: the entry at the pivot is the coefficient itself.
lemma position (R : Matrix (Fin m) (Fin n) K) (hR : Reduced R) :
    positions R = pivots R := by
  ext j
  constructor
  · rintro ⟨v, ⟨c, sum⟩, hj⟩
    have hv : v ≠ 0 := fun h => hj.1 (congrFun h j)
    obtain ⟨i, hr, hc, minimal⟩ := least hv sum
    obtain ⟨p, hp⟩ := (hR i).resolve_left (fun h => hr (funext h))
    have entry := alone hR sum hp minimal
    have first : FirstAt v p := by
      constructor
      · rw [entry p le_rfl, hp.1 i, ite_eq_left rfl, mul_one]
        exact hc
      · intro b hb
        rw [entry b hb.le, hp.2.1 b hb, mul_zero]
    have eq : j = p := le_antisymm
      (le_of_not_gt fun h => first.1 (hj.2 p h))
      (le_of_not_gt fun h => hj.1 (first.2 j h))
    exact ⟨i, eq.symm ▸ hp⟩
  · rintro ⟨i, hi⟩
    exact ⟨R i, occurs hi⟩

-- zero: a nonzero row supplies a pivot, and zero rows span just zero.
lemma zero (R : Matrix (Fin m) (Fin n) K) (hR : Reduced R) :
    (positions R = ∅ ↔ ∀ i j, R i j = 0) ∧
    ((∀ i j, R i j = 0) → rowSpace R = {0} ∧ pivots R = ∅) := by
  have empty (hz : ∀ i j, R i j = 0) : pivots R = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro j ⟨i, hi⟩
    exact (occurs hi).2.1 (hz i j)
  rw [position R hR]
  refine ⟨⟨?_, empty⟩, fun hz => ⟨?_, empty hz⟩⟩
  · intro he i
    apply (hR i).resolve_right
    rintro ⟨j, hj⟩
    have mem : j ∈ pivots R := ⟨i, hj⟩
    rw [he] at mem
    exact mem
  · ext v
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, sum⟩
      funext b
      simp [sum b, hz]
    · rintro rfl
      exact ⟨0, fun b => by simp⟩

-- recover: apply position twice, allowing different row counts.
lemma recover (R : Matrix (Fin m) (Fin n) K) (hR : Reduced R)
    (l : ℕ) (S : Matrix (Fin l) (Fin n) K) (hS : Reduced S)
    (same : rowSpace S = rowSpace R) : pivots S = pivots R := by
  rw [← position S hS, ← position R hR]
  unfold positions
  rw [same]

theorem firstPositions (R : Matrix (Fin m) (Fin n) K) (hR : Reduced R) :
    positions R = pivots R ∧
    ((positions R = ∅ ↔ ∀ i j, R i j = 0) ∧
      ((∀ i j, R i j = 0) → rowSpace R = {0} ∧ pivots R = ∅)) ∧
    (∀ l : ℕ, ∀ S : Matrix (Fin l) (Fin n) K,
      Reduced S → rowSpace S = rowSpace R → pivots S = pivots R) :=
  ⟨position R hR, zero R hR, recover R hR⟩

end Arche.Lessons.Linear.PivotPositions
