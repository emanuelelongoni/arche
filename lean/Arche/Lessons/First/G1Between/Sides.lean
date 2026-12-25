import Arche.Lessons.First.G1Affine.Frames
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false

/-!
Segments, convex sets and the two sides of a hyperplane, in an affine space `X` over any linearly
ordered field `K`.

An affine space with the direction `V` is Mathlib's `AddTorsor V X`, and an affine function is
Mathlib's `X →ᵃ[K] K`. From `G1Affine.Frames`: `IsCoord P R l` says that the weights `l` have the
sum 1 and that `R = l_0 P_0 + ... + l_n P_n`, computed from any origin.
-/

namespace Arche.Lessons.First.G1Between.Sides

open Arche.Developments.PointsWithoutOrigin.Claim2 (average average_indep)
open Arche.Lessons.First.G1Affine.Frames

section Definitions
variable (K : Type*) {V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddTorsor V X]

/-- The segment `[P, Q]`: the points `(1 - t) P + t Q = P + t (Q - P)` with `0 ≤ t ≤ 1`. -/
def segment (P Q : X) : Set X := {R | ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ R = AffineMap.lineMap P Q t}

/-- `C` is convex: it contains `[P, Q]` if it contains `P` and `Q`. -/
def IsConvex (C : Set X) : Prop := ∀ P ∈ C, ∀ Q ∈ C, segment K P Q ⊆ C

/-- The convex hull of `S`: the averages of finitely many points of `S` with weights at least 0. -/
def hull (S : Set X) : Set X :=
  {R | ∃ (m : ℕ) (Q : Fin (m + 1) → X) (l : Fin (m + 1) → K),
    (∀ j, Q j ∈ S) ∧ (∀ j, 0 ≤ l j) ∧ IsCoord Q R l}

/-- `H` is a hyperplane: the zeros of an affine function that is not constant. -/
def IsWall (H : Set X) : Prop :=
  ∃ f : X →ᵃ[K] K, (∃ A B, f A ≠ f B) ∧ H = {P | f P = 0}

variable {K}

/-- `P` and `Q` lie on the same open side of `{f = 0}`. -/
def SameSide (f : X →ᵃ[K] K) (P Q : X) : Prop := (0 < f P ∧ 0 < f Q) ∨ (f P < 0 ∧ f Q < 0)

/-- `P` and `Q` lie on different open sides of `{f = 0}`. -/
def DifferentSides (f : X →ᵃ[K] K) (P Q : X) : Prop :=
  (0 < f P ∧ f Q < 0) ∨ (f P < 0 ∧ 0 < f Q)

end Definitions

section Averages
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- An average with weights of sum 1 may be computed from one origin. -/
theorem isCoord_of_origin {n : ℕ} {P : Fin (n + 1) → X} {R : X} {l : Fin (n + 1) → K}
    (hl : ∑ i, l i = 1) (O : X) (h : R = average l P O) : IsCoord P R l :=
  ⟨hl, fun O' => h.trans (average_indep hl P O O')⟩

/-- The point `P + t (Q - P)` is the average `(1 - t) P + t Q`. -/
theorem isCoord_lineMap (P Q : X) {s t : K} (h : s + t = 1) :
    IsCoord ![P, Q] (AffineMap.lineMap P Q t) ![s, t] := by
  refine isCoord_iff.2 ⟨by simpa [Fin.sum_univ_two] using h, ?_⟩
  simp [AffineMap.lineMap_apply]

end Averages

section Crossing
variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The idea: `f((1 - t) P + t Q) = (1 - t) f(P) + t f(Q)`. -/
theorem apply_segment (f : X →ᵃ[K] K) (P Q : X) (t : K) :
    f (AffineMap.lineMap P Q t) = (1 - t) * f P + t * f Q := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  ring

/-- Step 1 for an open side: one of the two terms is positive. -/
theorem convex_pos (f : X →ᵃ[K] K) : IsConvex K {P | 0 < f P} := by
  rintro P hP Q hQ _ ⟨t, h0, h1, rfl⟩
  change 0 < f _
  rw [apply_segment]
  rcases h0.eq_or_lt with rfl | h
  · simpa using hP
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (le_of_lt hP)) (mul_pos h hQ)

/-- Step 1 for a closed side. -/
theorem convex_nonneg (f : X →ᵃ[K] K) : IsConvex K {P | 0 ≤ f P} := by
  rintro P hP Q hQ _ ⟨t, h0, h1, rfl⟩
  change 0 ≤ f _
  rw [apply_segment]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) hP) (mul_nonneg h0 hQ)

/-- Step 1 for the other open side: use `-f`. -/
theorem convex_neg (f : X →ᵃ[K] K) : IsConvex K {P | f P < 0} := by
  simpa using convex_pos (-f)

theorem convex_nonpos (f : X →ᵃ[K] K) : IsConvex K {P | f P ≤ 0} := by
  simpa using convex_nonneg (-f)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Step 2: on the line `AB` the function takes every value. -/
theorem takes_every_value {f : X →ᵃ[K] K} (hf : ∃ A B, f A ≠ f B) (c : K) : ∃ R, f R = c := by
  obtain ⟨A, B, h⟩ := hf
  have h' : f B - f A ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨AffineMap.lineMap A B ((c - f A) / (f B - f A)), ?_⟩
  rw [apply_segment]
  field_simp
  ring

/-- Step 3. -/
theorem same_side {f : X →ᵃ[K] K} {P Q : X} (h : SameSide f P Q) :
    segment K P Q ∩ {R | f R = 0} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun R ⟨hR, h0⟩ => ?_
  rcases h with h | h
  · exact (convex_pos f P h.1 Q h.2 hR).ne' h0
  · exact (convex_neg f P h.1 Q h.2 hR).ne h0

/-- Step 4. -/
theorem different_sides {f : X →ᵃ[K] K} {P Q : X} (h : DifferentSides f P Q) :
    ∃ R, IsCoord ![P, Q] R ![f Q / (f Q - f P), -f P / (f Q - f P)] ∧
      segment K P Q ∩ {R | f R = 0} = {R} := by
  have hd : f Q - f P ≠ 0 := by
    rcases h with h | h
    · exact (by linarith [h.1, h.2] : f Q - f P < 0).ne
    · exact (by linarith [h.1, h.2] : 0 < f Q - f P).ne'
  -- the two weights have the sum 1 and are positive
  have hs : f Q / (f Q - f P) + -f P / (f Q - f P) = 1 := by
    rw [← add_div, ← sub_eq_add_neg, div_self hd]
  have hpos : 0 < f Q / (f Q - f P) ∧ 0 < -f P / (f Q - f P) := by
    rcases h with h | h
    · exact ⟨div_pos_of_neg_of_neg h.2 (by linarith [h.1, h.2]),
        div_pos_of_neg_of_neg (by linarith [h.1]) (by linarith [h.1, h.2])⟩
    · exact ⟨div_pos h.2 (by linarith [h.1, h.2]),
        div_pos (by linarith [h.1]) (by linarith [h.1, h.2])⟩
  -- the equation for `t` has exactly one solution
  have ht : ∀ t : K, (1 - t) * f P + t * f Q = 0 ↔ t = -f P / (f Q - f P) := fun t => by
    rw [eq_div_iff hd]
    constructor <;> intro h <;> linear_combination h
  refine ⟨_, isCoord_lineMap P Q hs, Set.ext fun R => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t, -, -, rfl⟩, h0⟩
    rw [Set.mem_ofPred_eq, apply_segment, ht] at h0
    rw [h0]; rfl
  · rintro rfl
    exact ⟨⟨_, hpos.2.le, by linarith [hpos.1], rfl⟩, (apply_segment f P Q _).trans ((ht _).2 rfl)⟩

omit [IsStrictOrderedRing K] in
/-- Two points outside `H` lie on the same side or on different sides. -/
theorem same_or_different {f : X →ᵃ[K] K} {P Q : X} (hP : f P ≠ 0) (hQ : f Q ≠ 0) :
    SameSide f P Q ∨ DifferentSides f P Q := by
  rcases hP.lt_or_gt with h | h <;> rcases hQ.lt_or_gt with h' | h' <;>
    simp [SameSide, DifferentSides, h, h']

/-- The segment meets `H` exactly when the points lie on different sides. -/
theorem meets_iff {f : X →ᵃ[K] K} {P Q : X} (hP : f P ≠ 0) (hQ : f Q ≠ 0) :
    (segment K P Q ∩ {R | f R = 0}).Nonempty ↔ DifferentSides f P Q := by
  constructor
  · intro h
    refine (same_or_different hP hQ).resolve_left fun hs => ?_
    rw [same_side hs] at h
    exact Set.not_nonempty_empty h
  · intro h
    obtain ⟨R, -, hR⟩ := different_sides h
    exact hR ▸ Set.singleton_nonempty R

theorem sameSide_iff {f : X →ᵃ[K] K} {P Q : X} (hP : f P ≠ 0) (hQ : f Q ≠ 0) :
    SameSide f P Q ↔ segment K P Q ∩ {R | f R = 0} = ∅ := by
  refine ⟨same_side, fun h => (same_or_different hP hQ).resolve_right fun hd => ?_⟩
  exact Set.ne_empty_iff_nonempty.2 ((meets_iff hP hQ).2 hd) h

/-- Certifies `geo.between.crossing.proof`. -/
theorem crossing (f : X →ᵃ[K] K) (hf : ∃ A B, f A ≠ f B) :
    -- (a) the open and the closed sides are convex, and the open sides are not empty
    ((IsConvex K {P | 0 < f P} ∧ IsConvex K {P | f P < 0} ∧
        IsConvex K {P | 0 ≤ f P} ∧ IsConvex K {P | f P ≤ 0}) ∧
      {P | 0 < f P}.Nonempty ∧ {P | f P < 0}.Nonempty) ∧
    -- (b) let `P` and `Q` be points outside `H`
    (∀ P Q, f P ≠ 0 → f Q ≠ 0 →
      (SameSide f P Q → segment K P Q ∩ {R | f R = 0} = ∅) ∧
      -- otherwise the only common point is the average with the weights of the statement
      (¬ SameSide f P Q → ∃ R, IsCoord ![P, Q] R ![f Q / (f Q - f P), -f P / (f Q - f P)] ∧
        segment K P Q ∩ {R | f R = 0} = {R})) ∧
    -- the last sentence: another function with the same zeros gives the same sides
    ∀ g : X →ᵃ[K] K, {R | g R = 0} = {R | f R = 0} → ∀ P Q, f P ≠ 0 → f Q ≠ 0 →
      (SameSide g P Q ↔ SameSide f P Q) := by
  refine ⟨⟨⟨convex_pos f, convex_neg f, convex_nonneg f, convex_nonpos f⟩, ?_, ?_⟩,
    fun P Q hP hQ => ⟨same_side, fun h =>
      different_sides ((same_or_different hP hQ).resolve_left h)⟩, fun g hg P Q hP hQ => ?_⟩
  · obtain ⟨R, hR⟩ := takes_every_value hf 1
    exact ⟨R, by simp [hR]⟩
  · obtain ⟨R, hR⟩ := takes_every_value hf (-1)
    exact ⟨R, by simp [hR]⟩
  · have h : ∀ R, f R ≠ 0 → g R ≠ 0 := fun R hR h0 => hR (hg.subset h0)
    rw [sameSide_iff (h P hP) (h Q hQ), sameSide_iff hP hQ, hg]

end Crossing

section Hull
variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X]

open Classical in
/-- The hull of the points `P_i` with `i ∈ s` consists of the averages of the `P_i` with weights at
least 0 that are 0 for `i ∉ s`. If a point is used several times, its weights are added. -/
theorem mem_hull_image {n : ℕ} (P : Fin (n + 1) → X) (s : Set (Fin (n + 1))) (R : X) :
    R ∈ hull K (P '' s) ↔
      ∃ l : Fin (n + 1) → K, (∀ i, 0 ≤ l i) ∧ (∀ i, i ∉ s → l i = 0) ∧ IsCoord P R l := by
  constructor
  · rintro ⟨m, Q, l, hQ, hl, h1, hR⟩
    choose g hg hgQ using hQ
    have hsum : ∑ i, ∑ j, (if g j = i then l j else 0) = 1 := by
      rw [Finset.sum_comm]; simpa using h1
    refine ⟨fun i => ∑ j, if g j = i then l j else 0,
      fun i => Finset.sum_nonneg fun j _ => ?_, fun i hi => Finset.sum_eq_zero fun j _ => ?_,
      hsum, fun O => ?_⟩
    · split_ifs
      · exact hl j
      · exact le_rfl
    · have h : g j ≠ i := fun h => hi (h ▸ hg j)
      simp [h]
    · rw [hR O]
      simp only [average, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [hgQ]
  · rintro ⟨l, hl, hs, h1, hR⟩
    -- there is an index `a ∈ s`; put `P_a` in the places outside `s`
    obtain ⟨a, ha⟩ : ∃ a, a ∈ s := by
      by_contra h
      push Not at h
      simp [fun i => hs i (h i)] at h1
    refine ⟨n, fun i => if i ∈ s then P i else P a, l, fun i => ?_, hl, h1, fun O => ?_⟩
    · dsimp only
      split_ifs with h
      · exact ⟨i, h, rfl⟩
      · exact ⟨a, ha, rfl⟩
    · rw [hR O]
      unfold average
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ s
      · simp [h]
      · simp [h, hs i h]

end Hull

end Arche.Lessons.First.G1Between.Sides
