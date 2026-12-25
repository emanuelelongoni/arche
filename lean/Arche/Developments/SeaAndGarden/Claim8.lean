import Arche.Lessons.First.G1Between.ClosedHull
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.between.wall.sea-and-garden`: the solution of the problem
"A machine that knows only one line".

`ℝⁿ` is `Fin n → ℝ`. A list of points `P_i` is marked by the set `blue` of the indices of the blue
points; the others are red.
-/

open Set

namespace Arche.Developments.SeaAndGarden.Claim8

open Arche.Lessons.First.G1Between.Separation (strict_standard)
open Arche.Lessons.First.G1Between.ClosedHull (hull_compact)

/-- The machine can succeed for the red points `R` and the blue points `B`: there is a hyperplane
`f = 0` with all red points on the open side `f < 0` and all blue ones on the open side `f > 0`. -/
def Succeeds {n : ℕ} (R B : Set (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ P Q, f P ≠ f Q) ∧ (∀ P ∈ R, f P < 0) ∧ ∀ P ∈ B, 0 < f P

/-- Part 1, first half: the open sides are convex, so they contain the hulls. -/
theorem hulls_disjoint {n : ℕ} {R B : Set (Fin n → ℝ)} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hR : ∀ P ∈ R, f P < 0) (hB : ∀ P ∈ B, 0 < f P) :
    (∀ P ∈ convexHull ℝ R, f P < 0) ∧ (∀ P ∈ convexHull ℝ B, 0 < f P) ∧
      convexHull ℝ R ∩ convexHull ℝ B = ∅ := by
  have h1 : convexHull ℝ R ⊆ f ⁻¹' Iio 0 :=
    convexHull_min hR ((convex_Iio (0 : ℝ)).affine_preimage f)
  have h2 : convexHull ℝ B ⊆ f ⁻¹' Ioi 0 :=
    convexHull_min hB ((convex_Ioi (0 : ℝ)).affine_preimage f)
  exact ⟨h1, h2, eq_empty_of_forall_notMem fun P hP =>
    lt_asymm (show f P < 0 from h1 hP.1) (h2 hP.2)⟩

/-- Part 1. -/
theorem succeeds_iff {n : ℕ} {R B : Set (Fin n → ℝ)} (fR : R.Finite) (fB : B.Finite)
    (nR : R.Nonempty) (nB : B.Nonempty) :
    Succeeds R B ↔ convexHull ℝ R ∩ convexHull ℝ B = ∅ := by
  constructor
  · rintro ⟨f, -, hR, hB⟩
    exact (hulls_disjoint f hR hB).2.2
  · intro d
    obtain ⟨f, hf, h1, h2⟩ := strict_standard (convex_convexHull ℝ R) (convex_convexHull ℝ B)
      nR.convexHull nB.convexHull d (hull_compact fR.isCompact).isClosed (hull_compact fB.isCompact)
    exact ⟨f, hf, fun P hP => h1 P (subset_convexHull ℝ R hP),
      fun P hP => h2 P (subset_convexHull ℝ B hP)⟩

/-- Part 2: the point `(1/2, 1/2)` is in both hulls. -/
theorem square : ![1 / 2, 1 / 2] ∈ convexHull ℝ ({![0, 0], ![1, 1]} : Set (Fin 2 → ℝ)) ∧
    ![1 / 2, 1 / 2] ∈ convexHull ℝ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  rw [convexHull_pair, convexHull_pair]
  constructor
  all_goals
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i; fin_cases i <;> norm_num

/-- `n + 1` points of `ℝⁿ` lie in no smaller flat exactly if they are affinely independent. -/
theorem span_iff {n : ℕ} (P : Fin (n + 1) → Fin n → ℝ) :
    affineSpan ℝ (range P) = ⊤ ↔ AffineIndependent ℝ P := by
  constructor
  · intro h
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ P (n := n) (by simp), ← direction_affineSpan,
      h, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
  · intro h
    rw [h.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp

open Classical in
/-- Part 3: the sum of the blue barycentric coordinates minus the sum of the red ones. -/
theorem frame_function {n : ℕ} {P : Fin (n + 1) → Fin n → ℝ} (hP : AffineIndependent ℝ P)
    (blue : Set (Fin (n + 1))) :
    ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
      (∀ (Q : Fin n → ℝ) (l : Fin (n + 1) → ℝ), ∑ i, l i = 1 → ∑ i, l i • P i = Q →
        f Q = ∑ i with i ∈ blue, l i - ∑ i with i ∉ blue, l i) ∧
      (∀ i ∈ blue, f (P i) = 1) ∧ ∀ i ∉ blue, f (P i) = -1 := by
  let b : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ) := ⟨P, hP, (span_iff P).2 hP⟩
  have hf : ∀ (Q : Fin n → ℝ) (l : Fin (n + 1) → ℝ), ∑ i, l i = 1 → ∑ i, l i • P i = Q →
      (∑ i with i ∈ blue, b.coord i - ∑ i with i ∉ blue, b.coord i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) Q =
        ∑ i with i ∈ blue, l i - ∑ i with i ∉ blue, l i := by
    intro Q l h1 hQ
    have hl : ∀ i, b.coord i Q = l i := fun i => by
      rw [← hQ, ← Finset.affineCombination_eq_linear_combination _ P l h1]
      exact b.coord_apply_combination_of_mem (Finset.mem_univ i) h1
    have app : ∀ (s : Finset (Fin (n + 1))),
        (∑ i ∈ s, b.coord i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) Q = ∑ i ∈ s, b.coord i Q := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
        Pi.add_apply, ih]
    rw [FunLike.coe_sub, Pi.sub_apply, app, app]
    simp only [hl]
  have hv : ∀ i, (∑ j, (Pi.single i 1 : Fin (n + 1) → ℝ) j = 1) ∧
      ∑ j, (Pi.single i 1 : Fin (n + 1) → ℝ) j • P j = P i := fun i => by
    simp [Pi.single_apply, ite_smul]
  refine ⟨_, hf, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hf _ _ (hv i).1 (hv i).2]
    simp [Pi.single_apply, hi]
  · rw [hf _ _ (hv i).1 (hv i).2]
    simp [Pi.single_apply, hi]

/-- Part 4: a relation between `n + 2` points. -/
theorem exists_relation {n : ℕ} (P : Fin (n + 2) → Fin n → ℝ) :
    ∃ c : Fin (n + 2) → ℝ, c ≠ 0 ∧ ∑ i, c i = 0 ∧ ∑ i, c i • P i = 0 := by
  have hnot : ¬ LinearIndependent ℝ fun i : Fin (n + 1) => P i.succ - P 0 := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨Fin.cons (-∑ i, g i) g, fun h => hi (by simpa using congrFun h i.succ),
    by simp [Fin.sum_univ_succ], ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, neg_smul]
  rw [neg_add_eq_sub]
  exact hg

/-- Part 4: the common point of the two hulls, for the marking by the signs of the numbers `c_i`. -/
theorem common_point {n : ℕ} {P : Fin (n + 2) → Fin n → ℝ} {c : Fin (n + 2) → ℝ} (h0 : c ≠ 0)
    (h1 : ∑ i, c i = 0) (hP : ∑ i, c i • P i = 0) :
    (∃ i, 0 < c i) ∧ (∃ i, c i < 0) ∧ 0 < ∑ i with 0 < c i, c i ∧
    ∑ i with 0 < c i, (c i / ∑ j with 0 < c j, c j) • P i =
      ∑ i with c i < 0, (-c i / ∑ j with 0 < c j, c j) • P i ∧
    ∑ i with 0 < c i, (c i / ∑ j with 0 < c j, c j) • P i ∈
      convexHull ℝ (P '' {i | 0 < c i}) ∩ convexHull ℝ (P '' {i | c i < 0}) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  obtain ⟨p, -, hp⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero c h1 ⟨k, Finset.mem_univ k, hk⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun i => -c i)
    (by simp [h1]) ⟨k, Finset.mem_univ k, neg_ne_zero.2 hk⟩
  have hs : 0 < ∑ i with 0 < c i, c i :=
    Finset.sum_pos (fun i hi => (Finset.mem_filter.1 hi).2) ⟨p, by simpa using hp⟩
  -- a sum over all indices is the sum over the positive and over the negative `c_i`
  have split : ∀ {W : Type} [AddCommGroup W] (g : Fin (n + 2) → W), (∀ i, c i = 0 → g i = 0) →
      ∑ i, g i = ∑ i with 0 < c i, g i + ∑ i with c i < 0, g i := by
    intro W _ g hg
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < c i) g]
    congr 1
    refine (Finset.sum_subset (fun i hi => ?_) fun i hi hi' => hg i ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.not_gt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hi'
      exact le_antisymm hi hi'
  rw [split c fun i h => h] at h1
  rw [split (fun i => c i • P i) fun i h => by simp [h]] at hP
  set s := ∑ i with 0 < c i, c i
  have e : ∑ i with 0 < c i, (c i / s) • P i = ∑ i with c i < 0, (-c i / s) • P i := by
    simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, neg_smul, Finset.sum_neg_distrib]
    rw [eq_neg_of_add_eq_zero_left hP]
  refine ⟨⟨p, hp⟩, ⟨q, neg_pos.1 hq⟩, hs, e, ?_, ?_⟩
  · refine (convex_convexHull ℝ _).sum_mem (fun i hi => ?_) ?_ fun i hi => ?_
    · exact div_nonneg (Finset.mem_filter.1 hi).2.le hs.le
    · rw [← Finset.sum_div, div_self hs.ne']
    · exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
  · rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i hi => ?_) ?_ fun i hi => ?_
    · exact div_nonneg (neg_nonneg.2 (Finset.mem_filter.1 hi).2.le) hs.le
    · rw [← Finset.sum_div, Finset.sum_neg_distrib, ← eq_neg_of_add_eq_zero_left h1, div_self hs.ne']
    · exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

/-- There are `n + 1` points of `ℝⁿ` that lie in no smaller flat. -/
theorem exists_frame (n : ℕ) : ∃ P : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ P := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (n + 1)) (k := ℝ)
    (P := Fin n → ℝ) (by simp)
  exact ⟨b, b.ind⟩

/-- Part 3: the machine can succeed for `n + 1` such points and every marking with both colours. -/
theorem good_marking {n : ℕ} {P : Fin (n + 1) → Fin n → ℝ} (hP : AffineIndependent ℝ P)
    {blue : Set (Fin (n + 1))} (nb : blue.Nonempty) (nr : blueᶜ.Nonempty) :
    Succeeds (P '' blueᶜ) (P '' blue) := by
  obtain ⟨f, -, h1, h2⟩ := frame_function hP blue
  refine ⟨f, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := nb
    obtain ⟨j, hj⟩ := nr
    exact ⟨P i, P j, by rw [h1 i hi, h2 j hj]; norm_num⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [h2 i hi]; norm_num
  · rintro _ ⟨i, hi, rfl⟩
    rw [h1 i hi]; norm_num

/-- Part 4: a marking of `n + 2` points for which the machine cannot succeed. -/
theorem bad_marking {n : ℕ} (P : Fin (n + 2) → Fin n → ℝ) :
    ∃ blue : Set (Fin (n + 2)), blue.Nonempty ∧ blueᶜ.Nonempty ∧
      (convexHull ℝ (P '' blueᶜ) ∩ convexHull ℝ (P '' blue)).Nonempty ∧
      ¬ Succeeds (P '' blueᶜ) (P '' blue) := by
  obtain ⟨c, h0, h1, h2⟩ := exists_relation P
  have key : {i | c i < 0} ⊆ {i | 0 < c i}ᶜ := fun i hi =>
    not_lt.2 (le_of_lt (show c i < 0 from hi))
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, -, -, m1, m2⟩ := common_point h0 h1 h2
  have ne : (convexHull ℝ (P '' {i | 0 < c i}ᶜᶜ) ∩
      convexHull ℝ (P '' {i | 0 < c i}ᶜ)).Nonempty :=
    ⟨_, by rwa [compl_compl], convexHull_mono (image_mono key) m2⟩
  refine ⟨{i | 0 < c i}ᶜ, ⟨q, key hq⟩, ⟨p, by simpa using hp⟩, ne, ?_⟩
  rintro ⟨f, -, hR, hB⟩
  exact ne.ne_empty (hulls_disjoint f hR hB).2.2

/-- One can mark longer lists so that the machine cannot succeed, too: mark `n + 2` of the points in this way and the others red. -/
theorem longer {n m : ℕ} (hm : n + 2 ≤ m) (P : Fin m → Fin n → ℝ) :
    ∃ blue : Set (Fin m), blue.Nonempty ∧ blueᶜ.Nonempty ∧
      ¬ Succeeds (P '' blueᶜ) (P '' blue) := by
  have hi := Fin.castLE_injective hm
  obtain ⟨blue, nb, ⟨r, hr⟩, -, hs⟩ := bad_marking (P ∘ Fin.castLE hm)
  refine ⟨Fin.castLE hm '' blue, nb.image _, ⟨Fin.castLE hm r, fun h' => hr ?_⟩, ?_⟩
  · exact hi.mem_set_image.1 h'
  · rintro ⟨f, hf, h1, h2⟩
    refine hs ⟨f, hf, ?_, ?_⟩
    · rintro _ ⟨i, hib, rfl⟩
      exact h1 _ ⟨_, fun h' => hib (hi.mem_set_image.1 h'), rfl⟩
    · rintro _ ⟨i, hib, rfl⟩
      exact h2 _ ⟨_, ⟨i, hib, rfl⟩, rfl⟩

open Classical in
/-- The claim `m8`. -/
theorem certificate (n : ℕ) :
    -- 1. for finite sets, not empty, the machine can succeed exactly if the hulls are disjoint
    (∀ R B : Set (Fin n → ℝ), R.Finite → B.Finite → R.Nonempty → B.Nonempty →
      (Succeeds R B ↔ convexHull ℝ R ∩ convexHull ℝ B = ∅)) ∧
    -- 2. the square: `(1/2, 1/2)` is in both hulls, and the machine cannot succeed
    (![1 / 2, 1 / 2] ∈ convexHull ℝ ({![0, 0], ![1, 1]} : Set (Fin 2 → ℝ)) ∧
      ![1 / 2, 1 / 2] ∈ convexHull ℝ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ∧
      ¬ Succeeds {![0, 0], ![1, 1]} {![1, 0], ![0, 1]}) ∧
    -- 3. `n + 1` points lie in no smaller flat exactly if they are affinely independent
    (∀ P : Fin (n + 1) → Fin n → ℝ, affineSpan ℝ (range P) = ⊤ ↔ AffineIndependent ℝ P) ∧
    -- then every point `Q` has exactly one list of weights `l`, ...
    (∀ P : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ P →
      (∀ Q, ∃! l : Fin (n + 1) → ℝ, ∑ i, l i = 1 ∧ ∑ i, l i • P i = Q) ∧
      ∀ blue : Set (Fin (n + 1)), blue.Nonempty → blueᶜ.Nonempty →
        -- ... the blue weights minus the red ones are an affine function with the values 1 and -1,
        (∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
          (∀ (Q : Fin n → ℝ) (l : Fin (n + 1) → ℝ), ∑ i, l i = 1 → ∑ i, l i • P i = Q →
            f Q = ∑ i with i ∈ blue, l i - ∑ i with i ∉ blue, l i) ∧
          (∀ i ∈ blue, f (P i) = 1) ∧ ∀ i ∉ blue, f (P i) = -1) ∧
        -- and the machine can succeed
        Succeeds (P '' blueᶜ) (P '' blue)) ∧
    -- 4. any `n + 2` points of `ℝⁿ` satisfy a relation, ...
    (∀ P : Fin (n + 2) → Fin n → ℝ,
      (∃ c : Fin (n + 2) → ℝ, c ≠ 0 ∧ ∑ i, c i = 0 ∧ ∑ i, c i • P i = 0) ∧
      -- ... for each relation both signs occur, and the point of the solution is in both hulls,
      (∀ c : Fin (n + 2) → ℝ, c ≠ 0 → ∑ i, c i = 0 → ∑ i, c i • P i = 0 →
        (∃ i, 0 < c i) ∧ (∃ i, c i < 0) ∧ 0 < ∑ i with 0 < c i, c i ∧
        ∑ i with 0 < c i, (c i / ∑ j with 0 < c j, c j) • P i =
          ∑ i with c i < 0, (-c i / ∑ j with 0 < c j, c j) • P i ∧
        ∑ i with 0 < c i, (c i / ∑ j with 0 < c j, c j) • P i ∈
          convexHull ℝ (P '' {i | 0 < c i}) ∩ convexHull ℝ (P '' {i | 0 < c i}ᶜ)) ∧
      -- and so there is a marking with both colours for which the machine cannot succeed
      ∃ blue : Set (Fin (n + 2)), blue.Nonempty ∧ blueᶜ.Nonempty ∧
        (convexHull ℝ (P '' blueᶜ) ∩ convexHull ℝ (P '' blue)).Nonempty ∧
        ¬ Succeeds (P '' blueᶜ) (P '' blue)) ∧
    -- for every list of more than `n + 1` points some marking with both colours fails, ...
    (∀ m : ℕ, n + 2 ≤ m → ∀ P : Fin m → Fin n → ℝ, ∃ blue : Set (Fin m), blue.Nonempty ∧
      blueᶜ.Nonempty ∧ ¬ Succeeds (P '' blueᶜ) (P '' blue)) ∧
    -- ... and `n + 1` is the largest number of points for which there is a list of so many points,
    -- all different, where the machine can succeed for every marking with both colours
    IsGreatest {m : ℕ | ∃ P : Fin m → Fin n → ℝ, Function.Injective P ∧
      ∀ blue : Set (Fin m), blue.Nonempty → blueᶜ.Nonempty →
        Succeeds (P '' blueᶜ) (P '' blue)} (n + 1) := by
  refine ⟨fun R B => succeeds_iff, ⟨square.1, square.2, ?_⟩, span_iff, fun P hP =>
    ⟨fun Q => ?_, fun blue nb nr => ?_⟩, fun P => ?_, fun m => longer, ?_, ?_⟩
  · rintro ⟨f, -, hR, hB⟩
    exact (hulls_disjoint f hR hB).2.2.le square
  · let b : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ) := ⟨P, hP, (span_iff P).2 hP⟩
    refine ⟨fun i => b.coord i Q, ⟨b.sum_coord_apply_eq_one Q,
      b.linear_combination_coord_eq_self Q⟩, ?_⟩
    rintro l ⟨h1, rfl⟩
    funext i
    rw [← Finset.affineCombination_eq_linear_combination _ P l h1]
    exact (b.coord_apply_combination_of_mem (Finset.mem_univ i) h1).symm
  · obtain ⟨f, hf, h1, h2⟩ := frame_function hP blue
    exact ⟨⟨f, hf, h1, h2⟩, good_marking hP nb nr⟩
  · refine ⟨exists_relation P, fun c h0 h1 h2 => ?_, bad_marking P⟩
    obtain ⟨a, b, s, e, m1, m2⟩ := common_point h0 h1 h2
    exact ⟨a, b, s, e, m1, convexHull_mono (image_mono fun i hi =>
    not_lt.2 (le_of_lt (show c i < 0 from hi))) m2⟩
  · obtain ⟨P, hP⟩ := exists_frame n
    exact ⟨P, hP.injective, fun blue => good_marking hP⟩
  · rintro m ⟨P, -, h⟩
    by_contra hm
    obtain ⟨blue, nb, nr, hs⟩ := longer (by omega) P
    exact hs (h blue nb nr)

end Arche.Developments.SeaAndGarden.Claim8
