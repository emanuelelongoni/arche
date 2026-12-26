import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! A disc and a square, cut into two parts each (`set.match.eg-disc-and-square`).
The plane is `ℂ`: the point `(x, y)` is `x + iy`. -/

namespace Arche.Lessons.Next.N8Sizes.DiscSquare

open Set MeasureTheory
open scoped Pointwise ENNReal

/-- The square `[-1,1] × [-1,1]`. -/
def S : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1}

/-- The disc of all points at distance at most `1` from `0`. -/
def D : Set ℂ := {z | dist z 0 ≤ 1}

/-- The factor `c = 1/√2`. -/
noncomputable def c : ℝ := 1 / √2

theorem c_pos : 0 < c := by unfold c; positivity

theorem c_sq : c ^ 2 = 1 / 2 := by
  rw [c, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem c_lt_one : c < 1 := by
  have := c_sq
  have := c_pos
  nlinarith

theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem mem_D {z : ℂ} : z ∈ D ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [← norm_sq, D, mem_ofPred_eq, dist_zero_right]
  exact (sq_le_one_iff₀ (norm_nonneg z)).symm

theorem mem_S {z : ℂ} : z ∈ S ↔ z.re ^ 2 ≤ 1 ∧ z.im ^ 2 ≤ 1 := by
  rw [S, mem_ofPred_eq, sq_le_one_iff_abs_le_one, sq_le_one_iff_abs_le_one]

/-- `D ⊆ S`. -/
theorem D_sub_S : D ⊆ S := by
  intro z hz
  rw [mem_D] at hz
  rw [mem_S]
  constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- `cS ⊆ D`. -/
theorem cS_sub_D : c • S ⊆ D := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_S] at hz
  rw [mem_D]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_pow, c_sq]
  linarith [hz.1, hz.2]

/-- The corners of the smaller square have the distance `1` from `0`. -/
theorem corners {z : ℂ} (h1 : |z.re| = 1) (h2 : |z.im| = 1) : dist (c • z) 0 = 1 := by
  have e : ‖c • z‖ ^ 2 = 1 := by
    rw [norm_sq]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_pow, c_sq]
    rw [← sq_abs z.re, ← sq_abs z.im, h1, h2]; norm_num
  rw [dist_zero_right]
  nlinarith [norm_nonneg (c • z)]

/-- The descending sequence `S ⊇ D ⊇ cS ⊇ cD ⊇ …`. -/
theorem descending (n : ℕ) : c ^ (n + 1) • S ⊆ c ^ n • D ∧ c ^ n • D ⊆ c ^ n • S := by
  refine ⟨?_, smul_set_mono D_sub_S⟩
  rw [pow_succ, mul_smul]
  exact smul_set_mono cS_sub_D

theorem S_anti : Antitone fun n : ℕ => c ^ n • S :=
  antitone_nat_of_succ_le fun n => (descending n).1.trans (descending n).2

theorem zero_mem_D : (0 : ℂ) ∈ D := by rw [mem_D]; simp

/-- Only the point `0` lies in all these sets. -/
theorem only_zero : (⋂ n : ℕ, c ^ n • S ∩ c ^ n • D) = {0} := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_iInter] at hx
    have hb : ∀ n : ℕ, ‖x‖ ≤ c ^ n := by
      intro n
      obtain ⟨y, hy, rfl⟩ := (hx n).2
      have hy' : ‖y‖ ≤ 1 := by simpa [D] using hy
      change ‖(c ^ n) • y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (pow_pos c_pos n).le]
      exact mul_le_of_le_one_right (pow_pos c_pos n).le hy'
    have h0 : ‖x‖ ≤ 0 := ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one c_pos.le c_lt_one) hb
    exact norm_le_zero_iff.1 h0
  · rintro _ rfl
    exact mem_iInter.2 fun n =>
      ⟨⟨0, D_sub_S zero_mem_D, smul_zero _⟩, ⟨0, zero_mem_D, smul_zero _⟩⟩

/-- `A`: the round segments `cⁿ(D \ cS)` in all sizes. -/
noncomputable def A : Set ℂ := ⋃ n : ℕ, c ^ n • (D \ c • S)

/-- `B`: the corners `cⁿ(S \ D)` in all sizes, and the point `0`. -/
noncomputable def B : Set ℂ := (⋃ n : ℕ, c ^ n • (S \ D)) ∪ {0}

theorem segment_eq (n : ℕ) : c ^ n • (D \ c • S) = c ^ n • D \ c ^ (n + 1) • S := by
  rw [smul_set_sdiff₀ (pow_pos c_pos n).ne', smul_smul, ← pow_succ]

theorem corner_eq (n : ℕ) : c ^ n • (S \ D) = c ^ n • S \ c ^ n • D :=
  smul_set_sdiff₀ (pow_pos c_pos n).ne'

/-- A segment and a corner have no common point. -/
theorem piece_disjoint (n m : ℕ) : Disjoint (c ^ n • (D \ c • S)) (c ^ m • (S \ D)) := by
  rw [segment_eq, corner_eq, disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases le_or_gt m n with h | h
  · rcases h.eq_or_lt with rfl | h
    · exact h4 h1
    · exact h4 ((descending m).1 (S_anti (show m + 1 ≤ n from h) ((descending n).2 h1)))
  · exact h2 (S_anti (show n + 1 ≤ m from h) h3)

/-- `A` and `B` are disjoint. -/
theorem A_disj_B : Disjoint A B := by
  rw [A, B, disjoint_union_right]
  refine ⟨disjoint_iUnion_left.2 fun n => disjoint_iUnion_right.2 fun m => piece_disjoint n m, ?_⟩
  rw [disjoint_singleton_right, mem_iUnion]
  rintro ⟨n, hn⟩
  rw [segment_eq] at hn
  exact hn.2 ⟨0, D_sub_S zero_mem_D, smul_zero _⟩

/-- `S = A ∪ B`: a point other than `0` leaves the sequence somewhere, on a segment or a corner. -/
theorem S_eq : S = A ∪ B := by
  classical
  apply Subset.antisymm
  · intro x hx
    by_cases h0 : x = 0
    · exact Or.inr (Or.inr h0)
    have hex : ∃ n : ℕ, x ∉ c ^ n • D := by
      by_contra h
      push Not at h
      exact h0 (only_zero.subset (mem_iInter.2 fun n => ⟨(descending n).2 (h n), h n⟩))
    -- the first disc that does not contain `x`
    have hn := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · refine Or.inr (Or.inl (mem_iUnion.2 ⟨0, ?_⟩))
      rw [h] at hn
      rw [corner_eq]
      exact ⟨by simpa using hx, hn⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have hmD : x ∈ c ^ m • D := by
        by_contra h'
        have := Nat.find_min' hex h'
        omega
      rw [hm] at hn
      by_cases hS : x ∈ c ^ (m + 1) • S
      · refine Or.inr (Or.inl (mem_iUnion.2 ⟨m + 1, ?_⟩))
        rw [corner_eq]; exact ⟨hS, hn⟩
      · refine Or.inl (mem_iUnion.2 ⟨m, ?_⟩)
        rw [segment_eq]; exact ⟨hmD, hS⟩
  · have hS : ∀ n : ℕ, c ^ n • S ⊆ S := fun n => by simpa using S_anti (Nat.zero_le n)
    rintro x (hx | hx | rfl)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      rw [segment_eq] at hn
      exact hS n ((descending n).2 hn.1)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      rw [corner_eq] at hn
      exact hS n hn.1
    · exact D_sub_S zero_mem_D

/-- `cB` consists of the corners `cⁿ⁺¹(S \ D)` and the point `0`. -/
theorem cB_eq : c • B = (⋃ n : ℕ, c ^ (n + 1) • (S \ D)) ∪ {0} := by
  rw [B, smul_set_union, smul_set_iUnion, smul_set_singleton, smul_zero]
  simp only [smul_smul, ← pow_succ']

/-- `B` without the outermost corners is `cB`. -/
theorem B_without_corners : B \ (S \ D) = c • B := by
  rw [cB_eq]
  have hD : ∀ n : ℕ, c ^ (n + 1) • S ⊆ D := fun n =>
    (S_anti (show 1 ≤ n + 1 by omega)).trans (by simpa using cS_sub_D)
  apply Subset.antisymm
  · rintro x ⟨hx | hx, hn⟩
    · obtain ⟨n, h⟩ := mem_iUnion.1 hx
      cases n with
      | zero => exact (hn (by simpa using h)).elim
      | succ n => exact Or.inl (mem_iUnion.2 ⟨n, h⟩)
    · exact Or.inr hx
  · rintro x (hx | rfl)
    · obtain ⟨n, h⟩ := mem_iUnion.1 hx
      refine ⟨Or.inl (mem_iUnion.2 ⟨n + 1, h⟩), fun h' => h'.2 (hD n ?_)⟩
      rw [corner_eq] at h
      exact h.1
    · exact ⟨Or.inr rfl, fun h' => h'.2 zero_mem_D⟩

/-- `D = A ∪ cB`: one leaves out the outermost corners. -/
theorem D_eq : D = A ∪ c • B := by
  have h1 : D = S \ (S \ D) := by rw [sdiff_sdiff_right_self]; exact (inter_eq_right.2 D_sub_S).symm
  have h2 : A \ (S \ D) = A := by
    refine sdiff_eq_left.2 (disjoint_iUnion_left.2 fun n => ?_)
    simpa using piece_disjoint n 0
  calc D = (A ∪ B) \ (S \ D) := by rw [← S_eq]; exact h1
    _ = A ∪ c • B := by rw [union_sdiff_distrib, h2, B_without_corners]

theorem A_disj_cB : Disjoint A (c • B) :=
  A_disj_B.mono_right (B_without_corners ▸ sdiff_subset)

/-! ### The areas -/

theorem D_ball : D = Metric.closedBall 0 1 := rfl

theorem S_prod : S = Icc (-1) 1 ×ℂ Icc (-1) 1 := by
  ext z
  simp only [S, mem_ofPred_eq, abs_le, Complex.mem_reProdIm, mem_Icc]

theorem D_meas : MeasurableSet D := D_ball ▸ measurableSet_closedBall

theorem S_meas : MeasurableSet S := by
  have h : IsClosed S := S_prod ▸ isClosed_Icc.reProdIm isClosed_Icc
  exact h.measurableSet

theorem area_D : volume D = ENNReal.ofReal Real.pi := by
  rw [D_ball, Complex.volume_closedBall]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_nonneg]
  rfl

theorem area_S : volume S = ENNReal.ofReal 4 := by
  have h : S = Complex.measurableEquivRealProd ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [S_prod]; rfl
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The factor `c` halves areas. -/
theorem area_c (n : ℕ) (T : Set ℂ) : volume (c ^ n • T) = ENNReal.ofReal ((1 / 2) ^ n) * volume T := by
  rw [Measure.addHaar_smul, Complex.finrank_real_complex, ← pow_mul, mul_comm n 2, pow_mul, c_sq,
    abs_of_nonneg (by positivity)]

/-- Summing over all sizes: pieces `cⁿT` that are pairwise disjoint have together twice the area. -/
theorem area_sum {T : Set ℂ} (hT : MeasurableSet T) {a : ℝ} (ha : 0 ≤ a)
    (hv : volume T = ENNReal.ofReal a)
    (hd : Pairwise (Function.onFun Disjoint fun n : ℕ => c ^ n • T)) :
    volume (⋃ n : ℕ, c ^ n • T) = ENNReal.ofReal (2 * a) := by
  rw [measure_iUnion hd fun n => hT.const_smul₀ _]
  simp only [area_c, hv]
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * a := summable_geometric_two.mul_right a
  simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (1 / 2) ^ _ by positivity)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, tsum_mul_right,
    tsum_geometric_two]

theorem segments_disjoint :
    Pairwise (Function.onFun Disjoint fun n : ℕ => c ^ n • (D \ c • S)) := by
  refine (pairwise_disjoint_on _).2 fun m n h => ?_
  rw [segment_eq, segment_eq, disjoint_left]
  exact fun x h1 h2 => h1.2 (S_anti (show m + 1 ≤ n from h) ((descending n).2 h2.1))

theorem corners_disjoint :
    Pairwise (Function.onFun Disjoint fun n : ℕ => c ^ n • (S \ D)) := by
  refine (pairwise_disjoint_on _).2 fun m n h => ?_
  rw [corner_eq, corner_eq, disjoint_left]
  exact fun x h1 h2 => h1.2 ((descending m).1 (S_anti (show m + 1 ≤ n from h) h2.1))

/-- `A` has the area `2π - 4`. -/
theorem area_A : volume A = ENNReal.ofReal (2 * Real.pi - 4) := by
  have hcS : MeasurableSet (c • S) := S_meas.const_smul₀ _
  have h1 : volume (c • S) = ENNReal.ofReal 2 := by
    have := area_c 1 S
    rw [pow_one, pow_one, area_S, ← ENNReal.ofReal_mul (by norm_num)] at this
    rw [this]; norm_num
  have h : volume (D \ c • S) = ENNReal.ofReal (Real.pi - 2) := by
    rw [measure_sdiff cS_sub_D hcS.nullMeasurableSet (by rw [h1]; exact ENNReal.ofReal_ne_top),
      area_D, h1, ENNReal.ofReal_sub _ (by norm_num)]
  rw [A, area_sum (D_meas.diff hcS) (by linarith [Real.two_le_pi]) h segments_disjoint]
  congr 1; ring

/-- `B` has the area `8 - 2π`. -/
theorem area_B : volume B = ENNReal.ofReal (8 - 2 * Real.pi) := by
  have h : volume (S \ D) = ENNReal.ofReal (4 - Real.pi) := by
    rw [measure_sdiff D_sub_S D_meas.nullMeasurableSet (by rw [area_D]; exact ENNReal.ofReal_ne_top),
      area_D, area_S, ENNReal.ofReal_sub _ Real.pi_nonneg]
  have h2 : volume B = volume (⋃ n : ℕ, c ^ n • (S \ D)) := by
    rw [B]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_left)
    rw [measure_singleton, add_zero]
  rw [h2, area_sum (S_meas.diff D_meas) (by linarith [Real.pi_le_four]) h corners_disjoint]
  congr 1; ring

/-- `cB` has the area `4 - π`. -/
theorem area_cB : volume (c • B) = ENNReal.ofReal (4 - Real.pi) := by
  have := area_c 1 B
  rw [pow_one, pow_one, area_B, ← ENNReal.ofReal_mul (by norm_num)] at this
  rw [this]; congr 1; ring

/-- `set.match.eg-disc-and-square`. The inclusion maps the disc `D` into the square `S`, and `p ↦ cp`
maps `S` into `D`, where the corners land on the circle. The sets `S ⊇ D ⊇ cS ⊇ cD ⊇ …` descend to the
point `0`. The segments `A` and the corners `B` cut the square, `S = A ∪ B`, and `D = A ∪ cB`, both
times disjoint. The areas are those of the text. -/
theorem disc_and_square :
    (D ⊆ S ∧ c • S ⊆ D ∧ ∀ z : ℂ, |z.re| = 1 → |z.im| = 1 → dist (c • z) 0 = 1) ∧
    ((∀ n : ℕ, c ^ (n + 1) • S ⊆ c ^ n • D ∧ c ^ n • D ⊆ c ^ n • S) ∧
      (⋂ n : ℕ, c ^ n • S ∩ c ^ n • D) = {0}) ∧
    (Disjoint A B ∧ S = A ∪ B) ∧
    (S \ (S \ D) = D ∧ B \ (S \ D) = c • B ∧ Disjoint A (c • B) ∧ D = A ∪ c • B) ∧
    (volume S = ENNReal.ofReal 4 ∧ volume D = ENNReal.ofReal Real.pi ∧
      volume A = ENNReal.ofReal (2 * Real.pi - 4) ∧ volume B = ENNReal.ofReal (8 - 2 * Real.pi) ∧
      volume (c • B) = ENNReal.ofReal (4 - Real.pi)) :=
  ⟨⟨D_sub_S, cS_sub_D, fun _ => corners⟩, ⟨descending, only_zero⟩, ⟨A_disj_B, S_eq⟩,
    ⟨by rw [sdiff_sdiff_right_self]; exact inter_eq_right.2 D_sub_S, B_without_corners, A_disj_cB,
      D_eq⟩,
    area_S, area_D, area_A, area_B, area_cB⟩

end Arche.Lessons.Next.N8Sizes.DiscSquare
