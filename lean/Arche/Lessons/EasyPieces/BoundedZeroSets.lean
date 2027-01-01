import Mathlib

/-! Certificate of `dev.ring.zeros.turn.free-coordinates/which-bounded`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.BoundedZeroSets

private def S0 : Set (ℂ × ℂ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
private def S1 : Set (ℂ × ℂ) := {p | p.1 ^ 2 = 2 ∧ p.2 ^ 3 = p.1}
private def S2 : Set (ℂ × ℂ) := {p | p.1 ^ 2 + p.2 ^ 2 = 0 ∧ p.1 + p.2 = 2}
private def S3 : Set (ℂ × ℂ) := {p | p.1 * p.2 = 1}

private def z1 : ℂ × ℂ := (1 + Complex.I, 1 - Complex.I)
private def z2 : ℂ × ℂ := (1 - Complex.I, 1 + Complex.I)

private lemma isBounded_of_coord_norm_le {S : Set (ℂ × ℂ)} {R : ℝ}
    (h1 : ∀ p ∈ S, ‖p.1‖ ≤ R) (h2 : ∀ p ∈ S, ‖p.2‖ ≤ R) :
    Bornology.IsBounded S := by
  have hfst : Bornology.IsBounded (Prod.fst '' S) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨R, ?_⟩
    rintro z ⟨p, hp, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using h1 p hp
  have hsnd : Bornology.IsBounded (Prod.snd '' S) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨R, ?_⟩
    rintro z ⟨p, hp, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using h2 p hp
  exact (Bornology.isBounded_image_fst_and_snd).mp ⟨hfst, hsnd⟩

private lemma not_isBounded_of_forall_fst_norm_gt {S : Set (ℂ × ℂ)}
    (h : ∀ R : ℝ, ∃ p ∈ S, R < ‖p.1‖) : ¬ Bornology.IsBounded S := by
  intro hb
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hb.image_fst
  obtain ⟨p, hp, hgt⟩ := h r
  have hmem : p.1 ∈ Metric.closedBall (0 : ℂ) r := hr ⟨p, hp, rfl⟩
  have hle : ‖p.1‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  linarith

private lemma S1_bounded : Bornology.IsBounded S1 := by
  apply isBounded_of_coord_norm_le (R := 2)
  · intro p hp
    dsimp [S1] at hp
    have hx2 : ‖p.1‖ ^ 2 = 2 := by
      rw [← norm_pow, hp.1]
      norm_num
    have hxle4 : ‖p.1‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (by norm_num : (0 : ℝ) ≤ 2) hxle4
  · intro p hp
    dsimp [S1] at hp
    have hx2 : ‖p.1‖ ^ 2 = 2 := by
      rw [← norm_pow, hp.1]
      norm_num
    have hxle : ‖p.1‖ ≤ 2 := by
      have hxle4 : ‖p.1‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
        norm_num
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
        (by norm_num : (0 : ℝ) ≤ 2) hxle4
    have hy3 : ‖p.2‖ ^ 3 = ‖p.1‖ := by
      rw [← norm_pow, hp.2]
    have hy3le8 : ‖p.2‖ ^ 3 ≤ (2 : ℝ) ^ 3 := by
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
      (by norm_num : (0 : ℝ) ≤ 2) hy3le8

private lemma z1_ne_z2 : z1 ≠ z2 := by
  intro h
  have h1 : (1 + Complex.I : ℂ) = 1 - Complex.I := congrArg Prod.fst h
  have him := congrArg Complex.im h1
  simp at him
  norm_num at him

private lemma S2_eq : S2 = {z1, z2} := by
  ext p
  rcases p with ⟨x, y⟩
  constructor
  · intro hp
    dsimp [S2] at hp
    rcases hp with ⟨h1, h2⟩
    have hy : y = 2 - x := by linear_combination h2
    subst y
    have hquad : x ^ 2 - 2 * x + 2 = 0 := by
      linear_combination (1 / 2 : ℂ) * h1
    have hfac : (x - (1 + Complex.I)) * (x - (1 - Complex.I)) = 0 := by
      linear_combination hquad - Complex.I_sq
    rcases mul_eq_zero.mp hfac with hleft | hright
    · have hx : x = 1 + Complex.I := by linear_combination hleft
      left
      apply Prod.ext
      · exact hx
      · change 2 - x = 1 - Complex.I
        rw [hx]
        ring
    · have hx : x = 1 - Complex.I := by linear_combination hright
      right
      apply Prod.ext
      · exact hx
      · change 2 - x = 1 + Complex.I
        rw [hx]
        ring
  · intro hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hz | hz
    · rw [hz]
      dsimp [S2, z1]
      constructor
      · linear_combination 2 * Complex.I_sq
      · ring
    · rw [hz]
      dsimp [S2, z2]
      constructor
      · linear_combination 2 * Complex.I_sq
      · ring

private lemma S2_bounded : Bornology.IsBounded S2 := by
  rw [S2_eq]
  exact (Set.Finite.insert z1 (Set.finite_singleton z2)).isBounded

private lemma S2_ncard : S2.ncard = 2 := by
  rw [S2_eq]
  rw [Set.ncard_insert_of_notMem (by simpa using z1_ne_z2) (Set.finite_singleton z2)]
  simp [Set.ncard_singleton]

private lemma S0_exists_fst_norm_gt (R : ℝ) :
    ∃ p ∈ S0, R < ‖p.1‖ := by
  let a : ℝ := 2 * |R| + 2
  have ha_pos : 0 < a := by
    dsimp [a]
    have h := abs_nonneg R
    linarith
  let u : ℂ := (a : ℂ)
  have hu_ne : u ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
  let x : ℂ := (u + u⁻¹) / 2
  let y : ℂ := Complex.I * ((u - u⁻¹) / 2)
  refine ⟨(x, y), ?_, ?_⟩
  · dsimp [S0, x, y]
    field_simp [hu_ne]
    simp [Complex.I_sq]
    ring
  · have hx_eq : x = (((a + a⁻¹) / 2 : ℝ) : ℂ) := by
      simp [x, u]
    have hinv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
    have hreal_gt : R < (a + a⁻¹) / 2 := by
      have habs : R ≤ |R| := le_abs_self R
      dsimp [a]
      nlinarith
    have hreal_nonneg : 0 ≤ (a + a⁻¹) / 2 := by
      linarith
    rw [hx_eq, Complex.norm_real, Real.norm_of_nonneg hreal_nonneg]
    exact hreal_gt

private lemma S3_exists_fst_norm_gt (R : ℝ) :
    ∃ p ∈ S3, R < ‖p.1‖ := by
  let a : ℝ := |R| + 1
  have ha_pos : 0 < a := by
    dsimp [a]
    have h := abs_nonneg R
    linarith
  let x : ℂ := (a : ℂ)
  have hx_ne : x ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
  let y : ℂ := x⁻¹
  refine ⟨(x, y), ?_, ?_⟩
  · dsimp [S3, y]
    exact mul_inv_cancel₀ hx_ne
  · have ha_gt : R < a := by
      have habs : R ≤ |R| := le_abs_self R
      dsimp [a]
      linarith
    dsimp [x]
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    exact ha_gt

private lemma S0_unbounded : ¬ Bornology.IsBounded S0 :=
  not_isBounded_of_forall_fst_norm_gt S0_exists_fst_norm_gt

private lemma S3_unbounded : ¬ Bornology.IsBounded S3 :=
  not_isBounded_of_forall_fst_norm_gt S3_exists_fst_norm_gt

private lemma S0_infinite : S0.Infinite := by
  intro hfin
  exact S0_unbounded hfin.isBounded

private lemma S2_explanation (p : ℂ × ℂ) (hp : p ∈ S2) :
    p.2 = 2 - p.1 ∧ 2 * p.1 ^ 2 - 4 * p.1 + 4 = 0 := by
  dsimp [S2] at hp
  rcases hp with ⟨h1, h2⟩
  have hy : p.2 = 2 - p.1 := by linear_combination h2
  refine ⟨hy, ?_⟩
  rw [hy] at h1
  have hquad : p.1 ^ 2 - 2 * p.1 + 2 = 0 := by
    linear_combination (1 / 2 : ℂ) * h1
  linear_combination 2 * hquad

theorem main :
    ¬ Bornology.IsBounded S0 ∧
    Bornology.IsBounded S1 ∧
    Bornology.IsBounded S2 ∧
    ¬ Bornology.IsBounded S3 ∧
    S0.Infinite ∧
    S2 = {z1, z2} ∧
    S2.ncard = 2 ∧
    (∀ R : ℝ, ∃ p ∈ S3, R < ‖p.1‖) ∧
    (∀ p ∈ S2, p.2 = 2 - p.1 ∧ 2 * p.1 ^ 2 - 4 * p.1 + 4 = 0) := by
  exact ⟨S0_unbounded, S1_bounded, S2_bounded, S3_unbounded, S0_infinite,
    S2_eq, S2_ncard, S3_exists_fst_norm_gt, S2_explanation⟩

end Arche.Lessons.EasyPieces.BoundedZeroSets
