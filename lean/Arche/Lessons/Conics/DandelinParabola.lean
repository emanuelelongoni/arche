import Arche.Lessons.Conics.Dandelin
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A section parallel to a line of the cone is a parabola

Certificate for `geo.conics.dandelin-parabola.proof`. The height above the plane of the
circle, divided by `cos α`, is a length on the cone and also a distance in the section.
-/

namespace Arche.Lessons.Conics.DandelinParabola

open Real Metric Arche.Lessons.Conics.Dandelin
open scoped RealInnerProductSpace

variable {n m : Space} {α δ s : ℝ}

/-- The common points of `E` and the plane `⟨X, n⟩ = h₀`. -/
def level (n m : Space) (δ h₀ : ℝ) : Set Space := {X | ⟪X, n⟫ = h₀} ∩ plane m δ

/-- Step 1. The number `s` is positive, and the hypothesis of `geo.conics.dandelin` holds. -/
theorem step_one (hδ : 0 < δ) (hα : 0 < sin α) (hκ : ⟪m, n⟫ = sin α)
    (hs : s = δ / (2 * sin α)) :
    0 < s ∧ δ = 2 * (s * sin α) ∧ |s * ⟪m, n⟫ - δ| = |s| * sin α := by
  have hd : δ = 2 * (s * sin α) := by rw [hs]; field_simp
  refine ⟨by rw [hs]; positivity, hd, ?_⟩
  rw [hκ, show s * sin α - δ = -(s * sin α) by linarith, abs_neg, abs_mul, abs_of_pos hα]

/-- Step 2, the direction `w = n - sin α m` of `E`: it is orthogonal to `m`, and `|w| = cos α`. -/
theorem direction (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α) (hκ : ⟪m, n⟫ = sin α) :
    ⟪n - sin α • m, m⟫ = 0 ∧ ⟪n - sin α • m, n⟫ = cos α ^ 2 ∧ ‖n - sin α • m‖ = cos α := by
  have hκ' : ⟪n, m⟫ = sin α := by rw [real_inner_comm, hκ]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hm, hκ']; simp
  · rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hκ, cos_sq']
    simp only [conj_trivial]; ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) hc.le, norm_sub_axis_sq hm, hn, hκ', cos_sq']; ring

/-- Step 2, the foot of the perpendicular from `X ∈ E` to the level line. -/
theorem foot_mem (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α) (hκ : ⟪m, n⟫ = sin α)
    (h₀ : ℝ) {X : Space} (hX : X ∈ plane m δ) :
    X - ((⟪X, n⟫ - h₀) / cos α ^ 2) • (n - sin α • m) ∈ level n m δ h₀ := by
  obtain ⟨w1, w2, -⟩ := direction hn hm hc hκ
  constructor
  · change ⟪_, n⟫ = h₀
    rw [inner_sub_left, inner_smul_left, w2]; simp only [conj_trivial]
    field_simp; ring
  · change ⟪_, m⟫ = δ
    rw [inner_sub_left, inner_smul_left, w1, mul_zero, sub_zero]; exact hX

/-- Step 2. The two planes meet in a line, and this line is orthogonal to `w`. -/
theorem level_line (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α) (hκ : ⟪m, n⟫ = sin α)
    (δ h₀ : ℝ) : ∃ (p v : Space), v ≠ 0 ∧ ⟪v, n - sin α • m⟫ = 0 ∧
      level n m δ h₀ = {X | ∃ t : ℝ, X = p + t • v} := by
  obtain ⟨w1, -, w3⟩ := direction hn hm hc hκ
  have hE : δ • m ∈ plane m δ := by
    change ⟪_, m⟫ = δ
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hm]; simp
  obtain ⟨p, hp⟩ : ∃ p, p ∈ level n m δ h₀ := ⟨_, foot_mem hn hm hc hκ h₀ hE⟩
  -- `m` and `n` are independent, so the vectors orthogonal to both form a line
  have hli : LinearIndependent ℝ ![m, n] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hw : n - sin α • m ≠ 0 := by
      rw [← norm_ne_zero_iff, w3]; exact hc.ne'
    have e1 : a + b * sin α = 0 := by
      have := congrArg (fun Y => ⟪Y, m⟫) hab
      simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hm,
        real_inner_comm m n, hκ] using this
    have e2 : b • (n - sin α • m) = 0 := by
      rw [← hab, show a = -(b * sin α) by linarith]; module
    have hb := (smul_eq_zero.1 e2).resolve_right hw
    exact ⟨by rw [hb] at e1; linarith, hb⟩
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range ![m, n]))ᗮ = 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := (Submodule.span ℝ (Set.range ![m, n])).finrank_add_finrank_orthogonal
    rw [h1, finrank_euclideanSpace] at h2
    simp only [Fintype.card_fin] at h2
    omega
  have horth : ∀ Y : Space, Y ∈ (Submodule.span ℝ (Set.range ![m, n]))ᗮ ↔
      ⟪Y, m⟫ = 0 ∧ ⟪Y, n⟫ = 0 := by
    intro Y
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h
      exact ⟨h m (Submodule.subset_span ⟨0, rfl⟩), h n (Submodule.subset_span ⟨1, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact h1
        · exact h2
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hfin
  obtain ⟨v1, v2⟩ := (horth v).1 hv
  have hp1 : ⟪p, n⟫ = h₀ := hp.1
  have hp2 : ⟪p, m⟫ = δ := hp.2
  refine ⟨p, v, fun h => hv0 (Subtype.ext h), ?_, ?_⟩
  · rw [inner_sub_right, inner_smul_right, v1, v2]; ring
  · ext X
    constructor
    · rintro ⟨hX1, hX2⟩
      have hX1 : ⟪X, n⟫ = h₀ := hX1
      have hX2 : ⟪X, m⟫ = δ := hX2
      have hmem : X - p ∈ (Submodule.span ℝ (Set.range ![m, n]))ᗮ :=
        (horth _).2 ⟨by rw [inner_sub_left, hX2, hp2, sub_self],
          by rw [inner_sub_left, hX1, hp1, sub_self]⟩
      obtain ⟨t, ht⟩ := hspan ⟨X - p, hmem⟩
      have ht : t • v = X - p := congrArg Subtype.val ht
      exact ⟨t, by rw [ht]; abel⟩
    · rintro ⟨t, rfl⟩
      constructor
      · change ⟪_, n⟫ = h₀
        rw [inner_add_left, inner_smul_left, v2, hp1, mul_zero, add_zero]
      · change ⟪_, m⟫ = δ
        rw [inner_add_left, inner_smul_left, v1, hp2, mul_zero, add_zero]

/-- Step 2. On `E` the distance to the level line is the difference of the heights divided
by `cos α`. -/
theorem step_two (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α) (hκ : ⟪m, n⟫ = sin α)
    (h₀ : ℝ) {X : Space} (hX : X ∈ plane m δ) :
    infDist X (level n m δ h₀) = |⟪X, n⟫ - h₀| / cos α := by
  obtain ⟨-, -, w3⟩ := direction hn hm hc hκ
  have hmem := foot_mem hn hm hc hκ h₀ hX
  apply le_antisymm
  · refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, w3, norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < cos α ^ 2)]
    field_simp
  · refine (le_infDist ⟨_, hmem⟩).2 fun Y hY => ?_
    -- for the direction `X - Y` of `E` the height is the scalar product with `w`
    have hin : ⟪X - Y, n - sin α • m⟫ = ⟪X, n⟫ - h₀ := by
      rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_sub_left,
        show ⟪X, m⟫ = δ from hX, show ⟪Y, m⟫ = δ from hY.2, show ⟪Y, n⟫ = h₀ from hY.1]
      ring
    rw [div_le_iff₀ hc, ← hin, dist_eq_norm]
    calc _ ≤ ‖X - Y‖ * ‖n - sin α • m‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [w3]

/-- Step 3. The point `F` is higher than the line. -/
theorem step_three (hn : ‖n‖ = 1) (hα : 0 < sin α) (hκ : ⟪m, n⟫ = sin α) (hs : 0 < s)
    (hd : δ = 2 * (s * sin α)) : s * cos α ^ 2 < ⟪foot n m δ s, n⟫ := by
  have e : ⟪foot n m δ s, n⟫ = s + s * sin α ^ 2 := by
    rw [foot, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hn,
      hκ, hd]
    simp only [conj_trivial]; ring
  rw [e, cos_sq']
  nlinarith [mul_pos hs (pow_pos hα 2)]

/-- `geo.conics.dandelin-parabola.proof`: the parts (a) and (b). -/
theorem dandelin_parabola (n m : Space) (α δ s : ℝ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h0 : 0 < α) (h1 : α < π / 2) (hδ : 0 < δ) (hκ : ⟪m, n⟫ = sin α)
    (hs : s = δ / (2 * sin α)) :
    ∃ (F : Space) (l : Set Space),
      sphere (s • n) (s * sin α) ∩ plane m δ = {F} ∧
      IsCircle (sphere (s • n) (s * sin α) ∩ cone n α) ∧
      sphere (s • n) (s * sin α) ∩ cone n α ⊆ {X | ⟪X, n⟫ = s * cos α ^ 2} ∧
      l = {X | ⟪X, n⟫ = s * cos α ^ 2} ∩ plane m δ ∧
      (∃ p v : Space, v ≠ 0 ∧ l = {X | ∃ t : ℝ, X = p + t • v}) ∧
      F ∉ l ∧
      ∀ X ∈ plane m δ, (X ∈ cone n α ↔ dist X F = infDist X l) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  obtain ⟨p, hd, t⟩ := step_one hδ hα hκ hs
  obtain ⟨a, b, b', c⟩ := dandelin n m α δ s hn hm h0 h1 hδ p.ne' t
  rw [tangentSphere, abs_of_pos p] at a b b'
  obtain ⟨q, v, hv, -, hl⟩ := level_line hn hm hc hκ δ (s * cos α ^ 2)
  refine ⟨foot n m δ s, level n m δ (s * cos α ^ 2), a, b', ?_, rfl, ⟨q, v, hv, hl⟩, ?_, ?_⟩
  · rw [b]; exact fun X hX => hX.2
  · exact fun hF => (step_three hn hα hκ p hd).ne' hF.1
  · -- step 4
    intro X hX
    rw [step_two hn hm hc hκ _ hX, (c X hX).2, dist_eq_norm,
      show ⟪X, n⟫ / cos α - s * cos α = (⟪X, n⟫ - s * cos α ^ 2) / cos α by field_simp,
      abs_div, abs_of_pos hc]

end Arche.Lessons.Conics.DandelinParabola
