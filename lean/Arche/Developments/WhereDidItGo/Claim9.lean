import Arche.Lessons.First.G1Affine.LinesWitnesses

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim9

open Arche.Lessons.First.G1Affine Lines LinesConverse LinesWitnesses

/-!
Certificate for the claim `m9` of `dev.geo.affine.lines.where-did-it-go`, the problem "Two
observers". An event is the pair `(t, x)`, and `F (t, x) = (t', x')`.
-/

/-- By the fundamental theorem over `ℝ` the map is affine; as it fixes the origin, it is linear. -/
theorem linear_of_keepsLines {F : ℝ × ℝ → ℝ × ℝ} (hF : Function.Bijective F)
    (hl : KeepsLines ℝ ℝ F) (h0 : F (0, 0) = (0, 0)) : ∃ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, ∀ p, F p = L p := by
  obtain ⟨L, hL⟩ := claim_of_rigid (two_lt_of_infinite ℝ) aut_real F hF hl
  refine ⟨L, fun p => ?_⟩
  have h1 := hL (0, 0) p
  rwa [h0, vadd_eq_add, vadd_eq_add, ← Prod.zero_eq_mk, add_zero, add_zero] at h1

/-- The second part of the problem. -/
theorem light {F : ℝ × ℝ → ℝ × ℝ} (hF : Function.Bijective F) (hl : KeepsLines ℝ ℝ F)
    (h0 : F (0, 0) = (0, 0)) (h1 : F '' {p | p.2 = p.1} = {p | p.2 = p.1})
    (h2 : F '' {p | p.2 = -p.1} = {p | p.2 = -p.1}) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ t x : ℝ, (F (t, x)).1 + (F (t, x)).2 = a * (t + x) ∧
      (F (t, x)).1 - (F (t, x)).2 = b * (t - x) := by
  obtain ⟨L, hL⟩ := linear_of_keepsLines hF hl h0
  have e1 : (F (1, 1)).2 = (F (1, 1)).1 := by
    have : F (1, 1) ∈ F '' {p | p.2 = p.1} := ⟨_, rfl, rfl⟩
    rwa [h1] at this
  have e2 : (F (1, -1)).2 = -(F (1, -1)).1 := by
    have : F (1, -1) ∈ F '' {p | p.2 = -p.1} := ⟨_, rfl, rfl⟩
    rwa [h2] at this
  -- `(t, x)` in the coordinates `p = t + x`, `q = t - x`
  have key : ∀ t x : ℝ, F (t, x) = ((t + x) / 2) • F (1, 1) + ((t - x) / 2) • F (1, -1) := by
    intro t x
    rw [hL, hL, hL, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp <;> ring
  refine ⟨(F (1, 1)).1, (F (1, -1)).1, fun h => ?_, fun h => ?_, fun t x => ?_⟩
  · have h3 : F (1, 1) = F (0, 0) := by rw [h0]; exact Prod.ext h (e1.trans h)
    simpa using hF.1 h3
  · have h3 : F (1, -1) = F (0, 0) := by rw [h0]; exact Prod.ext h (by rw [e2, h, neg_zero])
    simpa using hF.1 h3
  · rw [key]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e1, e2]
    constructor <;> ring

/-- The claim `m9`. -/
theorem certificate (F : ℝ × ℝ → ℝ × ℝ) (hF : Function.Bijective F)
    -- every line goes onto a line, the origin stays
    (hl : KeepsLines ℝ ℝ F) (h0 : F (0, 0) = (0, 0))
    -- the line `x = t` goes onto `x' = t'`, and `x = -t` onto `x' = -t'`
    (h1 : F '' {p | p.2 = p.1} = {p | p.2 = p.1})
    (h2 : F '' {p | p.2 = -p.1} = {p | p.2 = -p.1}) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
      -- `t' + x' = a (t + x)` and `t' - x' = b (t - x)`
      (∀ t x : ℝ, (F (t, x)).1 + (F (t, x)).2 = a * (t + x) ∧
        (F (t, x)).1 - (F (t, x)).2 = b * (t - x)) ∧
      -- `t'² - x'² = t² - x²` for all events iff `a b = 1`
      ((∀ t x : ℝ, (F (t, x)).1 ^ 2 - (F (t, x)).2 ^ 2 = t ^ 2 - x ^ 2) ↔ a * b = 1) ∧
      -- if `a b = 1` and `a > 0`, then `x' = 0` iff `x = ((1 - a²) / (1 + a²)) t`
      (a * b = 1 → 0 < a →
        (∀ t x : ℝ, (F (t, x)).2 = 0 ↔ x = (1 - a ^ 2) / (1 + a ^ 2) * t) ∧
        -1 < (1 - a ^ 2) / (1 + a ^ 2) ∧ (1 - a ^ 2) / (1 + a ^ 2) < 1) := by
  obtain ⟨a, b, ha, hb, h⟩ := light hF hl h0 h1 h2
  have hq : ∀ t x : ℝ, (F (t, x)).1 ^ 2 - (F (t, x)).2 ^ 2 = a * b * (t ^ 2 - x ^ 2) := by
    intro t x
    obtain ⟨h3, h4⟩ := h t x
    calc _ = ((F (t, x)).1 + (F (t, x)).2) * ((F (t, x)).1 - (F (t, x)).2) := by ring
      _ = _ := by rw [h3, h4]; ring
  refine ⟨a, b, ha, hb, h, ⟨fun h3 => ?_, fun h3 t x => by rw [hq, h3, one_mul]⟩,
    fun hab hpos => ⟨fun t x => ?_, ?_, ?_⟩⟩
  · have h4 := h3 1 0
    rw [hq] at h4
    linarith
  · obtain ⟨h3, h4⟩ := h t x
    have h5 : a * (2 * (F (t, x)).2) = (1 + a ^ 2) * x - (1 - a ^ 2) * t := by
      linear_combination a * h3 - a * h4 - (t - x) * hab
    have h6 : (1 + a ^ 2) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff h6]
    constructor
    · intro h7
      rw [h7] at h5
      linarith
    · intro h7
      have h8 : a * (2 * (F (t, x)).2) = 0 := by rw [h5]; linarith
      simpa [ha] using h8
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_one (by positivity)]
    have := pow_pos hpos 2
    linarith

end Arche.Developments.WhereDidItGo.Claim9
