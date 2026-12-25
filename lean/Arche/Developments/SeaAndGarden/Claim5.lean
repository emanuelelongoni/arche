import Arche.Lessons.First.G1Between.Gap

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.between.wall.sea-and-garden`, stated in the section "All
differences at once" and in its pause.

`ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, with the usual dot product `⟪u, x⟫` and length. The set `M` is
`differences A B = {b - a}`, as in the certificate of geo.between.separation.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Arche.Developments.SeaAndGarden.Claim5

open Arche.Lessons.First.G1Between.Separation (differences differences_props)

/-- The sea: the half-plane `y ≤ 0`. -/
def sea : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}

/-- The garden: the points with `x > 0` and `y ≥ 1/x`. -/
def garden : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ 1 / p 0 ≤ p 1}

/-- A vector with `y > 0` is the difference of a point of the garden that is lower than `y` and a
point of the sea. -/
theorem sea_garden_differences : differences sea garden = {p | 0 < p 1} := by
  ext m
  constructor
  · rintro ⟨a, ha, b, ⟨hb0, hb1⟩, rfl⟩
    have h1 : a 1 ≤ 0 := ha
    have h2 : 0 < 1 / b 0 := one_div_pos.2 hb0
    change 0 < b 1 - a 1
    linarith
  · intro hm
    have hm : 0 < m 1 := hm
    refine ⟨!₂[1 / m 1, m 1] - m, ?_, !₂[1 / m 1, m 1], ⟨?_, ?_⟩, by abel⟩
    · simp [sea]
    · simpa using hm
    · simp

/-- The possible directions of a wall between the sea and the garden. -/
theorem directions (u : EuclideanSpace ℝ (Fin 2)) :
    (u ≠ 0 ∧ ∀ m ∈ differences sea garden, 0 ≤ ⟪u, m⟫) ↔ ∃ k : ℝ, 0 < k ∧ u = k • !₂[0, 1] := by
  have dot : ∀ v m : EuclideanSpace ℝ (Fin 2), ⟪v, m⟫ = v 0 * m 0 + v 1 * m 1 := fun v m => by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [sea_garden_differences]
  constructor
  · rintro ⟨hu, h⟩
    have h' : ∀ x y : ℝ, 0 < y → 0 ≤ u 0 * x + u 1 * y := fun x y hy => by
      simpa [dot] using h !₂[x, y] (by simpa using hy)
    have h0 : u 0 = 0 := by
      by_contra h0
      have := h' ((-u 1 - 1) / u 0) 1 one_pos
      rw [mul_div_cancel₀ _ h0] at this
      linarith
    have h1 : 0 ≤ u 1 := by simpa using h' 0 1 one_pos
    refine ⟨u 1, h1.lt_of_ne fun h1 => hu ?_, ?_⟩
    · ext i; fin_cases i
      · exact h0
      · exact h1.symm
    · ext i; fin_cases i
      · simpa using h0
      · simp
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun h => ?_, fun m hm => ?_⟩
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      simp [hk.ne'] at this
    · have hm : 0 < m 1 := hm
      simpa [dot] using (mul_pos hk hm).le

/-- The garden and its mirror image below the coast: the points with `x > 0` and `y ≤ -1/x`. -/
def mirror : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ p 1 ≤ -(1 / p 0)}

/-- The garden is closed and convex. -/
theorem garden_props : IsClosed garden ∧ Convex ℝ garden := by
  have e : garden = EuclideanSpace.equiv (Fin 2) ℝ ⁻¹' Arche.Lessons.First.G1Between.Gap.B := by
    ext p
    refine and_congr_right fun h => ?_
    rw [div_le_iff₀ h, mul_comm]
    rfl
  rw [e]
  exact ⟨Arche.Lessons.First.G1Between.Gap.B_closed.preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).continuous,
    Arche.Lessons.First.G1Between.Gap.B_convex.linear_preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap⟩

/-- The change of the sign of `y`. -/
noncomputable def flip : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0, -p 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' k p := by ext i; fin_cases i <;> simp

theorem mirror_props : IsClosed mirror ∧ Convex ℝ mirror := by
  have e : mirror = flip ⁻¹' garden := by
    ext p
    exact and_congr_right fun h => le_neg
  rw [e]
  exact ⟨garden_props.1.preimage flip.continuous_of_finiteDimensional,
    garden_props.2.linear_preimage flip⟩

/-- Far in the east the garden and its mirror image come as near to each other as one likes. -/
theorem mirror_near {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ mirror, ∃ b ∈ garden, dist a b < ε := by
  have h4 : (0 : ℝ) < ε / 4 := by linarith
  refine ⟨!₂[1 / (ε / 4), -(ε / 4)], ⟨by simpa using hε, by simp⟩, !₂[1 / (ε / 4), ε / 4],
    ⟨by simpa using hε, by simp⟩, ?_⟩
  have e : (!₂[1 / (ε / 4), -(ε / 4)] - !₂[1 / (ε / 4), ε / 4] : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 1 (-(ε / 2)) := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  rw [dist_eq_norm, e, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- two convex sets of `ℝⁿ`, not empty and without a common point
    (∀ (n : ℕ) (A B : Set (EuclideanSpace ℝ (Fin n))), Convex ℝ A → Convex ℝ B → A.Nonempty →
      B.Nonempty → A ∩ B = ∅ →
      -- `M` is convex and does not contain 0
      Convex ℝ (differences A B) ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ differences A B ∧
      ∀ u : EuclideanSpace ℝ (Fin n),
        -- the condition on `u` says something about the differences only
        ((∀ a ∈ A, ∀ b ∈ B, ⟪u, a⟫ ≤ ⟪u, b⟫) ↔ ∀ m ∈ differences A B, 0 ≤ ⟪u, m⟫) ∧
        -- under this condition the numbers `u · a` have a least upper bound `c`, and it does it
        ((∀ a ∈ A, ∀ b ∈ B, ⟪u, a⟫ ≤ ⟪u, b⟫) →
          ∃ c : ℝ, IsLUB ((fun a => ⟪u, a⟫) '' A) c ∧ (∀ a ∈ A, ⟪u, a⟫ ≤ c) ∧
            ∀ b ∈ B, c ≤ ⟪u, b⟫)) ∧
    -- the sea and the garden: `M` consists of all `(x, y)` with `y > 0`
    differences sea garden = {p | 0 < p 1} ∧
    -- the possible `u` are exactly the positive multiples of `(0, 1)`
    (∀ u : EuclideanSpace ℝ (Fin 2), (u ≠ 0 ∧ ∀ m ∈ differences sea garden, 0 ≤ ⟪u, m⟫) ↔
      ∃ k : ℝ, 0 < k ∧ u = k • !₂[0, 1]) ∧
    -- 0 is not in `M`, but as near to `M` as one likes, and `M` is not closed
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ differences sea garden ∧
    (∀ ε > 0, ∃ m ∈ differences sea garden, ‖m‖ < ε) ∧
    ¬ IsClosed (differences sea garden) ∧
    -- the garden and its mirror image are closed and convex, have no common point and come as near
    -- to each other as one likes, and yet the line `y = 0` fits between them and touches neither
    (IsClosed mirror ∧ IsClosed garden ∧ Convex ℝ mirror ∧ Convex ℝ garden ∧
      mirror ∩ garden = ∅ ∧ (∀ ε > 0, ∃ a ∈ mirror, ∃ b ∈ garden, dist a b < ε) ∧
      (∀ p ∈ mirror, p 1 < 0) ∧ ∀ p ∈ garden, 0 < p 1) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ differences sea garden := by
    rw [sea_garden_differences]
    exact lt_irrefl (0 : ℝ)
  have above : ∀ p ∈ garden, 0 < p 1 := fun p hp => (one_div_pos.2 hp.1).trans_le hp.2
  have below : ∀ p ∈ mirror, p 1 < 0 := fun p hp =>
    hp.2.trans_lt (neg_lt_zero.2 (one_div_pos.2 hp.1))
  have near : ∀ ε > 0, ∃ m ∈ differences sea garden, ‖m‖ < ε := fun ε hε => by
    refine ⟨EuclideanSpace.single 1 (ε / 2), ?_, ?_⟩
    · rw [sea_garden_differences]
      simpa using hε
    · rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  refine ⟨fun n A B cA cB nA nB d => ?_, sea_garden_differences, directions, h0, near,
    fun hc => h0 ?_, mirror_props.1, garden_props.1, mirror_props.2, garden_props.2, ?_,
    fun ε => mirror_near, below, above⟩
  · obtain ⟨cM, -, hM, -⟩ := differences_props cA cB nA nB (disjoint_iff_inter_eq_empty.2 d)
    refine ⟨cM, hM, fun u => ⟨⟨?_, fun h a ha b hb => ?_⟩, fun h => ?_⟩⟩
    · rintro h _ ⟨a, ha, b, hb, rfl⟩
      rw [inner_sub_right]
      exact sub_nonneg.2 (h a ha b hb)
    · have := h _ ⟨a, ha, b, hb, rfl⟩
      rw [inner_sub_right] at this
      exact sub_nonneg.1 this
    · have up : ∀ b ∈ B, ⟪u, b⟫ ∈ upperBounds ((fun a => ⟪u, a⟫) '' A) := by
        rintro b hb _ ⟨a, ha, rfl⟩
        exact h a ha b hb
      obtain ⟨b, hb⟩ := nB
      have lub := isLUB_csSup (nA.image fun a => ⟪u, a⟫) ⟨_, up b hb⟩
      exact ⟨_, lub, fun a ha => lub.1 ⟨a, ha, rfl⟩, fun b hb => lub.2 (up b hb)⟩
  · rw [← hc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm, h⟩ := near ε hε
    exact ⟨m, hm, by simpa using h⟩
  · exact eq_empty_of_forall_notMem fun p hp => lt_asymm (below p hp.1) (above p hp.2)

end Arche.Developments.SeaAndGarden.Claim5
