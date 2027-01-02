import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheCar.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.infinity.cross-ratio.the-car`, stated in the opening and in
the section "The eye is zero again", with its pause.

The lens is the zero of the plane `L`. The road consists of the points `P₀ + s v`, the picture of the
points `Q₀ + x w`. The line through `0` and a vector `p` is the set `ℝ ∙ p` of the multiples of `p`, so
that `Q₀ + x w ∈ ℝ ∙ (P₀ + s v)` says that `x` is the place where the post `s` is seen.
-/

section
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- If the line `Q₀ + x w` does not contain `0`, then `Q₀` and `w` are linearly independent. -/
theorem indep {Q₀ w : L} (hw : w ≠ 0) (hQ : ∀ x : K, Q₀ + x • w ≠ 0) {a b : K}
    (h : a • Q₀ + b • w = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    refine hQ (a⁻¹ * b) ?_
    have := congrArg (a⁻¹ • ·) h
    simpa [smul_smul, inv_mul_cancel₀ ha] using this
  subst ha
  rw [zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hw⟩

/-- In a plane every vector is a combination of `Q₀` and `w`. -/
theorem exists_coords (hL : Module.finrank K L = 2) {Q₀ w : L} (hw : w ≠ 0)
    (hQ : ∀ x : K, Q₀ + x • w ≠ 0) (u : L) : ∃ a b : K, u = a • Q₀ + b • w := by
  have hli : LinearIndependent K ![Q₀, w] := LinearIndependent.pair_iff.2 fun _ _ h => indep hw hQ h
  have hs := hli.span_eq_top_of_card_eq_finrank (by simp [hL])
  have hu : u ∈ Submodule.span K (Set.range ![Q₀, w]) := hs ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hu
  obtain ⟨a, b, h⟩ := hu
  exact ⟨a, b, h.symm⟩

/-- The picture `x` of the post `s`, before dividing. -/
theorem seen_iff {Q₀ w : L} (hw : w ≠ 0) (hQ : ∀ x : K, Q₀ + x • w ≠ 0) {α γ δ : K} (s x : K) :
    Q₀ + x • w ∈ Submodule.span K {α • Q₀ + s • (γ • Q₀ + δ • w)} ↔
      α + γ * s ≠ 0 ∧ x = δ * s / (α + γ * s) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨h1, h2⟩ := indep hw hQ (a := m * (α + γ * s) - 1) (b := m * (δ * s) - x) (by
      linear_combination (norm := module) hm)
    have h0 : α + γ * s ≠ 0 := fun h => by simp [h] at h1
    refine ⟨h0, ?_⟩
    rw [eq_div_iff h0]
    linear_combination (δ * s) * h1 - (α + γ * s) * h2
  · rintro ⟨h0, rfl⟩
    refine ⟨(α + γ * s)⁻¹, ?_⟩
    match_scalars <;> field_simp

/-- `p` is the multiple `m (Q₀ + x w)` of the picture point at `x` exactly if `m` is the coefficient
of `Q₀` in `p` and `m x` is that of `w`. -/
theorem multiple_iff {Q₀ w : L} (hw : w ≠ 0) (hQ : ∀ x : K, Q₀ + x • w ≠ 0) {a b m x : K} :
    a • Q₀ + b • w = m • (Q₀ + x • w) ↔ a = m ∧ b = m * x := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := indep hw hQ (a := a - m) (b := b - m * x)
      (by linear_combination (norm := module) h)
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
  · rintro ⟨rfl, rfl⟩
    module

end

/-- The two values `15` and `24` determine the three numbers up to a common factor. -/
theorem two_values {α γ δ : ℝ} :
    (α + γ * 1 ≠ 0 ∧ 15 = δ * 1 / (α + γ * 1) ∧ α + γ * 2 ≠ 0 ∧ 24 = δ * 2 / (α + γ * 2)) ↔
      ∃ m : ℝ, m ≠ 0 ∧ α = m * 3 ∧ γ = m * 1 ∧ δ = m * 60 := by
  constructor
  · rintro ⟨h1, e1, h2, e2⟩
    rw [eq_div_iff h1] at e1
    rw [eq_div_iff h2] at e2
    have hα : α = γ * 3 := by linarith
    refine ⟨γ, ?_, hα, by ring, by linarith⟩
    rintro rfl
    exact h1 (by rw [hα]; ring)
  · rintro ⟨m, hm, rfl, rfl, rfl⟩
    have h1 : m * 3 + m * 1 * 1 ≠ 0 := by
      rw [show m * 3 + m * 1 * 1 = m * 4 by ring]; positivity
    have h2 : m * 3 + m * 1 * 2 ≠ 0 := by
      rw [show m * 3 + m * 1 * 2 = m * 5 by ring]; positivity
    refine ⟨h1, ?_, h2, ?_⟩
    · rw [eq_div_iff h1]; ring
    · rw [eq_div_iff h2]; ring

/-- The claim `m1`. -/
theorem certificate :
    -- a plane `L`, the road `P₀ + s v` and the picture `Q₀ + x w`, two lines that do not contain `0`
    (∀ (L : Type*) [AddCommGroup L] [Module ℝ L], Module.finrank ℝ L = 2 →
      ∀ P₀ v Q₀ w : L, v ≠ 0 → w ≠ 0 → (∀ s : ℝ, P₀ + s • v ≠ 0) → (∀ x : ℝ, Q₀ + x • w ≠ 0) →
      -- `P₀` is a multiple of `Q₀`
      (∃ l : ℝ, P₀ = l • Q₀) →
      ∃ α γ δ : ℝ, P₀ = α • Q₀ ∧ v = γ • Q₀ + δ • w ∧ α ≠ 0 ∧ δ ≠ 0 ∧
        -- the picture of the point `s` is at `x = δ s / (α + γ s)` and nowhere else
        (∀ s : ℝ, α + γ * s ≠ 0 → ∀ x : ℝ,
          Q₀ + x • w ∈ Submodule.span ℝ {P₀ + s • v} ↔ x = δ * s / (α + γ * s)) ∧
        -- if `α + γ s = 0`, the point `s` has no picture
        (∀ s : ℝ, α + γ * s = 0 → ∀ x : ℝ, Q₀ + x • w ∉ Submodule.span ℝ {P₀ + s • v}) ∧
        -- if the post 1 is seen at 15 and the post 2 at 24, then
        (Q₀ + (15 : ℝ) • w ∈ Submodule.span ℝ {P₀ + (1 : ℝ) • v} →
          Q₀ + (24 : ℝ) • w ∈ Submodule.span ℝ {P₀ + (2 : ℝ) • v} →
          -- `α = 3 γ` and `δ = 60 γ`
          γ ≠ 0 ∧ α = 3 * γ ∧ δ = 60 * γ ∧
          -- the post `s` is seen exactly at `60 s / (3 + s)`
          (∀ s : ℝ, s ≠ -3 → ∀ x : ℝ,
            Q₀ + x • w ∈ Submodule.span ℝ {P₀ + s • v} ↔ x = 60 * s / (3 + s)) ∧
          -- and the point that is seen at 40 is the post 6
          (∀ s : ℝ, Q₀ + (40 : ℝ) • w ∈ Submodule.span ℝ {P₀ + s • v} ↔ s = 6) ∧
          -- the picture is drawn in front of the lens. If the first post is in front of the camera,
          -- that is, a positive multiple of its picture `Q₀`, then
          (0 < α →
            -- exactly the posts with `3 + s > 0` are in front: positive multiples of a picture point
            (∀ s : ℝ, (∃ m x : ℝ, 0 < m ∧ P₀ + s • v = m • (Q₀ + x • w)) ↔ 0 < 3 + s) ∧
            -- exactly those with `3 + s < 0` are behind: negative multiples of a picture point
            (∀ s : ℝ, (∃ m x : ℝ, m < 0 ∧ P₀ + s • v = m • (Q₀ + x • w)) ↔ 3 + s < 0)) ∧
          -- the post `s = -3` has no picture, and it is a multiple of `w`, neither in front of the lens
          -- nor behind it
          (∀ x : ℝ, Q₀ + x • w ∉ Submodule.span ℝ {P₀ + (-3 : ℝ) • v}) ∧
          (∃ c : ℝ, P₀ + (-3 : ℝ) • v = c • w) ∧
          ¬ ∃ m x : ℝ, P₀ + (-3 : ℝ) • v = m • (Q₀ + x • w))) ∧
    -- `x = 40` exactly for `s = 6`, which is 300 metres from the first post
    (∀ s : ℝ, s ≠ -3 → (60 * s / (3 + s) = 40 ↔ s = 6)) ∧ (6 * 50 : ℝ) = 300 ∧
    -- `x` tends to 60 if `s` grows
    Filter.Tendsto (fun s : ℝ => 60 * s / (3 + s)) Filter.atTop (nhds 60) ∧
    -- exactly the multiples of `(3, 1, 60)` by a factor different from 0 give the two values
    (∀ α γ δ : ℝ,
      (α + γ * 1 ≠ 0 ∧ 15 = δ * 1 / (α + γ * 1) ∧ α + γ * 2 ≠ 0 ∧ 24 = δ * 2 / (α + γ * 2)) ↔
        ∃ m : ℝ, m ≠ 0 ∧ α = m * 3 ∧ γ = m * 1 ∧ δ = m * 60) := by
  have forty : ∀ s : ℝ, s ≠ -3 → (60 * s / (3 + s) = 40 ↔ s = 6) := by
    intro s hs
    have h : 3 + s ≠ 0 := fun h => hs (by linarith)
    rw [div_eq_iff h]
    constructor <;> intro h <;> linarith
  refine ⟨?_, forty, by norm_num, ?_, fun α γ δ => two_values⟩
  · rintro L _ _ hL P₀ v Q₀ w hv hw hP hQ ⟨α, rfl⟩
    obtain ⟨γ, δ, rfl⟩ := exists_coords hL hw hQ v
    have hα : α ≠ 0 := by
      rintro rfl
      exact hP 0 (by simp)
    have hδ : δ ≠ 0 := by
      rintro rfl
      -- then the road would go through `0`
      have hγ : γ ≠ 0 := by
        rintro rfl
        exact hv (by simp)
      refine hP (-(α / γ)) ?_
      match_scalars <;> field_simp <;> ring
    refine ⟨α, γ, δ, rfl, rfl, hα, hδ, fun s h0 x => ?_, fun s h0 x h => ?_, fun h1 h2 => ?_⟩
    · rw [seen_iff hw hQ]
      exact and_iff_right h0
    · exact ((seen_iff hw hQ s x).1 h).1 h0
    · obtain ⟨a1, e1⟩ := (seen_iff hw hQ 1 15).1 h1
      obtain ⟨a2, e2⟩ := (seen_iff hw hQ 2 24).1 h2
      obtain ⟨m, hm, rfl, rfl, rfl⟩ := two_values.1 ⟨a1, e1, a2, e2⟩
      have key : ∀ s x : ℝ, Q₀ + x • w ∈
          Submodule.span ℝ {(m * 3) • Q₀ + s • ((m * 1) • Q₀ + (m * 60) • w)} ↔
          s ≠ -3 ∧ x = 60 * s / (3 + s) := by
        intro s x
        rw [seen_iff hw hQ, show m * 3 + m * 1 * s = m * (3 + s) by ring,
          show m * 60 * s = m * (60 * s) by ring, mul_div_mul_left _ _ hm]
        refine and_congr_left fun _ => ?_
        rw [mul_ne_zero_iff, and_iff_right hm, not_iff_not]
        constructor <;> intro h <;> linarith
      -- the post `s` in the basis `Q₀`, `w`
      have post : ∀ s m' x : ℝ, (m * 3) • Q₀ + s • ((m * 1) • Q₀ + (m * 60) • w) =
          m' • (Q₀ + x • w) ↔ m * (3 + s) = m' ∧ m * 60 * s = m' * x := by
        intro s m' x
        rw [← multiple_iff hw hQ, show (m * 3) • Q₀ + s • ((m * 1) • Q₀ + (m * 60) • w) =
          (m * (3 + s)) • Q₀ + (m * 60 * s) • w by module]
      refine ⟨by simpa using hm, by ring, by ring, fun s hs x => ?_, fun s => ?_, fun h0 => ?_,
        fun x h => ((key _ x).1 h).1 rfl, ⟨m * -180, by module⟩, ?_⟩
      · rw [key]
        exact and_iff_right hs
      · rw [key]
        constructor
        · rintro ⟨hs, h⟩
          exact (forty s hs).1 h.symm
        · rintro rfl
          norm_num
      · have hm0 : 0 < m := by linarith
        constructor <;> intro s <;> constructor
        · rintro ⟨m', x, h1, h2⟩
          rw [← ((post s m' x).1 h2).1] at h1
          exact pos_of_mul_pos_right h1 hm0.le
        · intro hs
          refine ⟨m * (3 + s), 60 * s / (3 + s), mul_pos hm0 hs, (post _ _ _).2 ⟨rfl, ?_⟩⟩
          field_simp
        · rintro ⟨m', x, h1, h2⟩
          rw [← ((post s m' x).1 h2).1] at h1
          exact (pos_iff_neg_of_mul_neg h1).1 hm0
        · intro hs
          have := hs.ne
          refine ⟨m * (3 + s), 60 * s / (3 + s), mul_neg_of_pos_of_neg hm0 hs,
            (post _ _ _).2 ⟨rfl, ?_⟩⟩
          field_simp
      · rintro ⟨m', x, h⟩
        obtain ⟨h1, h2⟩ := (post _ _ _).1 h
        obtain rfl : m' = 0 := by linarith
        exact hm (by linarith)
  · -- `60 s / (3 + s) = 60 / (1 + 3 / s)`
    have h1 : Filter.Tendsto (fun s : ℝ => 60 / (1 + 3 / s)) Filter.atTop (nhds (60 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id))
        (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with s hs
    field_simp
    ring

end Arche.Developments.TheCar.Claim1
