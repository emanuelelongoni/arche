import Arche.Lessons.HyperbolicGroups.Chains

namespace Arche.Lessons.HyperbolicGroups.Thin

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Chains

variable {X : Type*} [MetricSpace X]

/-- `s` is the set of the points of a geodesic from `x` to `y`. -/
def Side (x y : X) (s : Set X) : Prop := ∃ T γ, Geodesic T γ x y ∧ s = γ '' T

/-- A geodesic may be run through backwards. -/
lemma Side.symm {x y : X} {s : Set X} (h : Side x y s) : Side y x s := by
  obtain ⟨T, γ, g, rfl⟩ := h
  refine ⟨(fun t => dist x y - t) ⁻¹' T, fun t => γ (dist x y - t), ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have := g.par.sub ht
    rw [dist_comm y x]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · simpa using g.par.last
  · simpa [dist_comm y x] using g.par.zero
  · intro u hu hL
    rw [dist_comm] at hL
    obtain ⟨t, ht, a, b⟩ := g.par.meets (dist x y - (u + 1)) (by linarith) (by linarith)
    exact ⟨dist x y - t, by simpa using ht, by linarith, by linarith⟩
  · simpa using g.finish
  · simpa [dist_comm y x] using g.start
  · intro s hs t ht
    rw [g.iso _ hs _ ht, abs_sub_comm]
    congr 1
    ring
  · ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨dist x y - t, by simpa using ht, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ht, rfl⟩

/-- Every point of `a` has a distance of at most `η` from some point of `b` or of `c`. -/
def Near (η : ℝ) (a b c : Set X) : Prop := ∀ p ∈ a, ∃ q ∈ b ∪ c, dist p q ≤ η

variable (X) in
/-- All triangles in `X` are `η`-thin. -/
def ThinTriangles (η : ℝ) : Prop := ∀ (x y z : X) (a b c : Set X),
  Side x y a → Side y z b → Side z x c → Near η a b c ∧ Near η b c a ∧ Near η c a b

/-- Step 1. -/
lemma thin_of_hyp {δ : ℝ} (hX : Hyp X δ) : ThinTriangles X (4 * δ + 1) := by
  have one {x y z : X} {a b c : Set X} (ha : Side x y a) (hb : Side y z b) (hc : Side z x c) :
      Near (4 * δ + 1) a b c := by
    obtain ⟨T, γ, g, rfl⟩ := ha
    rintro _ ⟨t, ht, rfl⟩
    have h := hX.2 x y z (γ t)
    rw [gp_on g ht, sub_nonpos] at h
    rcases min_le_iff.mp h with h | h
    · obtain ⟨S, σ, k, rfl⟩ := hc.symm
      obtain ⟨s, hs, le⟩ := near_point hX k h
      exact ⟨_, Or.inr ⟨s, hs, rfl⟩, by linarith⟩
    · obtain ⟨S, σ, k, rfl⟩ := hb.symm
      obtain ⟨s, hs, le⟩ := near_point hX k h
      exact ⟨_, Or.inl ⟨s, hs, rfl⟩, by linarith⟩
  exact fun x y z a b c ha hb hc => ⟨one ha hb hc, one hb hc ha, one hc ha hb⟩

/-- Step 2: a point of the side whose distance from the opposite corner is about the product. -/
lemma corner {η : ℝ} (geo : HasGeodesics X) (thin : ThinTriangles X η) {x y : X} {T : Set ℝ}
    {γ : ℝ → X} (g : Geodesic T γ x y) (w : X) :
    ∃ t ∈ T, dist w (γ t) ≤ gp x y w + 2 * η + 2 := by
  obtain ⟨A, α, ga⟩ := geo w x
  obtain ⟨B, β, gb⟩ := geo w y
  have near := (thin x y w _ _ _ ⟨T, γ, g, rfl⟩ (Side.symm ⟨B, β, gb, rfl⟩) ⟨A, α, ga, rfl⟩).1
  have hη : 0 ≤ η := by
    obtain ⟨q, _, h⟩ := near _ ⟨0, g.par.zero, rfl⟩
    exact dist_nonneg.trans h
  let T₁ := {t ∈ T | ∃ a ∈ A, dist (γ t) (α a) ≤ η}
  let T₂ := {t ∈ T | ∃ b ∈ B, dist (γ t) (β b) ≤ η}
  have hT : T = T₁ ∪ T₂ := by
    ext t
    constructor
    · intro ht
      obtain ⟨_, ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩, h⟩ := near _ ⟨t, ht, rfl⟩
      · exact Or.inr ⟨ht, b, hb, h⟩
      · exact Or.inl ⟨ht, a, ha, h⟩
    · rintro (h | h) <;> exact h.1
  obtain ⟨t₁, ⟨m₁, a, ha, da⟩, t₂, ⟨m₂, b, hb, db⟩, close⟩ := cover g.par hT
    ⟨g.par.zero, _, ga.par.last, by rwa [g.start, ga.finish, dist_self]⟩
    ⟨g.par.last, _, gb.par.last, by rwa [g.finish, gb.finish, dist_self]⟩
  refine ⟨t₁, m₁, ?_⟩
  rw [← g.iso _ m₁ _ m₂] at close
  have pb : dist (γ t₁) (β b) ≤ η + 2 := by linarith [dist_triangle (γ t₁) (γ t₂) (β b)]
  have wx : dist w (γ t₁) + dist (γ t₁) x - 2 * η ≤ dist w x := by
    linarith [dist_start ga ha, dist_finish ga ha, dist_triangle_right w (γ t₁) (α a),
      dist_triangle (γ t₁) (α a) x]
  have wy : dist w (γ t₁) + dist (γ t₁) y - 2 * η - 4 ≤ dist w y := by
    linarith [dist_start gb hb, dist_finish gb hb, dist_triangle_right w (γ t₁) (β b),
      dist_triangle (γ t₁) (β b) y]
  have on := gp_on g m₁
  unfold gp at on ⊢
  linarith [dist_comm x (γ t₁), dist_comm y (γ t₁), dist_comm x w, dist_comm y w]

/-- Step 3. -/
lemma hyp_of_thin {η : ℝ} (geo : HasGeodesics X) (thin : ThinTriangles X η)
    (hη : 0 ≤ η) : Hyp X (3 * η + 2) := by
  refine ⟨by linarith, fun x y z w => ?_⟩
  obtain ⟨T, γ, g⟩ := geo x y
  obtain ⟨B, β, gb⟩ := geo z y
  obtain ⟨A, α, ga⟩ := geo x z
  obtain ⟨t, ht, dt⟩ := corner geo thin g w
  obtain ⟨_, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, h⟩ :=
    (thin x y z _ _ _ ⟨T, γ, g, rfl⟩ (Side.symm ⟨B, β, gb, rfl⟩)
      (Side.symm ⟨A, α, ga, rfl⟩)).1 _ ⟨t, ht, rfl⟩
  · linarith [min_le_right (gp x z w) (gp z y w), gp_le_dist gb hs w,
      dist_triangle w (γ t) (β s)]
  · linarith [min_le_left (gp x z w) (gp z y w), gp_le_dist ga hs w,
      dist_triangle w (γ t) (α s)]

/-- `grp.hyperbolic.thin.proof` -/
theorem certificate : (∀ δ : ℝ, Hyp X δ → ThinTriangles X (4 * δ + 1)) ∧
    ∀ η : ℝ, HasGeodesics X → ThinTriangles X η → (0 ≤ η ∨ Nonempty X) →
      Hyp X (3 * η + 2) := by
  refine ⟨fun δ => thin_of_hyp, fun η geo thin h => hyp_of_thin geo thin ?_⟩
  refine h.elim id fun ⟨x⟩ => ?_
  obtain ⟨T, γ, g⟩ := geo x x
  obtain ⟨q, _, h⟩ := (thin x x x _ _ _ ⟨T, γ, g, rfl⟩ ⟨T, γ, g, rfl⟩ ⟨T, γ, g, rfl⟩).1 _
    ⟨0, g.par.zero, rfl⟩
  exact dist_nonneg.trans h

end Arche.Lessons.HyperbolicGroups.Thin
