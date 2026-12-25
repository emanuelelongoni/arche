import Arche.Lessons.GeoCoordinates.Translations
import Arche.Lessons.ProjectivePlanes.Moulton

set_option autoImplicit false

/-!
Certificate for the claim `m10` of `dev.geo.affine.coordinates.nine-players`, stated in the margin
note of the section "Were we lucky?".

The three rules for the Moulton plane are taken from the lesson on `geo.projective.moulton`.
-/

namespace Arche.Developments.NinePlayers.Claim10
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane
open Arche.Lessons.ProjectivePlanes

/-- The points of a line of the Moulton plane. -/
def pts (l : Moulton.Line) : Set (ℝ × ℝ) := {p | Moulton.Inc p l}

lemma pts_injective : Function.Injective pts := by
  intro l k h
  have h' : ∀ p, Moulton.Inc p l ↔ Moulton.Inc p k := fun p => Set.ext_iff.mp h p
  -- every line has two points
  obtain ⟨p, q, n, a, b⟩ : ∃ p q, p ≠ q ∧ Moulton.Inc p l ∧ Moulton.Inc q l := by
    rcases l with ⟨_ | m, b⟩
    · exact ⟨(b, 0), (b, 1), by simp, rfl, rfl⟩
    · exact ⟨(0, b + Moulton.g m 0), (1, b + Moulton.g m 1), by simp, rfl, rfl⟩
  exact (Moulton.join p q n).unique ⟨a, b⟩ ⟨(h' p).mp a, (h' q).mp b⟩

/-- The Moulton plane, with its lines as sets of points. -/
def moulton : AffinePlane (ℝ × ℝ) where
  lines := Set.range pts
  join p q h := by
    obtain ⟨l, a, u⟩ := Moulton.join p q h
    refine ⟨pts l, ⟨⟨l, rfl⟩, a⟩, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, b⟩
    exact congrArg pts (u k b)
  playfair := by
    rintro _ ⟨l, rfl⟩ p hp
    obtain ⟨k, a, u⟩ := Moulton.parallel p l hp
    refine ⟨pts k, ⟨⟨k, rfl⟩, a⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, b⟩
    exact congrArg pts (u j b)
  triangle := by
    refine ⟨(0, 0), (1, 0), (0, 1), by simp, by simp, by simp, ?_⟩
    rintro _ ⟨l, rfl⟩ h
    exact Moulton.triangle ⟨l, h⟩

/-- Lines `y = b + mx` with the same `m` are parallel, and no others. -/
lemma par_iff (m k b d : ℝ) : Par (pts (some m, b)) (pts (some k, d)) ↔ m = k := by
  constructor
  · rintro (h | h)
    · exact Option.some.inj (congrArg Prod.fst (pts_injective h))
    · exact Option.some.inj (Moulton.same (some m, b) (some k, d) h)
  · rintro rfl
    by_cases e : b = d
    · exact Or.inl (by rw [e])
    · refine Or.inr fun p h h' => e ?_
      have h : p.2 = b + Moulton.g m p.1 := h
      have h' : p.2 = d + Moulton.g m p.1 := h'
      linarith

lemma ln_pts {p q : ℝ × ℝ} (l : Moulton.Line) (n : p ≠ q) (a : Moulton.Inc p l)
    (b : Moulton.Inc q l) : moulton.ln p q = pts l := ln_eq ⟨l, rfl⟩ n a b

/-- The claim `m10`. -/
theorem certificate :
    -- the lines of this affine plane are the vertical lines and the lines `y = b + mx`, twice as
    -- steep to the right of the vertical axis when `m` is negative
    moulton.lines = {l | (∃ c : ℝ, l = {p | p.1 = c}) ∨
      ∃ m b : ℝ, l = {p | p.2 = b + if m < 0 ∧ 0 < p.1 then 2 * m * p.1 else m * p.1}} ∧
    (let A : ℝ × ℝ := (-4, 0)
      let B : ℝ × ℝ := (-2, 1)
      let C : ℝ × ℝ := (-3, 2)
      let A' : ℝ × ℝ := (1, 0)
      let B' : ℝ × ℝ := (3, 1)
      let C' : ℝ × ℝ := (2, 2)
      let ln := moulton.ln
      -- all three points move by `5` to the right
      (A' = A + (5, 0) ∧ B' = B + (5, 0) ∧ C' = C + (5, 0)) ∧
      -- `AA'`, `BB'`, `CC'` are three different parallel lines
      (ln A A' ∈ moulton.lines ∧ ln B B' ∈ moulton.lines ∧ ln C C' ∈ moulton.lines) ∧
      (ln A A' ≠ ln B B' ∧ ln A A' ≠ ln C C' ∧ ln B B' ≠ ln C C') ∧
      (Par (ln A A') (ln B B') ∧ Par (ln A A') (ln C C') ∧ Par (ln B B') (ln C C')) ∧
      -- two pairs of sides are parallel, and the third is not
      (Par (ln A B) (ln A' B') ∧ Par (ln A C) (ln A' C') ∧ ¬ Par (ln B C) (ln B' C')) ∧
      -- the slopes to the left of the axis
      (∀ p : ℝ × ℝ, p.1 ≤ 0 → (p ∈ ln B C ↔ p.2 = -1 + -1 * p.1)) ∧
      ∀ p : ℝ × ℝ, p.1 ≤ 0 → (p ∈ ln B' C' ↔ p.2 = 4 + -(1 / 2) * p.1)) ∧
    -- the figure of Desargues with three parallel lines does not always close
    ¬ D1 moulton := by
  have main : (Par (moulton.ln (-4, 0) (-2, 1)) (moulton.ln (1, 0) (3, 1)) ∧
      Par (moulton.ln (-4, 0) (-3, 2)) (moulton.ln (1, 0) (2, 2)) ∧
      ¬ Par (moulton.ln (-2, 1) (-3, 2)) (moulton.ln (3, 1) (2, 2))) := by
    rw [ln_pts (some (1 / 2), 2), ln_pts (some (1 / 2), -1 / 2), ln_pts (some 2, 8),
      ln_pts (some 2, -2), ln_pts (some (-1), -1), ln_pts (some (-1 / 2), 4)]
    · simp only [par_iff]; norm_num
    all_goals norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  have e1 : moulton.ln (-4, 0) (1, 0) = pts (some 0, 0) := by
    apply ln_pts <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  have e2 : moulton.ln (-2, 1) (3, 1) = pts (some 0, 1) := by
    apply ln_pts <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  have e3 : moulton.ln (-3, 2) (2, 2) = pts (some 0, 2) := by
    apply ln_pts <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  have ne : ∀ b d : ℝ, b ≠ d → pts (some 0, b) ≠ pts (some 0, d) := fun b d h e =>
    h (congrArg Prod.snd (pts_injective e))
  have n1 := ne 0 1 (by norm_num)
  have n2 := ne 0 2 (by norm_num)
  have n3 := ne 1 2 (by norm_num)
  have par : ∀ b d : ℝ, Par (pts (some 0, b)) (pts (some 0, d)) := fun b d =>
    (par_iff 0 0 b d).mpr rfl
  refine ⟨?_, ⟨by norm_num, ?_, ?_, ?_, main, fun p hp => ?_, fun p hp => ?_⟩, fun h => ?_⟩
  · have form : ∀ m b : ℝ, pts (some m, b) =
        {p | p.2 = b + if m < 0 ∧ 0 < p.1 then 2 * m * p.1 else m * p.1} := fun m b => by
      ext p
      change p.2 = b + Moulton.g m p.1 ↔ p.2 = b + _
      unfold Moulton.g Moulton.bend
      split_ifs <;> grind
    ext l
    constructor
    · rintro ⟨⟨_ | m, b⟩, rfl⟩
      · exact Or.inl ⟨b, rfl⟩
      · exact Or.inr ⟨m, b, form m b⟩
    · rintro (⟨c, rfl⟩ | ⟨m, b, rfl⟩)
      · exact ⟨(none, c), rfl⟩
      · exact ⟨(some m, b), form m b⟩
  · rw [e1, e2, e3]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rw [e1, e2, e3]; exact ⟨n1, n2, n3⟩
  · rw [e1, e2, e3]; exact ⟨par _ _, par _ _, par _ _⟩
  · rw [ln_pts (some (-1), -1)]
    · change p.2 = -1 + Moulton.g (-1) p.1 ↔ _
      rw [Moulton.g, ite_eq_left hp]
    all_goals norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · rw [ln_pts (some (-(1 / 2)), 4)]
    · change p.2 = 4 + Moulton.g (-(1 / 2)) p.1 ↔ _
      rw [Moulton.g, ite_eq_left hp]
    all_goals norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · refine main.2.2 (h.out _ ⟨(some 0, 0), rfl⟩ _ ⟨(some 0, 1), rfl⟩ _ ⟨(some 0, 2), rfl⟩ n1 n2 n3
      (par _ _) (par _ _) (par _ _) (-4, 0) ?_ (1, 0) ?_ (-2, 1) ?_ (3, 1) ?_ (-3, 2) ?_ (2, 2) ?_
      main.1 main.2.1)
    all_goals norm_num [pts, Moulton.Inc, Moulton.g, Moulton.bend]

end Arche.Developments.NinePlayers.Claim10
