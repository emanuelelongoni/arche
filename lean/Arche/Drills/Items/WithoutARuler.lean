import Arche.Drills.Items.ThreePoints
import Arche.Lessons.First.G1Affine.Thales
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WithoutARuler

/-!
Certificates for the drills of `library/drills/dev.geo.affine.thales.without-a-ruler.yaml`.

`IsRatio w v t` says that `v` is not `0` and `w = t v`, so that `t` is the ratio of `w` to `v`. `Par`
says that two flats are parallel; a line is parallel to itself. Both are from
`Arche.Lessons.First.G1Affine.Thales`. Mathlib writes `v +ᵥ P` for `P + v` and `Q -ᵥ P` for the shift
from `P` to `Q`. `E` is the real plane with its lengths and angles, and `Aff ℝ E` is the group of its
affine maps that have an inverse.
-/

open Arche.Lessons.First.G1Affine.Thales Arche.Lessons.First.G1Affine.Group
open Arche.Drills.Items.ThreePoints (E Tri tri_iff_det inner_E existsUnique_aff hasDim_E)

/-! ### What can be compared? -/

/-- `which-ratios`: in the first, the second and the last pair there is exactly one number `t` with
`w = t v`, and it is `-2`, `0` and `3/2`. In the third pair every number will do, so there is more than
one, and in the fourth there is none. In every real vector space there is at most one such number if
`v` is not `0`, and there is exactly one if moreover `w` is a multiple of `v`. -/
theorem which_ratios :
    let one (v w : ℝ × ℝ × ℝ) : Prop := ∃! t : ℝ, w = t • v
    (one (1, -2, 3) (-2, 4, -6) ∧ one (3, 1, 0) (0, 0, 0) ∧ ¬ one (0, 0, 0) (0, 0, 0) ∧
      ¬ one (1, 2, 3) (3, 2, 1) ∧ one (2, 4, 6) (3, 6, 9)) ∧
    ((-2, 4, -6) : ℝ × ℝ × ℝ) = (-2 : ℝ) • (1, -2, 3) ∧
    ((0, 0, 0) : ℝ × ℝ × ℝ) = (0 : ℝ) • (3, 1, 0) ∧
    ((3, 6, 9) : ℝ × ℝ × ℝ) = (3 / 2 : ℝ) • (2, 4, 6) ∧
    (∀ t : ℝ, ((0, 0, 0) : ℝ × ℝ × ℝ) = t • (0, 0, 0)) ∧
    (¬ ∃ t : ℝ, ((3, 2, 1) : ℝ × ℝ × ℝ) = t • (1, 2, 3)) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (v w : V), v ≠ 0 →
      (∀ s t : ℝ, w = s • v → w = t • v → s = t) ∧ ((∃ t : ℝ, w = t • v) → ∃! t : ℝ, w = t • v) := by
  intro one
  have a : ((-2, 4, -6) : ℝ × ℝ × ℝ) = (-2 : ℝ) • (1, -2, 3) := by norm_num
  have b : ((0, 0, 0) : ℝ × ℝ × ℝ) = (0 : ℝ) • (3, 1, 0) := by norm_num
  have c : ((3, 6, 9) : ℝ × ℝ × ℝ) = (3 / 2 : ℝ) • (2, 4, 6) := by norm_num
  have z : ∀ t : ℝ, ((0, 0, 0) : ℝ × ℝ × ℝ) = t • (0, 0, 0) := fun t => by simp
  have n : ¬ ∃ t : ℝ, ((3, 2, 1) : ℝ × ℝ × ℝ) = t • (1, 2, 3) := by
    rintro ⟨t, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    linarith [h.1, h.2.1]
  have u : ∀ {V : Type _} [AddCommGroup V] [Module ℝ V] {v w : V}, v ≠ 0 →
      ∀ s t : ℝ, w = s • v → w = t • v → s = t := fun hv s t hs ht =>
    IsRatio.unique ⟨hv, hs⟩ ⟨hv, ht⟩
  refine ⟨⟨⟨_, a, fun t h => u (by simp) _ _ h a⟩, ⟨_, b, fun t h => u (by simp) _ _ h b⟩,
    fun h => zero_ne_one (h.unique (z 0) (z 1)), fun h => n h.exists,
    ⟨_, c, fun t h => u (by simp) _ _ h c⟩⟩, a, b, c, z, n, fun V _ _ v w hv => ?_⟩
  have u' : ∀ s t : ℝ, w = s • v → w = t • v → s = t := fun s t hs ht =>
    IsRatio.unique ⟨hv, hs⟩ ⟨hv, ht⟩
  exact ⟨u', fun ⟨t, h⟩ => ⟨t, h, fun s hs => u' s t hs h⟩⟩

/-- `three-on-a-line`: the points lie on one line, the four ratios are `3`, `2`, `-1`, `-2` and no
other numbers, and the shifts are those of the explanation. -/
theorem three_on_a_line :
    let A : ℝ × ℝ := (1, 1)
    let B : ℝ × ℝ := (3, 2)
    let C : ℝ × ℝ := (7, 4)
    C ∈ line[ℝ, A, B] ∧
    (∀ t : ℝ, IsRatio (C - A) (B - A) t ↔ t = 3) ∧
    (∀ t : ℝ, IsRatio (C - B) (B - A) t ↔ t = 2) ∧
    (∀ t : ℝ, IsRatio (A - B) (B - A) t ↔ t = -1) ∧
    (∀ t : ℝ, IsRatio (B - C) (B - A) t ↔ t = -2) ∧
    B - A = (2, 1) ∧ C - A = (6, 3) ∧ C - B = (4, 2) ∧ B - C = (-4, -2) := by
  intro A B C
  have key : ∀ {w v : ℝ × ℝ} {s : ℝ}, IsRatio w v s → ∀ t, IsRatio w v t ↔ t = s :=
    fun h t => ⟨fun h' => h'.unique h, fun e => e ▸ h⟩
  have h0 : B - A ≠ 0 := by norm_num [A, B]
  refine ⟨mem_line.2 ⟨3, by norm_num [A, B, C]⟩, key ⟨h0, ?_⟩, key ⟨h0, ?_⟩, key ⟨h0, ?_⟩,
    key ⟨h0, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [A, B, C]

/-- Something about a figure of `n` points of the plane, namely its value `q F` for the figures `F` of
the kind `D`, can always be found from the image of the figure under an unknown affine map with an
inverse: there is a rule `r` that reads it off from the new figure alone. -/
def Found {n : ℕ} {β : Type*} (D : Set (Fin n → E)) (q : (Fin n → E) → β) : Prop :=
  ∃ r : (Fin n → E) → β, ∀ g : Aff ℝ E, ∀ F ∈ D, r (fun i => g.1 (F i)) = q F

/-- What is the same in the new figure can be found from it. -/
theorem found_of_kept {n : ℕ} {β : Type*} {D : Set (Fin n → E)} {q : (Fin n → E) → β}
    (h : ∀ g : Aff ℝ E, ∀ F ∈ D, q (fun i => g.1 (F i)) = q F) : Found D q := ⟨q, h⟩

/-- What one map changes cannot be found: the new figure could also be the old one. -/
theorem not_found {n : ℕ} {β : Type*} {D : Set (Fin n → E)} {q : (Fin n → E) → β} (g : Aff ℝ E)
    (F : Fin n → E) (hF : F ∈ D) (hg : (fun i => g.1 (F i)) ∈ D)
    (h : q (fun i => g.1 (F i)) ≠ q F) : ¬ Found D q := fun ⟨_, hr⟩ =>
  h ((hr 1 _ hg).symm.trans (hr g F hF))

/-- An affine map moves the shifts by its linear part. -/
theorem aff_sub (g : Aff ℝ E) (P Q : E) : g.1 Q - g.1 P = lin ℝ E g (Q - P) := by
  have h := lin_spec g P (Q - P)
  simp only [vadd_eq_add, sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- An affine map with an inverse keeps every ratio of two shifts. -/
theorem ratio_kept (g : Aff ℝ E) (P Q R S : E) (t : ℝ) :
    IsRatio (g.1 S - g.1 R) (g.1 Q - g.1 P) t ↔ IsRatio (S - R) (Q - P) t := by
  simp only [IsRatio, aff_sub, ← map_smul, ne_eq, EmbeddingLike.map_eq_zero_iff,
    EmbeddingLike.apply_eq_iff_eq]

/-- The map `(x, y) ↦ (x, 2 y)`: it doubles all heights and keeps every point of the ground. -/
noncomputable def stretch : Aff ℝ E :=
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun v => !₂[v 0, 2 * v 1]
      invFun := fun v => !₂[v 0, v 1 / 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp; ring
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp; ring }
  ⟨L.toEquiv, L.toLinearMap, fun P v => L.map_add v P⟩

theorem stretch_apply (x y : ℝ) : stretch.1 !₂[x, y] = !₂[x, 2 * y] := by
  change (!₂[(!₂[x, y] : E) 0, 2 * (!₂[x, y] : E) 1] : E) = _
  simp

/-- The points `F 0`, `F 1` and the points `F 2`, `F 3` are the ends of two parallel segments. -/
def ParallelSegments (F : Fin 4 → E) : Prop :=
  F 0 ≠ F 1 ∧ F 2 ≠ F 3 ∧ Par line[ℝ, F 0, F 1] line[ℝ, F 2, F 3]

open EuclideanGeometry in
/-- `what-is-kept`: from the image of a figure under an unknown affine map with an inverse one can find
whether a point was the midpoint of two others, how many times as long as each other two parallel
segments were, and in which ratio a point divided a segment (for a point inside the segment there is
exactly one such ratio, and it is positive). For all three the rule is to read the same thing off from
the new figure. One cannot find which of two sides of a triangle was longer, nor whether two lines met
at a right angle. The map that doubles all heights changes which side is longer for the sides `(3, 0)`
and `(0, 2)`, and it changes the right angle between the sides `(1, 1)` and `(1, -1)`; but the right
angle between a side on the ground and an upright one stays. All ratios of two shifts are kept, and a
square can become any parallelogram. -/
theorem what_is_kept :
    (Found Set.univ fun F : Fin 3 → E => F 2 = midpoint ℝ (F 0) (F 1)) ∧
    (¬ Found {F : Fin 3 → E | Tri (F 0) (F 1) (F 2)} fun F => dist (F 0) (F 1) < dist (F 0) (F 2)) ∧
    (Found {F | ParallelSegments F} fun F => dist (F 2) (F 3) / dist (F 0) (F 1)) ∧
    (¬ Found {F : Fin 3 → E | Tri (F 0) (F 1) (F 2)} fun F => ∠ (F 1) (F 0) (F 2) = Real.pi / 2) ∧
    ((Found Set.univ fun F : Fin 3 → E => {t : ℝ | IsRatio (F 2 - F 0) (F 1 - F 2) t}) ∧
      ∀ A B C : E, Sbtw ℝ A C B → ∃ t : ℝ, 0 < t ∧ {t : ℝ | IsRatio (C - A) (B - C) t} = {t}) ∧
    -- the rule is to read the same thing off from the new figure
    ((∀ (g : Aff ℝ E) (P Q R S : E) (t : ℝ),
        IsRatio (g.1 S - g.1 R) (g.1 Q - g.1 P) t ↔ IsRatio (S - R) (Q - P) t) ∧
      (∀ (g : Aff ℝ E) (A B : E), g.1 (midpoint ℝ A B) = midpoint ℝ (g.1 A) (g.1 B)) ∧
      ∀ (g : Aff ℝ E) (F : Fin 4 → E), ParallelSegments F → ParallelSegments (fun i => g.1 (F i)) ∧
        dist (g.1 (F 2)) (g.1 (F 3)) / dist (g.1 (F 0)) (g.1 (F 1)) =
          dist (F 2) (F 3) / dist (F 0) (F 1)) ∧
    -- the map that doubles all heights
    ((∀ x y : ℝ, stretch.1 !₂[x, y] = !₂[x, 2 * y]) ∧
      (dist (!₂[0, 0] : E) !₂[0, 2] < dist (!₂[0, 0] : E) !₂[3, 0] ∧
        dist (stretch.1 !₂[0, 0]) (stretch.1 !₂[3, 0]) <
          dist (stretch.1 !₂[0, 0]) (stretch.1 !₂[0, 2])) ∧
      (inner ℝ (!₂[1, 1] - !₂[0, 0] : E) (!₂[1, -1] - !₂[0, 0]) = 0 ∧
        inner ℝ (stretch.1 !₂[1, 1] - stretch.1 !₂[0, 0])
          (stretch.1 !₂[1, -1] - stretch.1 !₂[0, 0]) ≠ 0) ∧
      ∀ x y : ℝ, inner ℝ (stretch.1 !₂[x, 0] - stretch.1 !₂[0, 0])
        (stretch.1 !₂[0, y] - stretch.1 !₂[0, 0]) = 0) ∧
    (∀ A B C : E, Tri A B C → ∃ g : Aff ℝ E, g.1 !₂[0, 0] = A ∧ g.1 !₂[1, 0] = B ∧
      g.1 !₂[0, 1] = C ∧ g.1 !₂[1, 1] = B + C - A) := by
  have mid : ∀ (g : Aff ℝ E) (A B : E), g.1 (midpoint ℝ A B) = midpoint ℝ (g.1 A) (g.1 B) := by
    intro g A B
    obtain ⟨F, hF⟩ := ThreePoints.isAffine_iff_exists.1 g.2
    rw [← hF, F.map_midpoint]
  have seg : ∀ (g : Aff ℝ E) (F : Fin 4 → E), ParallelSegments F →
      ParallelSegments (fun i => g.1 (F i)) ∧
        dist (g.1 (F 2)) (g.1 (F 3)) / dist (g.1 (F 0)) (g.1 (F 1)) =
          dist (F 2) (F 3) / dist (F 0) (F 1) := by
    rintro g F ⟨h1, h2, h3⟩
    obtain ⟨r, hr, e⟩ := (par_iff h1 h2).1 h3
    have i1 := g.1.injective.ne h1
    have e' : g.1 (F 3) - g.1 (F 2) = r • (g.1 (F 1) - g.1 (F 0)) := by
      rw [aff_sub, aff_sub, ← map_smul]
      exact congrArg _ e
    refine ⟨⟨i1, g.1.injective.ne h2, (par_iff i1 (g.1.injective.ne h2)).2 ⟨r, hr, e'⟩⟩, ?_⟩
    have q : ∀ {A B C D : E}, A ≠ B → D - C = r • (B - A) → dist C D / dist A B = |r| := by
      intro A B C D h e
      rw [dist_comm C D, dist_comm A B, dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_eq_abs,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))]
    rw [q i1 e', q h1 e]
  refine ⟨found_of_kept fun g F _ => ?_, ?_, found_of_kept fun g F hF => (seg g F hF).2, ?_,
    ⟨found_of_kept fun g F _ => Set.ext fun t => ratio_kept g _ _ _ _ t, fun A B C h => ?_⟩,
    ⟨ratio_kept, mid, seg⟩, ⟨stretch_apply, ?_, ?_, fun x y => ?_⟩, fun A B C h => ?_⟩
  · simp only [← mid, EmbeddingLike.apply_eq_iff_eq]
  · refine not_found stretch ![!₂[0, 0], !₂[3, 0], !₂[0, 2]] (tri_iff_det.2 (by simp))
      (tri_iff_det.2 (by simp [stretch_apply])) ?_
    simp only [Matrix.cons_val, stretch_apply, ne_eq, eq_iff_iff]
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  · refine not_found stretch ![!₂[0, 0], !₂[1, 1], !₂[1, -1]] (tri_iff_det.2 (by norm_num))
      (tri_iff_det.2 (by norm_num [stretch_apply])) ?_
    simp only [Matrix.cons_val, stretch_apply, ne_eq, eq_iff_iff, EuclideanGeometry.angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_E, vsub_eq_sub]
    norm_num
  · obtain ⟨⟨s, ⟨h0, h1⟩, rfl⟩, h2, h3⟩ := h
    have hAB : A ≠ B := by
      rintro rfl
      simp at h2
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at h2
    have hs1 : s ≠ 1 := by
      rintro rfl
      simp at h3
    have p1 : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne h1 hs1)
    have hR : IsRatio (AffineMap.lineMap A B s - A) (B - AffineMap.lineMap A B s) (s / (1 - s)) := by
      refine ⟨sub_ne_zero.2 h3.symm, ?_⟩
      have e : s = s / (1 - s) * (1 - s) := (div_mul_cancel₀ _ p1.ne').symm
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      calc s • (B - A) + A - A = (s / (1 - s) * (1 - s)) • (B - A) := by
            rw [← e, add_sub_cancel_right]
        _ = _ := by module
    exact ⟨_, div_pos (lt_of_le_of_ne h0 hs0.symm) p1,
      Set.ext fun t => ⟨fun h => h.unique hR, fun h => h ▸ hR⟩⟩
  · simp only [stretch_apply]
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  · simp only [stretch_apply, inner_E]
    norm_num
  · simp [stretch_apply, inner_E]
  · obtain ⟨g, ⟨hA, hB, hC⟩, -⟩ := existsUnique_aff hasDim_E
      (tri_iff_det.2 (by simp) : Tri !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1]) h
    refine ⟨g, hA, hB, hC, ?_⟩
    have h1 := aff_sub g !₂[0, 1] !₂[1, 1]
    rw [show (!₂[1, 1] - !₂[0, 1] : E) = !₂[1, 0] - !₂[0, 0] by
      ext i; fin_cases i <;> simp, ← aff_sub, hA, hB, hC] at h1
    rw [eq_add_of_sub_eq h1]
    abel

/-! ### Three parallels -/

section Sun

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In the sun, `s` is the shadow of the upright shift `u`: it is a shift along the ground `G`, and it
leads to the same place as `u` and then a shift along the ray `r`. -/
def IsShadow (G : Submodule ℝ V) (r u s : V) : Prop := s ∈ G ∧ ∃ c : ℝ, s - u = c • r

/-- If no ray runs along the ground, the shadow of `t u` is `t` times the shadow of `u`. -/
theorem shadow_smul {G : Submodule ℝ V} {r u s s' : V} {t : ℝ} (hr : r ∉ G) (h : IsShadow G r u s)
    (h' : IsShadow G r (t • u) s') : s' = t • s := by
  obtain ⟨hs, c, hc⟩ := h
  obtain ⟨hs', c', hc'⟩ := h'
  have e : s' - t • s = (c' - t * c) • r := by
    rw [sub_smul, mul_smul, ← hc, ← hc']
    module
  have hm : (c' - t * c) • r ∈ G := e ▸ G.sub_mem hs' (G.smul_mem t hs)
  have h0 : c' - t * c = 0 := by
    by_contra h0
    exact hr ((G.smul_mem_iff h0).1 hm)
  rw [h0, zero_smul] at e
  exact sub_eq_zero.1 e

end Sun

/-- `tree-and-wall`: `e` is the upright shift of one centimetre, `G` is the level ground, and all rays
have the direction `r`, which does not lie in `G`. A pace is `pace` units of length long, for any
positive number `pace`. If the shadow of `120 e` is `4` paces long and that of the tree `H e` is `30`
paces long, then `H = 900`, and the shadow of the pole `300 e` is `10` paces long. This can happen for
every length of a pace, so the two answers do not depend on it, and it cannot be found from the
data. -/
theorem tree_and_wall :
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Submodule ℝ V) (r e : V)
      (pace H : ℝ) (stick tree pole : V), r ∉ G → 0 < pace → 0 < H →
      IsShadow G r ((120 : ℝ) • e) stick → ‖stick‖ = 4 * pace →
      IsShadow G r (H • e) tree → ‖tree‖ = 30 * pace →
      IsShadow G r ((300 : ℝ) • e) pole →
      H = 900 ∧ ‖pole‖ = 10 * pace ∧ tree = (30 / 4 : ℝ) • stick ∧ pole = (5 / 2 : ℝ) • stick) ∧
    (∀ pace : ℝ, 0 < pace → ∃ (G : Submodule ℝ (ℝ × ℝ)) (r e stick tree pole : ℝ × ℝ),
      r ∉ G ∧ ‖e‖ = 1 ∧ IsShadow G r ((120 : ℝ) • e) stick ∧ ‖stick‖ = 4 * pace ∧
      IsShadow G r ((900 : ℝ) • e) tree ∧ ‖tree‖ = 30 * pace ∧
      IsShadow G r ((300 : ℝ) • e) pole ∧ ‖pole‖ = 10 * pace) ∧
    ((30 / 4 : ℝ) * 120 = 900 ∧ (300 / 120 : ℝ) = 5 / 2 ∧ (5 / 2 : ℝ) * 4 = 10) := by
  refine ⟨?_, fun pace hp => ?_, by norm_num⟩
  · intro V _ _ G r e pace H stick tree pole hr hp hH h1 n1 h2 n2 h3
    have e2 : tree = (H / 120) • stick := shadow_smul hr h1 (by
      rwa [smul_smul, div_mul_cancel₀ _ (by norm_num)])
    have e3 : pole = (5 / 2 : ℝ) • stick := shadow_smul hr h1 (by
      rw [smul_smul]; norm_num; exact h3)
    have hH' : H = 900 := by
      rw [e2, norm_smul, n1, Real.norm_of_nonneg (by positivity)] at n2
      have : (H / 120 * 4 - 30) * pace = 0 := by linear_combination n2
      have := (mul_eq_zero.1 this).resolve_right hp.ne'
      linarith
    refine ⟨hH', ?_, ?_, e3⟩
    · rw [e3, norm_smul, n1, Real.norm_of_nonneg (by norm_num)]
      ring
    · rw [e2, hH']
      norm_num
  · have sh : ∀ h : ℝ, IsShadow (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) (pace, -30)
        (h • ((0, 1) : ℝ × ℝ)) (h / 30 * pace, 0) := fun h =>
      ⟨by simp, h / 30, by ext <;> simp⟩
    have nm : ∀ a : ℝ, 0 ≤ a → ‖((a * pace, 0) : ℝ × ℝ)‖ = a * pace := fun a ha => by
      have := mul_nonneg ha hp.le
      rw [Prod.norm_mk, norm_zero, Real.norm_of_nonneg this, max_eq_left this]
    refine ⟨_, _, (0, 1), _, _, _, by simp, by simp [Prod.norm_mk], sh 120, ?_, sh 900, ?_, sh 300,
      ?_⟩ <;> rw [nm _ (by norm_num)] <;> norm_num

/-- The plane of the points of space whose second coordinate is `c`. -/
def plane (c : ℝ) : AffineSubspace ℝ (ℝ × ℝ × ℝ) :=
  AffineSubspace.mk' (0, c, 0) (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem mem_plane {c : ℝ} {P : ℝ × ℝ × ℝ} : P ∈ plane c ↔ P.2.1 = c := by
  simp [plane, AffineSubspace.mem_mk', sub_eq_zero]

theorem finrank_plane (c : ℝ) : Module.finrank ℝ (plane c).direction = 2 := by
  rw [plane, AffineSubspace.direction_mk']
  set f := LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 fun x => ⟨(0, x, 0), rfl⟩, finrank_top] at h
  simp only [Module.finrank_prod, Module.finrank_self] at h
  omega

/-- `three-planes`: whenever three parallel planes cut a line in exactly the points `A`, `B`, `C` and a
second line in exactly the points `A'`, `B'`, `C'`, with the given coordinates, `C'` is `(8, 3, -2)`.
The planes `y = 0`, `y = 1`, `y = 3` do this. The ratio is `3`. The two lines do not lie in one
plane, since three shifts between their points are linearly independent. -/
theorem three_planes :
    let A : ℝ × ℝ × ℝ := (0, 0, 0)
    let B : ℝ × ℝ × ℝ := (1, 1, 0)
    let C : ℝ × ℝ × ℝ := (3, 3, 0)
    let A' : ℝ × ℝ × ℝ := (2, 0, 1)
    let B' : ℝ × ℝ × ℝ := (4, 1, 0)
    let Cut (p q r l l' : AffineSubspace ℝ (ℝ × ℝ × ℝ)) (C' : ℝ × ℝ × ℝ) : Prop :=
      (Module.finrank ℝ p.direction = 2 ∧ q.direction = p.direction ∧ r.direction = p.direction) ∧
      (IsLine l ∧ IsLine l') ∧
      ((p ∩ l : Set (ℝ × ℝ × ℝ)) = {A} ∧ (q ∩ l : Set (ℝ × ℝ × ℝ)) = {B} ∧
        (r ∩ l : Set (ℝ × ℝ × ℝ)) = {C}) ∧
      ((p ∩ l' : Set (ℝ × ℝ × ℝ)) = {A'} ∧ (q ∩ l' : Set (ℝ × ℝ × ℝ)) = {B'} ∧
        (r ∩ l' : Set (ℝ × ℝ × ℝ)) = {C'})
    (∀ p q r l l' C', Cut p q r l l' C' → C' = (8, 3, -2)) ∧
    Cut (plane 0) (plane 1) (plane 3) line[ℝ, A, B] line[ℝ, A', B'] (8, 3, -2) ∧
    IsRatio (C - A) (B - A) (3 : ℝ) ∧
    A' + (3 : ℝ) • (B' - A') = (8, 3, -2) ∧ B' - A' = (2, 1, -1) ∧
    LinearIndependent ℝ ![B - A, B' - A', A' - A] := by
  intro A B C A' B' Cut
  have hr : IsRatio (C - A) (B - A) (3 : ℝ) := ⟨by simp [A, B], by norm_num [A, B, C]⟩
  refine ⟨?_, ?_, hr, by norm_num [A', B'], by norm_num [A', B'], ?_⟩
  · rintro p q r l l' C' ⟨⟨-, hq, hr'⟩, ⟨hl, hl'⟩, ⟨a, b, c⟩, a', b', c'⟩
    have mem : ∀ {s t : Set (ℝ × ℝ × ℝ)} {P}, s ∩ t = {P} → P ∈ s ∧ P ∈ t := fun {s t P} h =>
      (h.symm ▸ Set.mem_singleton P : P ∈ s ∩ t)
    have hAB : A ≠ B := by simp [A, B]
    have hW : ¬ l.direction ≤ p.direction := fun h => hAB (by
      have h1 : B ∈ p := (AffineSubspace.vsub_right_mem_direction_iff_mem (mem a).1 B).1
        (h (AffineSubspace.vsub_mem_direction (mem b).2 (mem a).2))
      have h2 : B ∈ (p ∩ l : Set (ℝ × ℝ × ℝ)) := ⟨h1, (mem b).2⟩
      rw [a] at h2
      exact h2.symm)
    obtain ⟨-, t, h1, h2⟩ := part_a p.direction l l' hl hl' hW (mem a).2 (mem b).2 (mem c).2 hAB
      (mem a').2 (mem b').2 (mem c').2 (AffineSubspace.vsub_mem_direction (mem a').1 (mem a).1)
      (hq ▸ AffineSubspace.vsub_mem_direction (mem b').1 (mem b).1)
      (hr' ▸ AffineSubspace.vsub_mem_direction (mem c').1 (mem c).1)
    obtain rfl : t = 3 := h1.unique hr
    rw [eq_add_of_sub_eq h2.2]
    norm_num [A', B']
  · have dir : ∀ c, (plane c).direction = (plane 0).direction := fun c => by
      rw [plane, plane, AffineSubspace.direction_mk', AffineSubspace.direction_mk']
    have cut : ∀ (c : ℝ) (P Q : ℝ × ℝ × ℝ), P.2.1 = 0 → Q.2.1 = 1 →
        (plane c ∩ line[ℝ, P, Q] : Set (ℝ × ℝ × ℝ)) = {P + c • (Q - P)} := by
      intro c P Q hP hQ
      ext R
      rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, mem_plane, mem_line,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, t, ht⟩
        have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) ht
        simp only [vsub_eq_sub, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst,
          smul_eq_mul, hP, hQ, h] at h1
        obtain rfl : c = t := by linarith
        rw [add_comm]
        exact eq_add_of_sub_eq ht
      · rintro rfl
        exact ⟨by simp [hP, hQ], c, by simp⟩
    refine ⟨⟨finrank_plane 0, dir 1, dir 3⟩, ⟨isLine_line (by simp [A, B]),
      isLine_line (by simp [A', B'])⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      rw [cut _ _ _ rfl rfl] <;> norm_num [A, B, C, A', B']
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val, A, B, A', B', Prod.mk_sub_mk, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at hg
    obtain ⟨h1, h2, h3⟩ := hg
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
    · change g 2 = 0; linarith

/-- A lamp hangs at the height `H` above the point `0` of the floor, which is the plane `E`. A point of
space is a point of the floor and a height. A thin stick stands on the floor in `F` and has the height
`h`. The tip of its shadow is `T`: the ray from the lamp through the top of the stick meets the floor
there. -/
def LampTip (H : ℝ) (F : E) (h : ℝ) (T : E) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ((T, 0) : E × ℝ) = (0, H) + r • ((F, h) - (0, H))

/-- The stick of the height `h` in `F` has exactly one shadow, and its tip is `H / (H - h)` times as
far from the point below the lamp as its foot. -/
theorem lampTip_iff {H h : ℝ} (h0 : 0 < h) (hH : h < H) (F T : E) :
    LampTip H F h T ↔ T = (H / (H - h)) • F := by
  have p : 0 < H - h := sub_pos.2 hH
  constructor
  · rintro ⟨r, -, e⟩
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, sub_zero, zero_add,
      smul_eq_mul] at e
    obtain ⟨e1, e2⟩ := e
    rw [e1, eq_div_of_mul_eq p.ne' (by linarith : r * (H - h) = H)]
  · rintro rfl
    refine ⟨H / (H - h), (div_pos (h0.trans hH) p).le, ?_⟩
    ext1
    · simp
    · have : H / (H - h) * (H - h) = H := div_mul_cancel₀ _ p.ne'
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      linarith

/-- The shadow, as a shift from the foot of the stick to the tip. -/
theorem lamp_shadow {H h : ℝ} (h0 : 0 < h) (hH : h < H) {F T : E} (hT : LampTip H F h T) :
    T - F = (h / (H - h)) • F ∧ dist F T = h / (H - h) * ‖F‖ := by
  have p : 0 < H - h := sub_pos.2 hH
  have e : T - F = (h / (H - h)) • F := by
    rw [(lampTip_iff h0 hH F T).1 hT]
    have : H / (H - h) = 1 + h / (H - h) := by field_simp; ring
    rw [this]
    module
  exact ⟨e, by rw [dist_comm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (div_pos h0 p).le]⟩

/-- `a-lamp`: the shadow of the second stick need not be twice as long as that of the first. In general
a stick of the height `h` at the distance `d` from the point below the lamp has exactly one shadow,
and its length is `h d / (H - h)`. For a lamp at the height `3` and sticks of the heights `1` and `2`
at the distance `1`, in one place or in two, the lengths are `1/2` and `2`, and the two rays past
their tops are not parallel. Two sticks of the heights `h` and `2h` at the same distance never have
shadows in the ratio `2`; the second is always longer than that. With other distances the ratio can
be `2`. The shadow of one stick changes whenever its foot moves, and its length changes whenever the
distance does. -/
theorem a_lamp :
    (¬ ∀ (H h : ℝ) (F G S T : E), 0 < h → 2 * h < H → F ≠ 0 → G ≠ 0 →
      LampTip H F h S → LampTip H G (2 * h) T → dist G T = 2 * dist F S) ∧
    (∀ (H h : ℝ) (F : E), 0 < h → h < H →
      (∃! T, LampTip H F h T) ∧ ∀ T, LampTip H F h T → dist F T = h / (H - h) * ‖F‖) ∧
    (∀ F G S T : E, ‖F‖ = 1 → ‖G‖ = 1 → LampTip 3 F 1 S → LampTip 3 G 2 T →
      dist F S = 1 / 2 ∧ dist G T = 2 ∧
      ¬ ∃ c : ℝ, ((G, 2) - (0, 3) : E × ℝ) = c • ((F, 1) - (0, 3))) ∧
    (∀ (H h : ℝ) (F G S T : E), 0 < h → 2 * h < H → F ≠ 0 → ‖G‖ = ‖F‖ →
      LampTip H F h S → LampTip H G (2 * h) T → 2 * dist F S < dist G T) ∧
    (∃ F G S T : E, F ≠ 0 ∧ G ≠ 0 ∧ LampTip 3 F 1 S ∧ LampTip 3 G 2 T ∧ dist G T = 2 * dist F S) ∧
    (∀ (H h : ℝ) (F G S T : E), 0 < h → h < H → LampTip H F h S → LampTip H G h T →
      (T - G = S - F ↔ G = F) ∧ (dist G T = dist F S ↔ ‖G‖ = ‖F‖)) := by
  have len : ∀ (H h : ℝ) (F : E), 0 < h → h < H →
      (∃! T, LampTip H F h T) ∧ ∀ T, LampTip H F h T → dist F T = h / (H - h) * ‖F‖ :=
    fun H h F h0 hH => ⟨⟨_, (lampTip_iff h0 hH F _).2 rfl, fun T => (lampTip_iff h0 hH F T).1⟩,
      fun T hT => (lamp_shadow h0 hH hT).2⟩
  have more : ∀ (H h : ℝ) (F G S T : E), 0 < h → 2 * h < H → F ≠ 0 → ‖G‖ = ‖F‖ →
      LampTip H F h S → LampTip H G (2 * h) T → 2 * dist F S < dist G T := by
    intro H h F G S T h0 hH hF hG hS hT
    rw [(len H h F h0 (by linarith)).2 S hS, (len H (2 * h) G (by linarith) hH).2 T hT, hG,
      ← mul_assoc, ← mul_div_assoc]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)) (norm_pos_iff.2 hF)
  have n1 : ‖(!₂[1, 0] : E)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have z1 : (!₂[1, 0] : E) ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  refine ⟨fun h => ?_, len, fun F G S T hF hG hS hT => ⟨?_, ?_, ?_⟩, more, ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := (len 3 1 !₂[1, 0] (by norm_num) (by norm_num)).1
    obtain ⟨T, hT, -⟩ := (len 3 (2 * 1) !₂[1, 0] (by norm_num) (by norm_num)).1
    exact (more 3 1 _ _ S T one_pos (by norm_num) z1 rfl hS hT).ne'
      (h 3 1 _ _ S T one_pos (by norm_num) z1 z1 hS hT)
  · rw [(len 3 1 F (by norm_num) (by norm_num)).2 S hS, hF]
    norm_num
  · rw [(len 3 2 G (by norm_num) (by norm_num)).2 T hT, hG]
    norm_num
  · rintro ⟨c, hc⟩
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq, sub_zero, smul_eq_mul] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain rfl : c = 1 / 2 := by linarith
    have := congrArg norm h1
    rw [norm_smul, hF, hG] at this
    norm_num at this
  · obtain ⟨S, hS, -⟩ := (len 3 1 ((2 : ℝ) • !₂[1, 0]) (by norm_num) (by norm_num)).1
    obtain ⟨T, hT, -⟩ := (len 3 2 !₂[1, 0] (by norm_num) (by norm_num)).1
    refine ⟨_, _, S, T, smul_ne_zero two_ne_zero z1, z1, hS, hT, ?_⟩
    rw [(len 3 1 _ (by norm_num) (by norm_num)).2 S hS, (len 3 2 _ (by norm_num) (by norm_num)).2 T hT,
      norm_smul, n1]
    norm_num
  · intro H h F G S T h0 hH hS hT
    have p : h / (H - h) ≠ 0 := (div_pos h0 (sub_pos.2 hH)).ne'
    rw [(lamp_shadow h0 hH hS).1, (lamp_shadow h0 hH hT).1, (lamp_shadow h0 hH hS).2,
      (lamp_shadow h0 hH hT).2]
    exact ⟨(smul_right_injective E p).eq_iff, mul_right_inj' p⟩

/-! ### Larger and smaller -/

section Homotheties

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The homothety `P ↦ O + t (P - O)` with the centre `O` and the ratio `t`. -/
def hom (O : X) (t : ℝ) (P : X) : X := t • (P -ᵥ O : V) +ᵥ O

end Homotheties

/-- `find-the-centre`: a homothety with the ratio `3` sends `(1, 1)` to `(5, 7)` exactly when its centre
is `(-1, -2)`, and then it sends `(0, 0)` to `(2, 4)`. The formulas of the explanation hold for every
centre. -/
theorem find_the_centre :
    (∀ O : ℝ × ℝ, hom O 3 (1, 1) = (5, 7) ↔ O = (-1, -2)) ∧
    (∀ O : ℝ × ℝ, hom O 3 (1, 1) = (5, 7) → hom O 3 (0, 0) = (2, 4)) ∧
    (∀ O : ℝ × ℝ, hom O 3 (1, 1) = (3 : ℝ) • (1, 1) - (2 : ℝ) • O ∧
      hom O 3 (0, 0) = -(2 : ℝ) • O ∧
      hom O 3 (0, 0) - hom O 3 (1, 1) = (-3, -3)) ∧
    ((0, 0) - (1, 1) : ℝ × ℝ) = (-1, -1) ∧ ((5, 7) + (-3, -3) : ℝ × ℝ) = (2, 4) ∧
    (2 : ℝ) • ((-1, -2) : ℝ × ℝ) = (-2, -4) := by
  have key : ∀ O : ℝ × ℝ, hom O 3 (1, 1) = (5, 7) ↔ O = (-1, -2) := by
    rintro ⟨x, y⟩
    simp only [hom, vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  refine ⟨key, fun O h => ?_, fun O => ⟨?_, ?_, ?_⟩, by norm_num, by norm_num, by norm_num⟩
  · rw [(key O).1 h]
    norm_num [hom]
  all_goals ext <;> simp [hom] <;> ring

/-- `which-are-parallel`: for `B = (2s, 0)` and `B' = (0, 3s')`, both different from `O`, the ratios of
`B` to `A` and of `B'` to `A'` from `O` are `s` and `s'`, and the lines `AA'` and `BB'` are parallel
exactly when `s = s'`. So the first, the third and the last pair give parallels and the other two do
not. In the second pair both points were moved by `2` along their axes. -/
theorem which_are_parallel :
    let O : ℝ × ℝ := (0, 0)
    let A : ℝ × ℝ := (2, 0)
    let A' : ℝ × ℝ := (0, 3)
    let par (B B' : ℝ × ℝ) : Prop := B ≠ B' ∧ Par line[ℝ, B, B'] line[ℝ, A, A']
    (par (4, 0) (0, 6) ∧ ¬ par (4, 0) (0, 5) ∧ par (-2, 0) (0, -3) ∧ ¬ par (3, 0) (0, 4) ∧
      par (1, 0) (0, 3 / 2)) ∧
    (∀ s s' : ℝ, s ≠ 0 → s' ≠ 0 → IsRatio ((2 * s, 0) - O) (A - O) s ∧
      IsRatio ((0, 3 * s') - O) (A' - O) s' ∧ (par (2 * s, 0) (0, 3 * s') ↔ s = s')) ∧
    ((4, 0) = (2 * (2 : ℝ), (0 : ℝ)) ∧ (0, 6) = ((0 : ℝ), 3 * (2 : ℝ)) ∧
      (0, 5) = ((0 : ℝ), 3 * (5 / 3 : ℝ)) ∧ (-2, 0) = (2 * (-1 : ℝ), (0 : ℝ)) ∧
      (0, -3) = ((0 : ℝ), 3 * (-1 : ℝ)) ∧ (3, 0) = (2 * (3 / 2 : ℝ), (0 : ℝ)) ∧
      (0, 4) = ((0 : ℝ), 3 * (4 / 3 : ℝ)) ∧ (1, 0) = (2 * (1 / 2 : ℝ), (0 : ℝ)) ∧
      (0, 3 / 2) = ((0 : ℝ), 3 * (1 / 2 : ℝ))) ∧
    ((4, 0) - A = (2, 0) ∧ (0, 5) - A' = (0, 2)) := by
  intro O A A' par
  have key : ∀ s s' : ℝ, s ≠ 0 → s' ≠ 0 → (par (2 * s, 0) (0, 3 * s') ↔ s = s') := by
    intro s s' hs hs'
    have hB : ((2 * s, 0) : ℝ × ℝ) ≠ (0, 3 * s') := by simp [hs]
    have hA : A ≠ A' := by simp [A, A']
    simp only [par, ne_eq, hB, not_false_eq_true, true_and]
    rw [Par, or_comm, ← Par, par_iff hA hB]
    simp only [A, A', vsub_eq_sub, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · rintro ⟨r, -, h1, h2⟩
      linarith
    · rintro rfl
      exact ⟨s, hs, by ring, by ring⟩
  have e : (4, 0) = (2 * (2 : ℝ), (0 : ℝ)) ∧ (0, 6) = ((0 : ℝ), 3 * (2 : ℝ)) ∧
      (0, 5) = ((0 : ℝ), 3 * (5 / 3 : ℝ)) ∧ (-2, 0) = (2 * (-1 : ℝ), (0 : ℝ)) ∧
      (0, -3) = ((0 : ℝ), 3 * (-1 : ℝ)) ∧ (3, 0) = (2 * (3 / 2 : ℝ), (0 : ℝ)) ∧
      (0, 4) = ((0 : ℝ), 3 * (4 / 3 : ℝ)) ∧ (1, 0) = (2 * (1 / 2 : ℝ), (0 : ℝ)) ∧
      (0, 3 / 2) = ((0 : ℝ), 3 * (1 / 2 : ℝ)) := by norm_num
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := id e
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun s s' hs hs' => ⟨⟨by simp [O, A], by simp [O, A, mul_comm]⟩,
    ⟨by simp [O, A'], by simp [O, A', mul_comm]⟩, key s s' hs hs'⟩, e, by norm_num [A, A']⟩
  · rw [e1, e2, key _ _ (by norm_num) (by norm_num)]
  · rw [e1, e3, key _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [e4, e5, key _ _ (by norm_num) (by norm_num)]
  · rw [e6, e7, key _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [e8, e9, key _ _ (by norm_num) (by norm_num)]

/-- `one-after-the-other`: in every real affine space, and so in the plane, for any two different
centres the homothety with the ratio `2` and then that with the ratio `1/2` give the shift by
`(O' - O)/2`, which is not `0`. The result never keeps all points where they are (in fact it keeps
none), and it is no homothety with the ratio `1`, whatever the centre, for such a homothety keeps
every point. So the kind of the result does not depend on the centres. The point `O` goes to the
midpoint of `O` and `O'`. -/
theorem one_after_the_other (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (O O' : X)
    (h : O ≠ O') :
    let f : X → X := hom O' (1 / 2) ∘ hom O 2
    let v : V := (1 / 2 : ℝ) • (O' -ᵥ O)
    ((∀ P, f P = v +ᵥ P) ∧ v ≠ 0) ∧
    (f ≠ id ∧ ∀ P, f P ≠ P) ∧
    (∀ C : X, f ≠ hom C 1 ∧ hom C 1 = (id : X → X)) ∧
    (hom O 2 O = O ∧ f O = midpoint ℝ O O') ∧
    ((∀ (C P Q : X) (t : ℝ), hom C t Q -ᵥ hom C t P = t • (Q -ᵥ P : V)) ∧ (1 / 2 : ℝ) * 2 = 1 ∧
      ∀ P Q : X, f Q -ᵥ f P = (Q -ᵥ P : V)) := by
  intro f v
  have hv : v ≠ 0 := smul_ne_zero (by norm_num) (vsub_ne_zero.2 h.symm)
  have hf : ∀ P, f P = v +ᵥ P := by
    intro P
    apply vsub_left_injective O
    simp only [f, v, hom, Function.comp_apply, vadd_vsub_assoc]
    rw [← neg_vsub_eq_vsub_rev O' O]
    module
  have hp : ∀ P, f P ≠ P := fun P e => hv (by
    rw [hf] at e
    exact vadd_right_cancel P (e.trans (zero_vadd V P).symm))
  have h1 : ∀ C : X, hom C 1 = (id : X → X) := fun C => funext fun P => by simp [hom]
  have hid : f ≠ id := fun e => hp O (congrFun e O)
  refine ⟨⟨hf, hv⟩, ⟨hid, hp⟩, fun C => ⟨by rwa [h1], h1 C⟩, ⟨by simp [hom], ?_⟩,
    fun C P Q t => ?_, by norm_num, fun P Q => ?_⟩
  · rw [hf, midpoint, AffineMap.lineMap_apply, invOf_eq_inv, ← one_div]
  · rw [hom, hom, vadd_vsub_vadd_cancel_right, ← smul_sub, vsub_sub_vsub_cancel_right]
  · rw [hf, hf, vadd_vsub_vadd_cancel_left]

/-! ### What is missing? -/

section Missing

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The figure of the drill: `A`, `B`, `C` are three different points of the line `l`, and `A'`, `B'`,
`C'` three different points of the line `l'`, which contains none of `A`, `B`, `C`. The ratio of `C - A`
to `B - A` and that of `C' - A'` to `B' - A'` are both `t`. -/
structure Rows (l l' : AffineSubspace ℝ X) (A B C A' B' C' : X) (t : ℝ) : Prop where
  lines : IsLine l ∧ IsLine l'
  first : A ∈ l ∧ B ∈ l ∧ C ∈ l
  second : A' ∈ l' ∧ B' ∈ l' ∧ C' ∈ l'
  different : A ≠ B ∧ A ≠ C ∧ B ≠ C
  different' : A' ≠ B' ∧ A' ≠ C' ∧ B' ≠ C'
  off : A ∉ l' ∧ B ∉ l' ∧ C ∉ l'
  ratio : IsRatio (C -ᵥ A : V) (B -ᵥ A) t ∧ IsRatio (C' -ᵥ A' : V) (B' -ᵥ A') t

/-- The lines `AA'`, `BB'` and `CC'` are parallel to each other. -/
def AllParallel (A B C A' B' C' : X) : Prop :=
  Par line[ℝ, A, A'] line[ℝ, B, B'] ∧ Par line[ℝ, A, A'] line[ℝ, C, C'] ∧
    Par line[ℝ, B, B'] line[ℝ, C, C']

end Missing

/-- `what-is-missing`: in every real affine space, and so in the plane, the second and the third
condition each make the three lines parallel. In the plane neither the first nor the last does, by one
example in which the two rows are parallel and the common ratio is `2`. For the explanation: the
formula for `C' - C` holds, `t` is neither `0` nor `1`, any two parallels among the three lines give
the third, and if `B' - A' = B - A` then `A' - A = B' - B`. With the ratio `2` the points `B` and `B'`
are midpoints. The last part is a figure in which all three lines are parallel although the steps
`B - A` and `B' - A'` are different. -/
theorem what_is_missing :
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (l l' : AffineSubspace ℝ X)
      (A B C A' B' C' : X) (t : ℝ), Rows l l' A B C A' B' C' t →
      (Par line[ℝ, A, A'] line[ℝ, C, C'] → AllParallel A B C A' B' C') ∧
      ((B' -ᵥ A' : V) = B -ᵥ A → AllParallel A B C A' B' C' ∧ (A' -ᵥ A : V) = B' -ᵥ B) ∧
      ((C' -ᵥ C : V) = (1 - t) • (A' -ᵥ A) + t • (B' -ᵥ B) ∧ t ≠ 0 ∧ t ≠ 1) ∧
      (Par line[ℝ, A, A'] line[ℝ, B, B'] ∨ Par line[ℝ, A, A'] line[ℝ, C, C'] ∨
        Par line[ℝ, B, B'] line[ℝ, C, C'] → AllParallel A B C A' B' C') ∧
      (t = 2 → B = midpoint ℝ A C ∧ B' = midpoint ℝ A' C')) ∧
    (∃ l l' : AffineSubspace ℝ (ℝ × ℝ),
      Rows l l' (0, 0) (1, 0) (2, 0) (0, 1) (2, 1) (4, 1) 2 ∧ Par l l' ∧
      ¬ AllParallel ((0, 0) : ℝ × ℝ) (1, 0) (2, 0) (0, 1) (2, 1) (4, 1)) ∧
    (∃ l l' : AffineSubspace ℝ (ℝ × ℝ),
      Rows l l' (0, 0) (1, 0) (2, 0) (0, 1) (1, 2) (2, 3) 2 ∧
      AllParallel ((0, 0) : ℝ × ℝ) (1, 0) (2, 0) (0, 1) (1, 2) (2, 3) ∧
      ((1, 0) - (0, 0) : ℝ × ℝ) ≠ (1, 2) - (0, 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V X _ _ _ l l' A B C A' B' C' t h
    obtain ⟨-, -, ⟨mA, mB, mC⟩, ⟨-, hAC, hBC⟩, -, ⟨oA, oB, oC⟩, r, r'⟩ := h
    have nA : A ≠ A' := fun e => oA (e ▸ mA)
    have nB : B ≠ B' := fun e => oB (e ▸ mB)
    have nC : C ≠ C' := fun e => oC (e ▸ mC)
    have all := third_parallel hAC hBC nA nB nC r r'
    refine ⟨fun h => all (.inr (.inl h)), fun h => ?_, ⟨third_shift r.2 r'.2, ?_, ?_⟩, all, ?_⟩
    · have e : (A' -ᵥ A : V) = B' -ᵥ B := by
        rw [← vsub_add_vsub_cancel A' B' A, ← vsub_add_vsub_cancel B' A B,
          ← neg_vsub_eq_vsub_rev B' A', h, neg_vsub_eq_vsub_rev, add_comm]
      exact ⟨all (.inl ((par_iff nA nB).2 ⟨1, one_ne_zero, by rw [one_smul, e]⟩)), e⟩
    · rintro rfl
      exact hAC (vsub_eq_zero_iff_eq.1 (by rw [r.2, zero_smul])).symm
    · rintro rfl
      exact hBC (vsub_left_injective A (by simpa using r.2)).symm
    · rintro rfl
      have m : ∀ {P Q R : X}, (R -ᵥ P : V) = (2 : ℝ) • (Q -ᵥ P) → Q = midpoint ℝ P R := by
        intro P Q R e
        rw [midpoint, AffineMap.lineMap_apply, e, invOf_eq_inv, inv_smul_smul₀ two_ne_zero,
          vsub_vadd]
      exact ⟨m r.2, m r'.2⟩
  · obtain ⟨r, r', n, -, -⟩ := rulers
    have hy : ∀ P ∈ line[ℝ, ((0, 1) : ℝ × ℝ), (2, 1)], P.2 = 1 := by
      intro P hP
      obtain ⟨r, hr⟩ := mem_line.1 hP
      simpa [sub_eq_zero] using congrArg Prod.snd hr
    refine ⟨line[ℝ, (0, 0), (1, 0)], line[ℝ, (0, 1), (2, 1)],
      ⟨⟨isLine_line (by simp), isLine_line (by simp)⟩,
        ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _, mem_line.2 ⟨2, by simp⟩⟩,
        ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _,
          mem_line.2 ⟨2, by norm_num⟩⟩, by simp, by norm_num,
        ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, r, r'⟩,
      (par_iff (by simp) (by simp)).2 ⟨2, two_ne_zero, by simp⟩, fun h => n h.1⟩ <;>
    simpa using hy _ h
  · have hy : ∀ P ∈ line[ℝ, ((0, 1) : ℝ × ℝ), (1, 2)], P.2 = P.1 + 1 := by
      intro P hP
      obtain ⟨r, hr⟩ := mem_line.1 hP
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      simp at h1 h2
      linarith
    refine ⟨line[ℝ, (0, 0), (1, 0)], line[ℝ, (0, 1), (1, 2)],
      ⟨⟨isLine_line (by simp), isLine_line (by simp)⟩,
        ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _, mem_line.2 ⟨2, by simp⟩⟩,
        ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _,
          mem_line.2 ⟨2, by norm_num⟩⟩, by simp, by norm_num,
        ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨by simp, by simp⟩, ⟨by norm_num, by norm_num⟩⟩,
      ⟨(par_iff (by simp) (by simp)).2 ⟨2, by norm_num, by norm_num⟩,
        (par_iff (by simp) (by simp)).2 ⟨3, by norm_num, by norm_num⟩,
        (par_iff (by simp) (by simp)).2 ⟨3 / 2, by norm_num, by norm_num⟩⟩, by norm_num⟩ <;>
    · have := hy _ h
      norm_num at this

/-- `third-string`: whatever the points `A` and `B` are, the same or not, the shift from `C` to `C'` is
`(3, 7)`. If `A` and `B` are different the ratio of `C - A` to `B - A` is `2`, and in the same way in
the second row; but `A = B` is possible, and then there is no such ratio. The three shifts are no
multiples of each other. -/
theorem third_string :
    (∀ A B C A' B' C' : ℝ × ℝ, C = -A + (2 : ℝ) • B → C' = -A' + (2 : ℝ) • B' →
      A' - A = (1, 3) → B' - B = (2, 5) →
      C' - C = (3, 7) ∧ C' - C = -(A' - A) + (2 : ℝ) • (B' - B) ∧
      (A ≠ B → IsRatio (C - A) (B - A) (2 : ℝ)) ∧ (A' ≠ B' → IsRatio (C' - A') (B' - A') (2 : ℝ))) ∧
    (∀ A B : ℝ × ℝ, ∃ C A' B' C' : ℝ × ℝ, C = -A + (2 : ℝ) • B ∧ C' = -A' + (2 : ℝ) • B' ∧
      A' - A = (1, 3) ∧ B' - B = (2, 5)) ∧
    (∀ (A C : ℝ × ℝ) (t : ℝ), ¬ IsRatio (C - A) (A - A) t) ∧
    (-(1, 3) + (2 : ℝ) • (2, 5) : ℝ × ℝ) = (3, 7) ∧
    (¬ ∃ r : ℝ, ((2, 5) : ℝ × ℝ) = r • (1, 3)) ∧ (¬ ∃ r : ℝ, ((3, 7) : ℝ × ℝ) = r • (1, 3)) ∧
    ¬ ∃ r : ℝ, ((3, 7) : ℝ × ℝ) = r • (2, 5) := by
  have n : (-(1, 3) + (2 : ℝ) • (2, 5) : ℝ × ℝ) = (3, 7) := by norm_num
  refine ⟨?_, fun A B => ⟨_, A + (1, 3), B + (2, 5), _, rfl, rfl, by simp, by simp⟩,
    fun A C t h => h.1 (sub_self A), n, ?_, ?_, ?_⟩
  · rintro A B C A' B' C' rfl rfl hA hB
    have e : -A' + (2 : ℝ) • B' - (-A + (2 : ℝ) • B) = -(A' - A) + (2 : ℝ) • (B' - B) := by module
    exact ⟨by rw [e, hA, hB, n], e, fun h => ⟨sub_ne_zero.2 h.symm, by module⟩,
      fun h => ⟨sub_ne_zero.2 h.symm, by module⟩⟩
  all_goals
    rintro ⟨r, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    linarith [h.1, h.2]

/-! ### Two units -/

/-- `two-spans`: the lengths are the vectors of a real vector space `V`, `a` is your span and `b` is
mine, and the first rope, which is not `0`, is `12 a = 9 b`. Then the second rope `20 a` is `x b` only
for `x = 15`, the third rope `15 b` is `y a` only for `y = 20`, and the ratio of the second rope to
the third is `1` and no other number. Every length has `3/4` as many of my spans as of yours. Such
spans exist, and mine is the larger one: `b = (4/3) a`. -/
theorem two_spans :
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (a b : V), a ≠ 0 → (12 : ℝ) • a = (9 : ℝ) • b →
      (∀ x : ℝ, (20 : ℝ) • a = x • b ↔ x = 15) ∧
      (∀ y : ℝ, (15 : ℝ) • b = y • a ↔ y = 20) ∧
      (∀ t : ℝ, IsRatio ((20 : ℝ) • a) ((15 : ℝ) • b) t ↔ t = 1) ∧
      (∀ x y : ℝ, x • a = y • b ↔ y = 3 / 4 * x) ∧
      b = (4 / 3 : ℝ) • a) ∧
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ (12 : ℝ) • a = (9 : ℝ) • b) ∧
    ((9 / 12 : ℝ) = 3 / 4 ∧ (3 / 4 * 20 : ℝ) = 15 ∧ (4 / 3 * 15 : ℝ) = 20) := by
  refine ⟨?_, ⟨3, 4, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  intro V _ _ a b ha h
  have hb : b = (4 / 3 : ℝ) • a := by
    have : (9 : ℝ) • b = (9 : ℝ) • ((4 / 3 : ℝ) • a) := by rw [← h]; module
    exact smul_right_injective V (by norm_num : (9 : ℝ) ≠ 0) this
  have inj := smul_left_injective ℝ ha
  have key : ∀ x y : ℝ, x • a = y • b ↔ y = 3 / 4 * x := by
    intro x y
    rw [hb, smul_smul]
    refine inj.eq_iff.trans ⟨fun h => by linarith, fun h => by linarith⟩
  have e : (20 : ℝ) • a = (15 : ℝ) • b := (key _ _).2 (by norm_num)
  have h0 : (15 : ℝ) • b ≠ 0 := e ▸ smul_ne_zero (by norm_num) ha
  refine ⟨fun x => ?_, fun y => ?_, fun t => ?_, key, hb⟩
  · rw [key]; norm_num
  · rw [eq_comm, key]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · have h1 : IsRatio ((20 : ℝ) • a) ((15 : ℝ) • b) (1 : ℝ) := ⟨h0, by rw [one_smul, e]⟩
    exact ⟨fun h => h.unique h1, fun h => h ▸ h1⟩

section Units

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `n v` is the name of `v` for the person who has chosen the unit `e`: the ratio of `v` to `e`. -/
def Naming (e : V) (n : V → ℝ) : Prop := ∀ v, IsRatio v e (n v)

/-- Any two people, whichever units they choose, agree about `q`, which each of them computes from
their own names. -/
def Agree {β : Type*} (q : (V → ℝ) → β) : Prop :=
  ∀ (e e' : V) (n n' : V → ℝ), Naming e n → Naming e' n' → q n = q n'

end Units

/-- `only-one-unit`: in every real vector space of dimension `1`, each vector `e ≠ 0` gives exactly one
way to name all vectors. All people agree whether the name of `w` is the sum of those of `u` and `v`,
on the quotient of the names of `w` and `v ≠ 0`, and whether the name of `v` is `0`. They do not
always agree whether the name of `w` is the product of those of `u` and `v`, already if all three are
the unit of one of them, nor whether the name of `v` is positive, for any `v ≠ 0`. If the first unit
is `c` times the second, all names of the second person are `c` times those of the first, a product of
two names is multiplied by `c²`, and the sign of a name changes if `c` is negative. -/
theorem only_one_unit (V : Type*) [AddCommGroup V] [Module ℝ V] (hV : Module.finrank ℝ V = 1) :
    (∀ e : V, e ≠ 0 → ∃! n : V → ℝ, Naming e n) ∧
    (∀ u v w : V, Agree fun n => n w = n u + n v) ∧
    ((¬ ∀ u v w : V, Agree fun n => n w = n u * n v) ∧
      ∀ e : V, e ≠ 0 → ¬ Agree fun n => n e = n e * n e) ∧
    (∀ v w : V, v ≠ 0 → Agree fun n => n w / n v) ∧
    (∀ v : V, Agree fun n => n v = 0) ∧
    ((¬ ∀ v : V, Agree fun n => 0 < n v) ∧ ∀ v : V, v ≠ 0 → ¬ Agree fun n => 0 < n v) ∧
    (∀ (e e' : V) (n n' : V → ℝ) (c : ℝ), Naming e n → Naming e' n' → e = c • e' →
      c ≠ 0 ∧ (∀ v, n' v = c * n v) ∧ (∀ u v, n' u * n' v = c ^ 2 * (n u * n v)) ∧
      (c < 0 → ∀ v, 0 < n' v ↔ n v < 0)) ∧
    ∀ (e : V) (n : V → ℝ), Naming e n → (∀ v, n v = 0 ↔ v = 0) ∧
      ∀ u v w, n w = n u + n v ↔ w = u + v := by
  have ex : ∀ e : V, e ≠ 0 → ∃ n : V → ℝ, Naming e n := fun e he => by
    choose n hn using (finrank_eq_one_iff_of_ne_zero' e he).1 hV
    exact ⟨n, fun v => ⟨he, (hn v).symm⟩⟩
  have hc : ∀ (e e' : V) (n n' : V → ℝ) (c : ℝ), Naming e n → Naming e' n' → e = c • e' →
      c ≠ 0 ∧ ∀ v, n' v = c * n v := by
    rintro e e' n n' c hn hn' rfl
    refine ⟨fun h0 => (hn 0).1 (by rw [h0, zero_smul]), fun v => ?_⟩
    refine (hn' v).unique ⟨(hn' v).1, ?_⟩
    rw [mul_comm, mul_smul]
    exact (hn v).2
  have ch : ∀ (e e' : V) (n n' : V → ℝ), Naming e n → Naming e' n' →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ v, n' v = c * n v := fun e e' n n' hn hn' =>
    ⟨n' e, hc e e' n n' _ hn hn' (hn' e).2⟩
  obtain ⟨e₀, h₀⟩ : ∃ e : V, e ≠ 0 := by
    have := Module.nontrivial_of_finrank_eq_succ hV
    exact exists_ne 0
  have self : ∀ (e : V) (n : V → ℝ), Naming e n → n e = 1 := fun e n hn =>
    (hn e).unique ⟨(hn e).1, (one_smul ℝ e).symm⟩
  have zero : ∀ (e : V) (n : V → ℝ), Naming e n → ∀ v, n v = 0 ↔ v = 0 := by
    intro e n hn v
    constructor
    · intro h
      rw [(hn v).2, h, zero_smul]
    · rintro rfl
      exact (hn 0).unique ⟨(hn 0).1, (zero_smul ℝ e).symm⟩
  -- the unit `e` has the names `1` and `1/2` for the units `e` and `2e`
  have prod : ∀ e : V, e ≠ 0 → ¬ Agree fun n : V → ℝ => n e = n e * n e := by
    intro e he h
    obtain ⟨n, hn⟩ := ex e he
    obtain ⟨n', hn'⟩ := ex ((2 : ℝ) • e) (smul_ne_zero two_ne_zero he)
    have h1 : (n e = n e * n e) = (n' e = n' e * n' e) := h _ _ n n' hn hn'
    have h2 := (hc _ _ n' n 2 hn' hn rfl).2 e
    rw [self e n hn] at h1 h2
    have h3 : n' e = 1 / 2 := by linarith
    norm_num [h3] at h1
  have pos : ∀ v : V, v ≠ 0 → ¬ Agree fun n : V → ℝ => 0 < n v := by
    intro v hv h
    obtain ⟨n, hn⟩ := ex v hv
    obtain ⟨n', hn'⟩ := ex ((-1 : ℝ) • v) (smul_ne_zero (by norm_num) hv)
    have h1 : (0 < n v) = (0 < n' v) := h _ _ n n' hn hn'
    have h2 := (hc _ _ n' n (-1) hn' hn rfl).2 v
    rw [self v n hn] at h1 h2
    have h3 : n' v = -1 := by linarith
    norm_num [h3] at h1
  refine ⟨fun e he => ?_, fun u v w e e' n n' hn hn' => ?_, ⟨fun h => prod e₀ h₀ (h _ _ _), prod⟩,
    fun v w hv e e' n n' hn hn' => ?_, fun v e e' n n' hn hn' => ?_,
    ⟨fun h => pos e₀ h₀ (h _), pos⟩, fun e e' n n' c hn hn' h => ?_,
    fun e n hn => ⟨zero e n hn, fun u v w => ?_⟩⟩
  · obtain ⟨n, hn⟩ := ex e he
    exact ⟨n, hn, fun m hm => funext fun v => (hm v).unique (hn v)⟩
  · obtain ⟨c, c0, h⟩ := ch e e' n n' hn hn'
    simp only [h, ← mul_add, mul_right_inj' c0]
  · obtain ⟨c, c0, h⟩ := ch e e' n n' hn hn'
    simp only [h, mul_div_mul_left _ _ c0]
  · simp only [zero e n hn, zero e' n' hn']
  · obtain ⟨c0, h1⟩ := hc e e' n n' c hn hn' h
    refine ⟨c0, h1, fun u v => by rw [h1, h1]; ring, fun hneg v => ?_⟩
    rw [h1]
    exact ⟨fun h => by by_contra h2; exact absurd h (not_lt.2
      (mul_nonpos_of_nonpos_of_nonneg hneg.le (not_lt.1 h2))), mul_pos_of_neg_of_neg hneg⟩
  · conv_rhs => rw [(hn w).2, (hn u).2, (hn v).2, ← add_smul]
    exact (smul_left_injective ℝ (hn 0).1).eq_iff.symm

end Arche.Drills.Items.WithoutARuler
