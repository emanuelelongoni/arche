import Arche.Developments.ThreePoints.Shared
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim6

/-!
Certificate for the claim `m6` of `dev.geo.affine.determined.three-points`, section "Every triangle
is every other triangle".

`line K A B` is the set of the points `A + t(B - A)`. The real plane with its scalar product is
`ℝ × ℝ` with `dot p q = p₁ q₁ + p₂ q₂`. The triangle with three equal sides has the corners
`(0, √3)`, `(-1, 0)`, `(1, 0)`.
-/

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (OnOneLine line)
open Lessons.First.G1Affine.Frames Shared

section
variable {V W X Y : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
  [AddCommGroup W] [Module ℝ W] [AddTorsor W Y]

/-- The midpoint of `P` and `Q`: the average with the weights `1/2`, `1/2`. -/
noncomputable def mid (P Q : X) : X := average ![1 / 2, (1 / 2 : ℝ)] ![P, Q] P

/-- The median of the triangle `A`, `B`, `C` from the corner `A`: the line through `A` and the
midpoint of `B` and `C`. -/
noncomputable def median (A B C : X) : Set X := line ℝ A (mid B C)

theorem half_sum : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by norm_num [Fin.sum_univ_two]

theorem mid_eq (P Q O : X) : mid P Q = average ![1 / 2, (1 / 2 : ℝ)] ![P, Q] O :=
  average_indep half_sum _ _ _

theorem mid_comm (P Q : X) : mid P Q = mid Q P := by
  rw [mid_eq P Q Q, mid]
  simp [average, Fin.sum_univ_two]

/-- Affine maps send midpoints to midpoints. -/
theorem map_mid {f : X → Y} (hf : IsAffine ℝ f) (P Q : X) : f (mid P Q) = mid (f P) (f Q) :=
  map_average_two hf (by norm_num) P Q P (f P)

/-- Affine maps send medians to medians. -/
theorem image_median {f : X → Y} (hf : IsAffine ℝ f) (A B C : X) :
    f '' median A B C = median (f A) (f B) (f C) := by
  rw [median, image_line hf, map_mid hf, median]

end

/-- Exactly one affine map with an inverse sends one ordered triangle of a plane to another. -/
theorem unique_map {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (hV : Module.finrank K V = 2) {A B C A' B' C' : X} (h : ¬ OnOneLine K A B C)
    (h' : ¬ OnOneLine K A' B' C') :
    ∃! f : X → X, (IsAffine K f ∧ Function.Bijective f) ∧ f A = A' ∧ f B = B' ∧ f C = C' := by
  obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, hu⟩ := three_images hV h A' B' C'
  exact ⟨f, ⟨⟨hf, (bijective_iff hV hV h hf).2 h'⟩, rfl, rfl, rfl⟩,
    fun g hg => hu g ⟨hg.1.1, hg.2⟩⟩

/-- The scalar product of the plane. -/
def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- The altitude of the triangle `A`, `B`, `C` from the corner `A`: the line of the points `R` for
which `R - A` is at a right angle to `C - B`. -/
def altitude (A B C : ℝ × ℝ) : Set (ℝ × ℝ) := {R | dot (R - A) (C - B) = 0}

/-- The first corner of the triangle with three equal sides. -/
noncomputable def A₀ : ℝ × ℝ := (0, √3)
/-- The second corner. -/
def B₀ : ℝ × ℝ := (-1, 0)
/-- The third corner. -/
def C₀ : ℝ × ℝ := (1, 0)

/-- The reflection `(x, y) ↦ (-x, y)`. -/
def flip : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (-p.1, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' r p := by ext <;> simp

theorem flip_affine : IsAffine ℝ flip := ⟨flip, fun P v => map_add flip v P⟩

theorem sqrt3_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem mid_coord (p q : ℝ × ℝ) : mid p q = ((p.1 + q.1) / 2, (p.2 + q.2) / 2) := by
  rw [mid_eq p q 0]
  simp only [average, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ext <;> simp <;> ring

theorem triangle₀ : ¬ OnOneLine ℝ A₀ B₀ C₀ := by
  intro h
  have h1 : OnOneLine ℝ B₀ C₀ A₀ := by
    obtain ⟨P, v, h1, h2, h3⟩ := h
    exact ⟨P, v, h2, h3, h1⟩
  rw [onOneLine_iff (by norm_num [B₀, C₀])] at h1
  obtain ⟨t, ht⟩ := h1
  have h2 := congrArg Prod.snd ht
  simp [A₀, B₀, C₀] at h2

theorem flip_corners : flip A₀ = A₀ ∧ flip B₀ = C₀ ∧ flip C₀ = B₀ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [flip, A₀, B₀, C₀]

/-- The first median is the axis of the reflection. -/
theorem mem_median₀ (P : ℝ × ℝ) : P ∈ median A₀ B₀ C₀ ↔ P.1 = 0 := by
  rw [median, mid_coord]
  constructor
  · rintro ⟨t, rfl⟩
    simp [A₀, B₀, C₀]
  · intro h
    refine ⟨1 - P.2 / √3, Prod.ext ?_ ?_⟩
    · simp [A₀, B₀, C₀, h]
    · simp only [A₀, B₀, C₀, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
        smul_eq_mul]
      field_simp [sqrt3_pos.ne']
      ring

theorem fixed_iff (P : ℝ × ℝ) : flip P = P ↔ P ∈ median A₀ B₀ C₀ := by
  rw [mem_median₀]
  constructor
  · intro h
    have h1 : -P.1 = P.1 := congrArg Prod.fst h
    linarith
  · intro h
    ext <;> simp [flip, h]

/-- The reflection exchanges the other two medians. -/
theorem flip_medians : flip '' median A₀ B₀ C₀ = median A₀ B₀ C₀ ∧
    flip '' median B₀ C₀ A₀ = median C₀ A₀ B₀ ∧ flip '' median C₀ A₀ B₀ = median B₀ C₀ A₀ := by
  obtain ⟨hA, hB, hC⟩ := flip_corners
  refine ⟨?_, ?_, ?_⟩ <;> rw [image_median flip_affine, hA, hB, hC] <;> unfold median
  · rw [mid_comm]
  · rw [mid_comm]
  · rw [mid_comm]

/-- The second and the third median have exactly one common point. -/
theorem common₀ : ∃! G, G ∈ median B₀ C₀ A₀ ∧ G ∈ median C₀ A₀ B₀ := by
  have h3 := sqrt3_pos
  refine ⟨(0, √3 / 3), ⟨⟨2 / 3, ?_⟩, ⟨2 / 3, ?_⟩⟩, ?_⟩
  · rw [mid_coord]
    ext <;> simp [A₀, B₀, C₀]
    ring
  · rw [mid_coord]
    ext <;> simp [A₀, B₀, C₀]
    ring
  · rintro ⟨x, y⟩ ⟨⟨s, hs⟩, t, ht⟩
    rw [mid_coord] at hs ht
    simp only [A₀, B₀, C₀, vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hs ht
    have hst : s = t := mul_right_cancel₀ h3.ne' (by linarith [hs.2, ht.2])
    subst hst
    have hs' : s = 2 / 3 := by linarith [hs.1, ht.1]
    subst hs'
    ext <;> dsimp only <;> linarith [hs.1, hs.2]

/-- The common point of the second and the third median does not move under the reflection. So it
lies on the first median. -/
theorem flip_common₀ {G : ℝ × ℝ} (h2 : G ∈ median B₀ C₀ A₀) (h3 : G ∈ median C₀ A₀ B₀) :
    flip G = G ∧ G ∈ median A₀ B₀ C₀ := by
  have h : flip G = G := common₀.unique
    ⟨flip_medians.2.2 ▸ Set.mem_image_of_mem _ h3, flip_medians.2.1 ▸ Set.mem_image_of_mem _ h2⟩
    ⟨h2, h3⟩
  exact ⟨h, (fixed_iff G).1 h⟩

/-- In every triangle of a real affine space the medians have a common point: it is carried over
from the triangle with three equal sides. -/
theorem medians {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    {A B C : X} (h : ¬ OnOneLine ℝ A B C) :
    ∃ G, G ∈ median A B C ∧ G ∈ median B C A ∧ G ∈ median C A B := by
  obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, -⟩ := three_images (by simp) triangle₀ A B C
  obtain ⟨G, ⟨h2, h3⟩, -⟩ := common₀
  refine ⟨f G, ?_, ?_, ?_⟩ <;> rw [← image_median hf] <;> refine Set.mem_image_of_mem f ?_
  exacts [(flip_common₀ h2 h3).2, h2, h3]

/-- In the triangle with three equal sides each altitude is the median from the same corner. -/
theorem altitudes₀ : altitude A₀ B₀ C₀ = median A₀ B₀ C₀ ∧
    altitude B₀ C₀ A₀ = median B₀ C₀ A₀ ∧ altitude C₀ A₀ B₀ = median C₀ A₀ B₀ := by
  have hs : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨x, y⟩
  · rw [mem_median₀]
    simp only [altitude, dot, A₀, B₀, C₀, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro h <;> linarith
  · simp only [altitude, dot, median, line, mid_coord, A₀, B₀, C₀, Set.mem_ofPred_eq,
      Prod.fst_sub, Prod.snd_sub, vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · intro h
      exact ⟨(x + 1) * (2 / 3), by ring, by linear_combination (√3 / 3) * h - (y / 3) * hs⟩
    · rintro ⟨t, h1, h2⟩
      rw [h1, h2]
      linear_combination (t / 2) * hs
  · simp only [altitude, dot, median, line, mid_coord, A₀, B₀, C₀, Set.mem_ofPred_eq,
      Prod.fst_sub, Prod.snd_sub, vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · intro h
      exact ⟨(1 - x) * (2 / 3), by ring, by linear_combination (-√3 / 3) * h - (y / 3) * hs⟩
    · rintro ⟨t, h1, h2⟩
      rw [h1, h2]
      linear_combination (-t / 2) * hs

/-- The claim `m6`. -/
theorem certificate :
    -- affine maps with an inverse send lines to lines, over every field,
    (∀ (K V W X Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
      [AddCommGroup W] [Module K W] [AddTorsor W Y] (f : X → Y), IsAffine K f →
      Function.Bijective f → ∀ A B : X, A ≠ B →
        f A ≠ f B ∧ f '' line K A B = line K (f A) (f B)) ∧
    -- and, over the real numbers, midpoints to midpoints
    (∀ (V W X Y : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
      [AddCommGroup W] [Module ℝ W] [AddTorsor W Y] (f : X → Y), IsAffine ℝ f →
      Function.Bijective f → ∀ P Q : X, f (mid P Q) = mid (f P) (f Q)) ∧
    -- `A₀`, `B₀`, `C₀` is a triangle, and its three sides have the length 2
    (¬ OnOneLine ℝ A₀ B₀ C₀ ∧ dot (B₀ - A₀) (B₀ - A₀) = 2 ^ 2 ∧
      dot (C₀ - B₀) (C₀ - B₀) = 2 ^ 2 ∧ dot (A₀ - C₀) (A₀ - C₀) = 2 ^ 2) ∧
    -- `flip` is the reflection in its median from `A₀`: it is affine, keeps the scalar product, is
    -- its own inverse, and the points that it keeps are those of this median
    (IsAffine ℝ flip ∧ (∀ p q, dot (flip p) (flip q) = dot p q) ∧ (∀ p, flip (flip p) = p) ∧
      ∀ P, flip P = P ↔ P ∈ median A₀ B₀ C₀) ∧
    -- it keeps the triangle, with its inside, and this median, and exchanges the other two medians
    (flip '' convexHull ℝ {A₀, B₀, C₀} = convexHull ℝ {A₀, B₀, C₀} ∧
      flip '' median A₀ B₀ C₀ = median A₀ B₀ C₀ ∧
      flip '' median B₀ C₀ A₀ = median C₀ A₀ B₀ ∧
      flip '' median C₀ A₀ B₀ = median B₀ C₀ A₀) ∧
    -- these two have exactly one common point; it does not move, so it lies on the first median
    ((∃! G, G ∈ median B₀ C₀ A₀ ∧ G ∈ median C₀ A₀ B₀) ∧
      ∀ G, G ∈ median B₀ C₀ A₀ → G ∈ median C₀ A₀ B₀ → flip G = G ∧ G ∈ median A₀ B₀ C₀) ∧
    -- for any two ordered triangles of a plane there is exactly one affine map with an inverse that
    -- sends the first to the second
    (∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      Module.finrank K V = 2 → ∀ A B C A' B' C' : X, ¬ OnOneLine K A B C →
        ¬ OnOneLine K A' B' C' → ∃! f : X → X, (IsAffine K f ∧ Function.Bijective f) ∧
          f A = A' ∧ f B = B' ∧ f C = C') ∧
    -- in every triangle of a real plane the three medians have a common point
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X], Module.finrank ℝ V = 2 →
      ∀ A B C : X, ¬ OnOneLine ℝ A B C →
        ∃ G, G ∈ median A B C ∧ G ∈ median B C A ∧ G ∈ median C A B) ∧
    -- in the triangle with equal sides the three altitudes are the same lines as the three medians,
    (altitude A₀ B₀ C₀ = median A₀ B₀ C₀ ∧ altitude B₀ C₀ A₀ = median B₀ C₀ A₀ ∧
      altitude C₀ A₀ B₀ = median C₀ A₀ B₀) ∧
    -- and so they have a common point
    (∃ G, G ∈ altitude A₀ B₀ C₀ ∧ G ∈ altitude B₀ C₀ A₀ ∧ G ∈ altitude C₀ A₀ B₀) ∧
    -- some affine map with an inverse sends the triangle with equal sides to a triangle such that
    -- the image of the altitude from `A₀` is none of the three altitudes
    (∃ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ Function.Bijective f ∧
      ¬ OnOneLine ℝ (f A₀) (f B₀) (f C₀) ∧
      f '' altitude A₀ B₀ C₀ ≠ altitude (f A₀) (f B₀) (f C₀) ∧
      f '' altitude A₀ B₀ C₀ ≠ altitude (f B₀) (f C₀) (f A₀) ∧
      f '' altitude A₀ B₀ C₀ ≠ altitude (f C₀) (f A₀) (f B₀)) := by
  have hs : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun K V W X Y _ _ _ _ _ _ _ f hf hb A B hAB => ⟨hb.1.ne hAB, image_line hf A B⟩,
    fun V W X Y _ _ _ _ _ _ f hf _ => map_mid hf, ⟨triangle₀, ?_, ?_, ?_⟩,
    ⟨flip_affine, fun p q => ?_, fun p => ?_, fixed_iff⟩, ⟨?_, flip_medians⟩,
    ⟨common₀, fun G => flip_common₀⟩, fun K V X _ _ _ _ hV A B C A' B' C' => unique_map hV,
    fun V X _ _ _ _ A B C => medians, altitudes₀, ?_, ?_⟩
  · simp only [dot, A₀, B₀, Prod.fst_sub, Prod.snd_sub]
    linarith
  · norm_num [dot, B₀, C₀]
  · simp only [dot, A₀, C₀, Prod.fst_sub, Prod.snd_sub]
    linarith
  · simp [dot, flip]
  · ext <;> simp [flip]
  · obtain ⟨hA, hB, hC⟩ := flip_corners
    rw [LinearMap.image_convexHull, Set.image_insert_eq, Set.image_pair, hA, hB, hC,
      Set.pair_comm]
  · rw [altitudes₀.1, altitudes₀.2.1, altitudes₀.2.2]
    exact medians triangle₀
  · -- the map `(x, y) ↦ (x + y, y)`
    let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun p => (p.1 + p.2, p.2)
        map_add' := fun p q => by ext <;> simp; ring
        map_smul' := fun r p => by ext <;> simp; ring }
    have hL : ∀ p, L p = (p.1 + p.2, p.2) := fun _ => rfl
    have hf : IsAffine ℝ L := ⟨L, fun P v => map_add L v P⟩
    have hb : Function.Bijective L := by
      refine Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1 - p.2, p.2), fun p => ?_,
        fun p => ?_⟩
      · simp [hL]
      · simp [hL]
    -- the image contains `(0, 0)`, and its points have equal coordinates
    have h0 : ((0, 0) : ℝ × ℝ) ∈ L '' altitude A₀ B₀ C₀ :=
      ⟨(0, 0), by simp [altitude, dot, A₀, B₀, C₀], by simp [hL]⟩
    have h1 : ∀ p ∈ L '' altitude A₀ B₀ C₀, p.1 = p.2 := by
      rintro _ ⟨q, hq, rfl⟩
      simp only [altitude, dot, A₀, B₀, C₀, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at hq
      simp only [hL]
      linarith
    refine ⟨L, hf, hb, (bijective_iff (by simp) (by simp) triangle₀ hf).1 hb, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · rw [h] at h0
      simp only [altitude, dot, hL, A₀, B₀, C₀, Set.mem_ofPred_eq, Prod.fst_sub,
        Prod.snd_sub] at h0
      linarith [sqrt3_pos]
    · have h2 : L B₀ ∈ altitude (L B₀) (L C₀) (L A₀) := by simp [altitude, dot]
      rw [← h] at h2
      have h3 := h1 _ h2
      norm_num [hL, B₀] at h3
    · have h2 : L C₀ ∈ altitude (L C₀) (L A₀) (L B₀) := by simp [altitude, dot]
      rw [← h] at h2
      have h3 := h1 _ h2
      norm_num [hL, C₀] at h3

end Arche.Developments.ThreePoints.Claim6
