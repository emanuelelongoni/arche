import Arche.Lessons.First.G1Between.Regions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.between.hull.the-dog-is-home`, the problem "How many
lamps does a screen need?".

An affine space `X` with the direction `V` is Mathlib's `AddTorsor V X`. `IsCoord P R l` says that
the weights `l_0, ..., l_n` have the sum 1 and that `R = l_0 P_0 + ... + l_n P_n`. For three points of a
plane that are not on one line (`Independent`) these weights are the barycentric coordinates.
`hull ℝ S` is the set of the averages of points of `S` with weights at least 0.
-/

namespace Arche.Developments.TheDogIsHome.Claim8

open Arche.Developments.PointsWithoutOrigin.Claim2 (average)
open Arche.Lessons.First.G1Affine.Frames
open Arche.Lessons.First.G1Between.Sides
open Arche.Lessons.First.G1Between.Regions (coord_function)

section Plane
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The colours of the screen: the points whose barycentric coordinates are at least 0. -/
theorem mem_hull_three (R G B P : X) :
    P ∈ hull ℝ {R, G, B} ↔ ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ IsCoord ![R, G, B] P l := by
  have h : ({R, G, B} : Set X) = ![R, G, B] '' Set.univ := by
    rw [Set.image_univ, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
    rfl
  rw [h, mem_hull_image]
  exact ⟨fun ⟨l, h0, _, h1⟩ => ⟨l, h0, h1⟩, fun ⟨l, h0, h1⟩ =>
    ⟨l, h0, fun i hi => absurd (Set.mem_univ i) hi, h1⟩⟩

/-- Solve `(1 - s) D + s R = u G + v B` for `D`. -/
theorem solve {R G B D M : X} {s u v : ℝ} (hs : s < 1) (h1 : IsCoord ![D, R] M ![1 - s, s])
    (h2 : IsCoord ![G, B] M ![u, v]) :
    IsCoord ![R, G, B] D ![-s / (1 - s), u / (1 - s), v / (1 - s)] := by
  have hs' : 1 - s ≠ 0 := (sub_pos.2 hs).ne'
  have huv : u + v = 1 := by simpa [Fin.sum_univ_two] using h2.1
  -- both averages, computed from the origin `R`
  have e1 : (M -ᵥ R : V) = (1 - s) • (D -ᵥ R) := by
    rw [h1.2 R]; simp [average, Fin.sum_univ_two]
  have e2 : (M -ᵥ R : V) = u • (G -ᵥ R) + v • (B -ᵥ R) := by
    rw [h2.2 R]; simp [average, Fin.sum_univ_two]
  refine isCoord_iff.2 ⟨?_, ?_⟩
  · rw [Fin.sum_univ_three]
    change -s / (1 - s) + u / (1 - s) + v / (1 - s) = 1
    rw [← add_div, ← add_div, div_eq_one_iff_eq hs']
    linarith
  · have e3 : (D -ᵥ R : V) = (1 - s)⁻¹ • (u • (G -ᵥ R) + v • (B -ᵥ R)) := by
      rw [← e2, e1, inv_smul_smul₀ hs']
    simp only [Fin.sum_univ_two]
    change (D -ᵥ R : V) = (u / (1 - s)) • (G -ᵥ R) + (v / (1 - s)) • (B -ᵥ R)
    rw [e3]
    module

/-- The weight of `R` is an affine function, and its zeros are the points of the line `GB`. -/
theorem weight_function (hd : HasDim ℝ V 2) {R G B : X} (h : Independent ℝ ![R, G, B]) :
    ∃ f : X →ᵃ[ℝ] ℝ, (∀ (P : X) (l : Fin 3 → ℝ), IsCoord ![R, G, B] P l → f P = l 0) ∧
      {P | f P = 0} = Set.range fun t : ℝ => AffineMap.lineMap G B t := by
  choose c hc _ using fun P : X => existsUnique_coord hd h P
  have huniq : ∀ (P : X) (l : Fin 3 → ℝ), IsCoord ![R, G, B] P l → c P = l := fun P l hl =>
    (existsUnique_coord hd h P).unique (hc P) hl
  obtain ⟨f, hf, -⟩ := coord_function (by norm_num) hd h (c := fun i P => c P i) hc 0
  refine ⟨f, fun P l hl => by rw [hf, huniq P l hl], Set.ext fun P => ⟨fun h0 => ?_, ?_⟩⟩
  · have h0' : c P 0 = 0 := (hf P).symm.trans h0
    have hsum : c P 1 + c P 2 = 1 := by
      have := (hc P).1
      rwa [Fin.sum_univ_three, h0', zero_add] at this
    refine ⟨c P 2, ?_⟩
    change AffineMap.lineMap G B (c P 2) = P
    refine Eq.trans ?_ ((hc P).2 G).symm
    rw [(isCoord_lineMap G B hsum).2 G]
    simp [average, Fin.sum_univ_two, Fin.sum_univ_three, h0']
  · rintro ⟨t, rfl⟩
    change f (AffineMap.lineMap G B t) = 0
    have hG : f G = 0 := by
      rw [hf, huniq G _ (isCoord_self ![R, G, B] 1)]; simp
    have hB : f B = 0 := by
      rw [hf, huniq B _ (isCoord_self ![R, G, B] 2)]; simp
    rw [apply_segment, hG, hB]
    simp

end Plane

section Disc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- The scalar product with `z = Z - c` shows: a point of the sphere that is an average of points of
the ball is equal to every point that has a positive weight. -/
theorem eq_of_average {n : ℕ} {P : Fin (n + 1) → E} {l : Fin (n + 1) → ℝ} {c Z : E} {r : ℝ}
    (hZ : ‖Z - c‖ = r) (hP : ∀ i, ‖P i - c‖ ≤ r) (hl : ∀ i, 0 ≤ l i) (h : IsCoord P Z l) :
    ∀ i, 0 < l i → P i = Z := by
  have hr : 0 ≤ r := hZ ▸ norm_nonneg _
  have hz : Z - c = ∑ i, l i • (P i - c) := by
    conv_lhs => rw [h.2 c]
    simp [average]
  have hle : ∀ i, ⟪P i - c, Z - c⟫ ≤ r ^ 2 := fun i => by
    refine (real_inner_le_norm _ _).trans ?_
    rw [hZ, sq]
    exact mul_le_mul_of_nonneg_right (hP i) hr
  have hsum : ∑ i, l i * ⟪P i - c, Z - c⟫ = ∑ i, l i * r ^ 2 := by
    rw [← Finset.sum_mul, h.1, one_mul, ← hZ, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hz, sum_inner]
    simp only [real_inner_smul_left, ← hz]
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ =>
    mul_le_mul_of_nonneg_left (hle i) (hl i)).1 hsum
  intro i hi
  have h1 : ⟪P i - c, Z - c⟫ = r ^ 2 := mul_left_cancel₀ hi.ne' (heq i (Finset.mem_univ i))
  have h2 : ‖(P i - c) - (Z - c)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, h1, hZ]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hP i) 2]
  have h3 : ‖(P i - c) - (Z - c)‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _))
  rw [sub_sub_sub_cancel_right] at h3
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- A colour on the circle is shown only by a lamp that has exactly this colour. -/
theorem mem_of_mem_hull {F : Set E} {c Z : E} {r : ℝ} (hF : F ⊆ Metric.closedBall c r)
    (hZ : Z ∈ Metric.sphere c r) (h : Z ∈ hull ℝ F) : Z ∈ F := by
  obtain ⟨m, Q, l, hQ, hl, hc⟩ := h
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < l i := by
    by_contra! h
    have := Finset.sum_nonpos h
    rw [hc.1] at this
    linarith
  rw [← eq_of_average (mem_sphere_iff_norm.1 hZ) (fun j => mem_closedBall_iff_norm.1 (hF (hQ j)))
    hl hc i hi]
  exact hQ i

end Disc

/-- A circle in the plane has infinitely many points. -/
theorem circle_infinite (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (Metric.sphere c r).Infinite := by
  have h1 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two
  have hne : ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 := exists_ne 0
  obtain ⟨x, hx⟩ := hne
  have hconn := (isConnected_sphere h1 c hr.le).isPreconnected
  refine hconn.infinite_of_nontrivial ?_
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  let y := (r / ‖x‖) • x
  have hy : ‖y‖ = r := by
    simp only [y, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hr.le]
    field_simp
  refine ⟨c + y, by simp [hy], c - y, by simp [hy], fun h => ?_⟩
  have h2 : y = 0 := by
    have h3 : y = -y := by simpa [sub_eq_add_neg] using h
    have h4 : (2 : ℝ) • y = 0 := by rw [two_smul]; nth_rw 2 [h3]; exact add_neg_cancel y
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [h2, norm_zero] at hy
  exact hr.ne hy

/-- The claim `m8`. -/
theorem certificate :
    -- parts 1 and 2: `R`, `G`, `B` are points of a real plane that are not on one line
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (R G B : X),
      HasDim ℝ V 2 → Independent ℝ ![R, G, B] →
      -- every point has exactly one list of barycentric coordinates
      (∀ P : X, ∃! l : Fin 3 → ℝ, IsCoord ![R, G, B] P l) ∧
      -- 1. the averages with weights at least 0 are the points with coordinates at least 0
      (∀ P : X, P ∈ hull ℝ {R, G, B} ↔
        ∀ l : Fin 3 → ℝ, IsCoord ![R, G, B] P l → ∀ i, 0 ≤ l i) ∧
      -- 2. let `M = (1 - s) D + s R = u G + v B`
      ∀ (D M : X) (s u v : ℝ), 0 < s → s < 1 → 0 ≤ u → 0 ≤ v →
        IsCoord ![D, R] M ![1 - s, s] → IsCoord ![G, B] M ![u, v] →
        -- the coordinates of `D` and their signs
        IsCoord ![R, G, B] D ![-s / (1 - s), u / (1 - s), v / (1 - s)] ∧
        -s / (1 - s) < 0 ∧ 0 ≤ u / (1 - s) ∧ 0 ≤ v / (1 - s) ∧
        (0 < u → 0 < u / (1 - s)) ∧ (0 < v → 0 < v / (1 - s)) ∧
        D ∉ hull ℝ {R, G, B} ∧
        -- `D` and `R` are on different open sides of the line `GB`, and `[D, R]` meets this line
        -- only in `M`, a point of the side `[G, B]`
        (∃ f : X →ᵃ[ℝ] ℝ, {P | f P = 0} = Set.range (fun t : ℝ => AffineMap.lineMap G B t) ∧
          f D < 0 ∧ 0 < f R ∧ segment ℝ D R ∩ {P | f P = 0} = {M}) ∧
        M ∈ segment ℝ G B) ∧
    -- 3. a point of the unit sphere that is an average with positive weights of points of the
    -- closed unit ball is equal to each of them
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (P : Fin (n + 1) → E)
      (l : Fin (n + 1) → ℝ) (Z : E), ‖Z‖ = 1 → (∀ i, ‖P i‖ ≤ 1) → (∀ i, 0 < l i) →
      IsCoord P Z l → ∀ i, P i = Z) ∧
    -- no finite set of points has a disc with its border as its hull; the centre `c` and the radius
    -- `r > 0` are arbitrary
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      ∀ F : Set (EuclideanSpace ℝ (Fin 2)), F.Finite → hull ℝ F ≠ Metric.closedBall c r := by
  refine ⟨?_, ?_, ?_⟩
  · intro V X _ _ _ R G B hd h
    have hex := existsUnique_coord hd h
    have hhull : ∀ P : X, P ∈ hull ℝ {R, G, B} ↔
        ∀ l : Fin 3 → ℝ, IsCoord ![R, G, B] P l → ∀ i, 0 ≤ l i := by
      intro P
      rw [mem_hull_three]
      constructor
      · rintro ⟨l, h0, hl⟩ l' hl'
        rwa [(hex P).unique hl' hl]
      · intro H
        obtain ⟨l, hl, -⟩ := hex P
        exact ⟨l, H l hl, hl⟩
    refine ⟨hex, hhull, ?_⟩
    intro D M s u v hs0 hs1 hu hv h1 h2
    have hs : 0 < 1 - s := sub_pos.2 hs1
    have hD := solve hs1 h1 h2
    have hneg : -s / (1 - s) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 hs0) hs
    have huv : u + v = 1 := by simpa [Fin.sum_univ_two] using h2.1
    -- averages of two points are points of the line
    have hM1 : M = AffineMap.lineMap D R s := by
      rw [h1.2 D, (isCoord_lineMap D R (sub_add_cancel 1 s)).2 D]
    have hM2 : M = AffineMap.lineMap G B v := by rw [h2.2 G, (isCoord_lineMap G B huv).2 G]
    refine ⟨hD, hneg, div_nonneg hu hs.le, div_nonneg hv hs.le, fun h => div_pos h hs,
      fun h => div_pos h hs, fun h => ?_, ?_, v, hv, by linarith, hM2⟩
    · exact absurd ((hhull D).1 h _ hD 0) (not_le.2 hneg)
    · obtain ⟨f, hf, hline⟩ := weight_function hd h
      have hfD : f D < 0 := by rw [hf D _ hD]; exact hneg
      have hfR : 0 < f R := by
        rw [hf R _ (isCoord_self ![R, G, B] 0)]; simp
      refine ⟨f, hline, hfD, hfR, ?_⟩
      obtain ⟨N, -, hN⟩ := different_sides (f := f) (Or.inr ⟨hfD, hfR⟩)
      have hMN : M ∈ segment ℝ D R ∩ {P | f P = 0} :=
        ⟨⟨s, hs0.le, hs1.le, hM1⟩, by rw [hline]; exact ⟨v, hM2.symm⟩⟩
      rw [hN] at hMN ⊢
      rw [Set.mem_singleton_iff.1 hMN]
  · intro E _ _ n P l Z hZ hP hl h i
    exact eq_of_average (c := 0) (r := 1) (by simpa using hZ) (by simpa using hP)
      (fun i => (hl i).le) h i (hl i)
  · intro c r hr F hF h
    refine circle_infinite c hr (hF.subset fun Z hZ => ?_)
    refine mem_of_mem_hull (c := c) (r := r) (h ▸ fun P hP => ?_) hZ
      (h ▸ Metric.sphere_subset_closedBall hZ)
    exact ⟨0, fun _ => P, fun _ => 1, fun _ => hP, fun _ => zero_le_one,
      by simp, fun O => by simp [average]⟩

end Arche.Developments.TheDogIsHome.Claim8
