import Arche.Developments.MassesAndWater.SharedA
import Arche.Developments.ThreePoints.Claim9
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.affine.ceva.masses-and-water`, stated in the section "How
large is the triangle in the middle?".

The real plane is `ℝ × ℝ`. From the certificate of `m9` of `dev.geo.affine.determined.three-points`:
`det X Y Z` is the determinant of `Y - X` and `Z - X`. A triangle with its inside is the convex hull
of its corners.
-/

namespace Arche.Developments.MassesAndWater.Claim4

open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple exists_triple triple_iff)
open Lessons.First.G1Affine.Frames (IsAffine)
open ThreePoints.Claim9 (det onOneLine_iff_det)
open SharedA

/-- The area of a triangle: the absolute value of half the determinant. -/
noncomputable def area (X Y Z : ℝ × ℝ) : ℝ := |det X Y Z / 2|

/-- The point `aA + bB + cC` of the plane. -/
def mix (a b c : ℝ) (A B C : ℝ × ℝ) : ℝ × ℝ := a • A + b • B + c • C

/-- Points of the plane from their weights, without an origin. -/
theorem triple_mix {A B C P : ℝ × ℝ} {a b c : ℝ} :
    IsTriple A B C P a b c ↔ a + b + c = 1 ∧ P = mix a b c A B C := by
  rw [triple_iff]
  refine and_congr_right fun h => ?_
  rw [vsub_eq_sub, sub_eq_iff_eq_add, mix, show a = 1 - b - c by linear_combination h]
  simp only [vsub_eq_sub]
  constructor <;> rintro rfl <;> module

/-- The triangle with the corners `A`, `B`, `C` consists of the averages with weights `≥ 0`. -/
theorem mem_hull {A B C X : ℝ × ℝ} : X ∈ convexHull ℝ {A, B, C} ↔
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ X = mix a b c A B C := by
  constructor
  · intro h
    rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at h
    obtain ⟨_, rfl, y, ⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, rfl⟩ := h
    refine ⟨c, d * a, d * b, hc, by positivity, by positivity, ?_, ?_⟩
    · linear_combination hcd + d * hab
    · unfold mix; module
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    have m : ∀ y ∈ ({A, B, C} : Set (ℝ × ℝ)), y ∈ convexHull ℝ {A, B, C} :=
      fun y hy => subset_convexHull ℝ _ hy
    have h1 := (convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))).sum_mem (t := Finset.univ)
      (w := ![a, b, c]) (z := ![A, B, C]) (by intro i _; fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_three] using h)
      (by intro i _; fin_cases i <;> exact m _ (by simp))
    simpa [Fin.sum_univ_three, mix] using h1

/-- "A weight is an area", with signs. -/
theorem det_mix {a b c : ℝ} (h : a + b + c = 1) (A B C : ℝ × ℝ) :
    det A B (mix a b c A B C) = c * det A B C := by
  rw [show a = 1 - b - c by linear_combination h]
  simp only [det, mix, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem det_rot (A B C : ℝ × ℝ) : det B C A = det A B C := by
  unfold det; ring

theorem mix_rot (a b c : ℝ) (A B C : ℝ × ℝ) : mix a b c A B C = mix b c a B C A := by
  unfold mix; abel

theorem area_mul {X Y Z A B C : ℝ × ℝ} {k : ℝ} (hk : 0 ≤ k) (h : det X Y Z = k * det A B C) :
    area X Y Z = k * area A B C := by
  rw [area, area, h, mul_div_assoc, abs_mul, abs_of_nonneg hk]

/-- `area(A, B, P) = c area(A, B, C)`. -/
theorem area_mix {a b c : ℝ} (hc : 0 ≤ c) (h : a + b + c = 1) (A B C : ℝ × ℝ) :
    area A B (mix a b c A B C) = c * area A B C := area_mul hc (det_mix h A B C)

theorem area_rot (A B C : ℝ × ℝ) : area B C A = area A B C := by rw [area, area, det_rot]

/-- An affine function, written with determinants. At the point with the weights `a`, `b`, `c` it has
the value `det(A, B, C)² (b - 2c)`, so that it is 0 on the line `AD`. -/
noncomputable def side (A B C : ℝ × ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ where
  toFun X := det A B C * (det C A X - 2 * det A B X)
  linear := det A B C • (((A.1 - C.1) - 2 * (B.1 - A.1)) • LinearMap.snd ℝ ℝ ℝ -
    ((A.2 - C.2) - 2 * (B.2 - A.2)) • LinearMap.fst ℝ ℝ ℝ)
  map_vadd' X v := by
    simp [det]
    ring

theorem side_mix {a b c : ℝ} (h : a + b + c = 1) (A B C : ℝ × ℝ) :
    side A B C (mix a b c A B C) = det A B C ^ 2 * (b - 2 * c) := by
  change det A B C * (det C A _ - 2 * det A B _) = _
  rw [det_mix h, mix_rot, mix_rot, det_mix (by linear_combination h), det_rot B C A, det_rot A B C]
  ring

/-- Sets on different sides of a line have disjoint interiors. -/
theorem disjoint_sides (f : ℝ × ℝ →ᵃ[ℝ] ℝ) {S T : Set (ℝ × ℝ)} (hS : ∀ x ∈ S, 0 ≤ f x)
    (hT : ∀ x ∈ T, f x ≤ 0) {P Q : ℝ × ℝ} (hf : f P ≠ f Q) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have z : ∀ y ∈ interior S ∩ interior T, f y = 0 := fun y hy =>
    le_antisymm (hT y (interior_subset hy.2)) (hS y (interior_subset hy.1))
  -- the points `x + t (Q - P)` with small `t` are in both interiors
  have hU : IsOpen (interior S ∩ interior T) := isOpen_interior.inter isOpen_interior
  have hc : Continuous fun t : ℝ => t • (Q - P) + x := by fun_prop
  have hn := hc.continuousAt.preimage_mem_nhds (x := 0)
    (hU.mem_nhds (by simpa using And.intro hx hx'))
  obtain ⟨t, ht, ht0⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds hn : _ ∈ nhdsWithin (0 : ℝ) {0}ᶜ) self_mem_nhdsWithin)
  have h1 := z _ ht
  have h2 : f (t • (Q - P) + x) = t * (f Q - f P) + f x := by
    have h3 := f.map_vadd x (t • (Q - P))
    have h4 := f.linear_apply_vsub Q P
    simp only [vadd_eq_add, vsub_eq_sub] at h3 h4
    rw [h3, map_smul, h4, smul_eq_mul]
  rw [h2, z x ⟨hx, hx'⟩, add_zero] at h1
  exact hf (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ht0)).symm

/-- The sign of an affine function on a triangle is decided at the corners. -/
theorem nonneg_hull (f : ℝ × ℝ →ᵃ[ℝ] ℝ) {X Y Z : ℝ × ℝ} (hX : 0 ≤ f X) (hY : 0 ≤ f Y)
    (hZ : 0 ≤ f Z) : ∀ x ∈ convexHull ℝ {X, Y, Z}, 0 ≤ f x := by
  refine convexHull_min (t := f ⁻¹' Set.Ici 0) ?_ ((convex_Ici 0).affine_preimage f)
  rintro _ (rfl | rfl | rfl) <;> assumption

theorem nonpos_hull (f : ℝ × ℝ →ᵃ[ℝ] ℝ) {X Y Z : ℝ × ℝ} (hX : f X ≤ 0) (hY : f Y ≤ 0)
    (hZ : f Z ≤ 0) : ∀ x ∈ convexHull ℝ {X, Y, Z}, f x ≤ 0 := by
  refine convexHull_min (t := f ⁻¹' Set.Iic 0) ?_ ((convex_Iic 0).affine_preimage f)
  rintro _ (rfl | rfl | rfl) <;> assumption

section
variable {A B C : ℝ × ℝ}

/-- For `P`, `Q`, `T` and the line `AD`: the triangle `ABP` is on one side, the triangles `CAT` and
`PQT` are on the other. -/
theorem separated (h : det A B C ≠ 0) :
    Disjoint (interior (convexHull ℝ {A, B, mix (1 / 7) (4 / 7) (2 / 7) A B C}))
      (interior (convexHull ℝ {C, A, mix (4 / 7) (2 / 7) (1 / 7) A B C})) ∧
    Disjoint (interior (convexHull ℝ {A, B, mix (1 / 7) (4 / 7) (2 / 7) A B C}))
      (interior (convexHull ℝ {mix (1 / 7) (4 / 7) (2 / 7) A B C, mix (2 / 7) (1 / 7) (4 / 7) A B C,
        mix (4 / 7) (2 / 7) (1 / 7) A B C})) := by
  have hk : 0 < det A B C ^ 2 := by positivity
  have sA : side A B C A = 0 := by
    have h1 := side_mix (a := 1) (b := 0) (c := 0) (by ring) A B C
    simpa [mix] using h1
  have sB : side A B C B = det A B C ^ 2 := by
    have h1 := side_mix (a := 0) (b := 1) (c := 0) (by ring) A B C
    simpa [mix] using h1
  have sC : side A B C C = -(2 * det A B C ^ 2) := by
    have h1 := side_mix (a := 0) (b := 0) (c := 1) (by ring) A B C
    simp only [mix, zero_smul, one_smul, zero_add] at h1
    rw [h1]; ring
  have sP := side_mix (a := 1 / 7) (b := 4 / 7) (c := 2 / 7) (by norm_num) A B C
  have sQ := side_mix (a := 2 / 7) (b := 1 / 7) (c := 4 / 7) (by norm_num) A B C
  have sT := side_mix (a := 4 / 7) (b := 2 / 7) (c := 1 / 7) (by norm_num) A B C
  have pos := nonneg_hull (side A B C) (X := A) (Y := B)
    (Z := mix (1 / 7) (4 / 7) (2 / 7) A B C) sA.ge (by linarith) (by linarith)
  have hAB : side A B C A ≠ side A B C B := by rw [sA, sB]; exact hk.ne
  exact ⟨disjoint_sides _ pos (nonpos_hull _ (by linarith) sA.le (by nlinarith)) hAB,
    disjoint_sides _ pos (nonpos_hull _ (by nlinarith) (by nlinarith) (by nlinarith)) hAB⟩

/-- The common point of two of the lines, from its weights. -/
theorem meet {D E P : ℝ × ℝ} (h : ¬ OnOneLine ℝ A B C) (hD : IsTriple A B C D 0 (2 / 3) (1 / 3 : ℝ))
    (hE : IsTriple B C A E 0 (2 / 3) (1 / 3 : ℝ))
    (hP : IsTriple A B C P (1 / 7) (4 / 7) (2 / 7 : ℝ)) (X : ℝ × ℝ) :
    X ∈ line ℝ A D ∧ X ∈ line ℝ B E ↔ X = P := by
  obtain ⟨a, b, c, hX⟩ := exists_triple (by simp) h X
  rw [mem_cevian h hD hX, mem_cevian (not_onOneLine_rot h) hE (triple_rot hX)]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := hX.1
    obtain rfl : a = 1 / 7 := by linarith
    obtain rfl : b = 4 / 7 := by linarith
    obtain rfl : c = 2 / 7 := by linarith
    exact triple_ext hX hP
  · rintro rfl
    obtain ⟨rfl, rfl, rfl⟩ := triple_unique h hX hP
    norm_num

end

/-- The four triangles cover the large one: a point with the weights `a`, `b`, `c` lies in the
triangle that is given by the signs of `b - 2c`, `c - 2a` and `a - 2b`. -/
theorem cover (A B C : ℝ × ℝ) : convexHull ℝ {A, B, C} =
    convexHull ℝ {A, B, mix (1 / 7) (4 / 7) (2 / 7) A B C} ∪
    convexHull ℝ {B, C, mix (2 / 7) (1 / 7) (4 / 7) A B C} ∪
    convexHull ℝ {C, A, mix (4 / 7) (2 / 7) (1 / 7) A B C} ∪
    convexHull ℝ {mix (1 / 7) (4 / 7) (2 / 7) A B C, mix (2 / 7) (1 / 7) (4 / 7) A B C,
      mix (4 / 7) (2 / 7) (1 / 7) A B C} := by
  have cv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
  have mA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  have mB : B ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  have mC : C ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  have mP : mix (1 / 7) (4 / 7) (2 / 7) A B C ∈ convexHull ℝ {A, B, C} :=
    mem_hull.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have mQ : mix (2 / 7) (1 / 7) (4 / 7) A B C ∈ convexHull ℝ {A, B, C} :=
    mem_hull.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have mT : mix (4 / 7) (2 / 7) (1 / 7) A B C ∈ convexHull ℝ {A, B, C} :=
    mem_hull.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have sub : ∀ X Y Z : ℝ × ℝ, X ∈ convexHull ℝ {A, B, C} → Y ∈ convexHull ℝ {A, B, C} →
      Z ∈ convexHull ℝ {A, B, C} → convexHull ℝ {X, Y, Z} ⊆ convexHull ℝ {A, B, C} := by
    intro X Y Z hX hY hZ
    refine convexHull_min ?_ cv
    rintro _ (rfl | rfl | rfl) <;> assumption
  refine Set.Subset.antisymm ?_ (Set.union_subset (Set.union_subset (Set.union_subset
    (sub _ _ _ mA mB mP) (sub _ _ _ mB mC mQ)) (sub _ _ _ mC mA mT)) (sub _ _ _ mP mQ mT))
  intro X hX
  obtain ⟨a, b, c, ha, hb, hc, h, rfl⟩ := mem_hull.1 hX
  have c1 : 0 ≤ b - 2 * c → c - 2 * a ≤ 0 →
      mix a b c A B C ∈ convexHull ℝ {A, B, mix (1 / 7) (4 / 7) (2 / 7) A B C} := fun h1 h2 =>
    mem_hull.2 ⟨a - c / 2, b - 2 * c, 7 * c / 2, by linarith, by linarith, by linarith,
      by linear_combination h, by unfold mix; module⟩
  have c2 : 0 ≤ c - 2 * a → a - 2 * b ≤ 0 →
      mix a b c A B C ∈ convexHull ℝ {B, C, mix (2 / 7) (1 / 7) (4 / 7) A B C} := fun h1 h2 =>
    mem_hull.2 ⟨b - a / 2, c - 2 * a, 7 * a / 2, by linarith, by linarith, by linarith,
      by linear_combination h, by unfold mix; module⟩
  have c3 : 0 ≤ a - 2 * b → b - 2 * c ≤ 0 →
      mix a b c A B C ∈ convexHull ℝ {C, A, mix (4 / 7) (2 / 7) (1 / 7) A B C} := fun h1 h2 =>
    mem_hull.2 ⟨c - b / 2, a - 2 * b, 7 * b / 2, by linarith, by linarith, by linarith,
      by linear_combination h, by unfold mix; module⟩
  have c4 : b - 2 * c ≤ 0 → c - 2 * a ≤ 0 → a - 2 * b ≤ 0 →
      mix a b c A B C ∈ convexHull ℝ {mix (1 / 7) (4 / 7) (2 / 7) A B C,
        mix (2 / 7) (1 / 7) (4 / 7) A B C, mix (4 / 7) (2 / 7) (1 / 7) A B C} := fun h1 h2 h3 =>
    mem_hull.2 ⟨2 * b - a, 2 * c - b, 2 * a - c, by linarith, by linarith, by linarith,
      by linear_combination h, by unfold mix; module⟩
  simp only [Set.mem_union]
  rcases le_total 0 (b - 2 * c) with h1 | h1 <;> rcases le_total 0 (c - 2 * a) with h2 | h2 <;>
    rcases le_total 0 (a - 2 * b) with h3 | h3
  · linarith
  · exact .inl (.inl (.inr (c2 h2 h3)))
  · exact .inl (.inl (.inl (c1 h1 h2)))
  · exact .inl (.inl (.inl (c1 h1 h2)))
  · exact .inl (.inr (c3 h3 h1))
  · exact .inl (.inl (.inr (c2 h2 h3)))
  · exact .inl (.inr (c3 h3 h1))
  · exact .inr (c4 h1 h2 h3)

/-- An affine map multiplies all determinants by the determinant of its linear part. -/
theorem det_map {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAffine ℝ f) :
    ∃ k : ℝ, ∀ X Y Z : ℝ × ℝ, det (f X) (f Y) (f Z) = k * det X Y Z := by
  obtain ⟨L, hL⟩ := hf
  have hv : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hp : ∀ X : ℝ × ℝ, f X = X.1 • L (1, 0) + X.2 • L (0, 1) + f 0 := fun X => by
    have h1 := hL 0 X
    rwa [vadd_eq_add, add_zero, vadd_eq_add, hv] at h1
  refine ⟨(L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1, fun X Y Z => ?_⟩
  rw [hp X, hp Y, hp Z]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The claim `m4`. -/
theorem certificate :
    -- let `A`, `B`, `C` be a triangle in the real plane
    (∀ A B C : ℝ × ℝ, ¬ OnOneLine ℝ A B C →
      0 < area A B C ∧
      -- a weight is an area
      (∀ (P : ℝ × ℝ) (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        P = a • A + b • B + c • C →
        area A B P = c * area A B C ∧ area B C P = a * area A B C ∧
          area C A P = b * area A B C) ∧
      -- let `D`, `E`, `F` be one third of the way from `B` to `C`, from `C` to `A`, from `A` to `B`,
      -- and `P`, `Q`, `T` the points with the weights `(1,4,2)/7`, `(2,1,4)/7`, `(4,2,1)/7`
      ∀ D E F P Q T : ℝ × ℝ, D = B + (1 / 3 : ℝ) • (C - B) → E = C + (1 / 3 : ℝ) • (A - C) →
        F = A + (1 / 3 : ℝ) • (B - A) →
        P = (1 / 7 : ℝ) • A + (4 / 7 : ℝ) • B + (2 / 7 : ℝ) • C →
        Q = (2 / 7 : ℝ) • A + (1 / 7 : ℝ) • B + (4 / 7 : ℝ) • C →
        T = (4 / 7 : ℝ) • A + (2 / 7 : ℝ) • B + (1 / 7 : ℝ) • C →
        -- `P`, `Q`, `T` are the only common points of `AD` and `BE`, `BE` and `CF`, `CF` and `AD`
        ((∀ X, X ∈ line ℝ A D ∧ X ∈ line ℝ B E ↔ X = P) ∧
          (∀ X, X ∈ line ℝ B E ∧ X ∈ line ℝ C F ↔ X = Q) ∧
          (∀ X, X ∈ line ℝ C F ∧ X ∈ line ℝ A D ↔ X = T)) ∧
        -- the way from `A` to `D` passes `T`, then `P`; from `B` to `E` it passes `P`, then `Q`;
        -- from `C` to `F` it passes `Q`, then `T`
        ((∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ T = A + s • (D - A) ∧ P = A + t • (D - A)) ∧
          (∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ P = B + s • (E - B) ∧ Q = B + t • (E - B)) ∧
          (∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ Q = C + s • (F - C) ∧ T = C + t • (F - C))) ∧
        -- the four areas
        (area A B P = 2 / 7 * area A B C ∧ area B C Q = 2 / 7 * area A B C ∧
          area C A T = 2 / 7 * area A B C ∧ area P Q T = 1 / 7 * area A B C) ∧
        -- the four triangles cover the triangle `ABC` and nothing else
        convexHull ℝ {A, B, C} = convexHull ℝ {A, B, P} ∪ convexHull ℝ {B, C, Q} ∪
          convexHull ℝ {C, A, T} ∪ convexHull ℝ {P, Q, T} ∧
        -- and any two of them have disjoint interiors
        Disjoint (interior (convexHull ℝ {A, B, P})) (interior (convexHull ℝ {B, C, Q})) ∧
        Disjoint (interior (convexHull ℝ {B, C, Q})) (interior (convexHull ℝ {C, A, T})) ∧
        Disjoint (interior (convexHull ℝ {C, A, T})) (interior (convexHull ℝ {A, B, P})) ∧
        Disjoint (interior (convexHull ℝ {A, B, P})) (interior (convexHull ℝ {P, Q, T})) ∧
        Disjoint (interior (convexHull ℝ {B, C, Q})) (interior (convexHull ℝ {P, Q, T})) ∧
        Disjoint (interior (convexHull ℝ {C, A, T})) (interior (convexHull ℝ {P, Q, T}))) ∧
    -- an affine map multiplies all areas by one and the same number
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f →
      ∃ k : ℝ, ∀ X Y Z : ℝ × ℝ, area (f X) (f Y) (f Z) = k * area X Y Z) := by
  refine ⟨fun A B C hABC => ?_, fun f hf => ?_⟩
  · have hd : det A B C ≠ 0 := mt onOneLine_iff_det.2 hABC
    have hB := not_onOneLine_rot hABC
    have hC := not_onOneLine_rot hB
    have weights : ∀ (P : ℝ × ℝ) (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        P = a • A + b • B + c • C →
        area A B P = c * area A B C ∧ area B C P = a * area A B C ∧
          area C A P = b * area A B C := by
      rintro P a b c ha hb hc h rfl
      change area A B (mix a b c A B C) = _ ∧ area B C (mix a b c A B C) = _ ∧
        area C A (mix a b c A B C) = _
      refine ⟨area_mix hc h A B C, ?_, ?_⟩
      · rw [mix_rot, area_mix ha (by linear_combination h), area_rot]
      · rw [mix_rot, mix_rot, area_mix hb (by linear_combination h), area_rot, area_rot]
    refine ⟨abs_pos.2 (div_ne_zero hd two_ne_zero), weights, ?_⟩
    rintro D E F P Q T hD hE hF hP hQ hT
    have tD : IsTriple A B C D 0 (2 / 3) (1 / 3 : ℝ) :=
      triple_mix.2 ⟨by norm_num, by rw [hD, mix]; module⟩
    have tE : IsTriple B C A E 0 (2 / 3) (1 / 3 : ℝ) :=
      triple_mix.2 ⟨by norm_num, by rw [hE, mix]; module⟩
    have tF : IsTriple C A B F 0 (2 / 3) (1 / 3 : ℝ) :=
      triple_mix.2 ⟨by norm_num, by rw [hF, mix]; module⟩
    have eP : P = mix (1 / 7) (4 / 7) (2 / 7) A B C := hP
    have eQ : Q = mix (2 / 7) (1 / 7) (4 / 7) A B C := hQ
    have eT : T = mix (4 / 7) (2 / 7) (1 / 7) A B C := hT
    have eQ' : Q = mix (1 / 7) (4 / 7) (2 / 7) B C A := eQ.trans (mix_rot _ _ _ _ _ _)
    have eT' : T = mix (2 / 7) (1 / 7) (4 / 7) B C A := eT.trans (mix_rot _ _ _ _ _ _)
    have eP' : P = mix (4 / 7) (2 / 7) (1 / 7) B C A := eP.trans (mix_rot _ _ _ _ _ _)
    have eT2 : T = mix (1 / 7) (4 / 7) (2 / 7) C A B := eT'.trans (mix_rot _ _ _ _ _ _)
    have eP2 : P = mix (2 / 7) (1 / 7) (4 / 7) C A B := eP'.trans (mix_rot _ _ _ _ _ _)
    have eQ2 : Q = mix (4 / 7) (2 / 7) (1 / 7) C A B := eQ'.trans (mix_rot _ _ _ _ _ _)
    have perm : ∀ X Y Z : ℝ × ℝ, ({X, Y, Z} : Set (ℝ × ℝ)) = {Y, Z, X} := fun X Y Z => by
      rw [Set.insert_comm, Set.pair_comm X Z]
    have s1 := separated hd
    have s2 := separated (A := B) (B := C) (C := A) (by rwa [det_rot])
    have s3 := separated (A := C) (B := A) (C := B) (by rwa [det_rot, det_rot])
    rw [← eP, ← eQ, ← eT] at s1
    rw [← eP', ← eQ', ← eT', ← perm P Q T] at s2
    rw [← eP2, ← eQ2, ← eT2, perm T P Q] at s3
    refine ⟨⟨meet hABC tD tE (triple_mix.2 ⟨by norm_num, eP⟩),
      meet hB tE tF (triple_mix.2 ⟨by norm_num, eQ'⟩),
      meet hC tF tD (triple_mix.2 ⟨by norm_num, eT2⟩)⟩,
      ⟨⟨3 / 7, 6 / 7, by norm_num, by norm_num, by norm_num, by rw [hT, hD]; module,
        by rw [hP, hD]; module⟩,
      ⟨3 / 7, 6 / 7, by norm_num, by norm_num, by norm_num, by rw [hP, hE]; module,
        by rw [hQ, hE]; module⟩,
      ⟨3 / 7, 6 / 7, by norm_num, by norm_num, by norm_num, by rw [hQ, hF]; module,
        by rw [hT, hF]; module⟩⟩,
      ⟨(weights P _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP).1,
        (weights Q _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hQ).2.1,
        (weights T _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT).2.2,
        area_mul (by norm_num) ?_⟩, ?_, s2.1.symm, s3.1.symm, s1.1.symm, s1.2, s2.2, s3.2⟩
    · rw [hP, hQ, hT]
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · rw [eP, eQ, eT]
      exact cover A B C
  · obtain ⟨k, hk⟩ := det_map hf
    exact ⟨|k|, fun X Y Z => by rw [area, area, hk, mul_div_assoc, abs_mul]⟩

end Arche.Developments.MassesAndWater.Claim4
