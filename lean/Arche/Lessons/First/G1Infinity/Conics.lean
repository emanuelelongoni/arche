import Mathlib.Data.Set.Card
import Arche.Lessons.First.G1Infinity.AffineMaps

set_option autoImplicit false

/-!
The circle, the parabola and the hyperbola in the real projective plane. As in the problem, the height
is written last: the points are `[x : y : z]`, the point `(x, y)` of `ℝ²` is `[x : y : 1]`, and the
points with `z = 0` are at infinity.
-/

namespace Arche.Lessons.First.G1Infinity.Conics

open Projectivization
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Averages (IsAffine)
open Arche.Lessons.First.G1Infinity.AffineMaps

/-- The real projective plane. -/
abbrev Plane := ℙ ℝ (ℝ × ℝ × ℝ)

/-- The points `[x : y : z]` with `F(x, y, z) = 0`, for all coordinates of the point. -/
def curve (F : ℝ → ℝ → ℝ → ℝ) : Set Plane :=
  {p | ∀ x y z, ∀ h : ((x, y, z) : ℝ × ℝ × ℝ) ≠ 0, p = mk ℝ (x, y, z) h → F x y z = 0}

/-- `C : x² + y² = z²`. -/
def C : Set Plane := curve fun x y z => x ^ 2 + y ^ 2 - z ^ 2

/-- `P : y z = x²`. -/
def P : Set Plane := curve fun x y z => y * z - x ^ 2

/-- `H : x y = z²`. -/
def H : Set Plane := curve fun x y z => x * y - z ^ 2

/-- The points at infinity, `z = 0`. -/
def inf : Set Plane := curve fun _ _ z => z

theorem last_ne_zero (x y : ℝ) : ((x, y, 1) : ℝ × ℝ × ℝ) ≠ 0 := by simp

/-- The point `[x : y : 1]`. -/
noncomputable def aff (v : ℝ × ℝ) : Plane := mk ℝ (v.1, v.2, 1) (last_ne_zero _ _)

/-- The equation can be tested on one triple of coordinates, if `F` is homogeneous of degree `n`. -/
theorem mk_mem_curve {F : ℝ → ℝ → ℝ → ℝ} (n : ℕ)
    (hF : ∀ a x y z, F (a * x) (a * y) (a * z) = a ^ n * F x y z) {x y z : ℝ}
    (h : ((x, y, z) : ℝ × ℝ × ℝ) ≠ 0) : mk ℝ (x, y, z) h ∈ curve F ↔ F x y z = 0 := by
  refine ⟨fun h1 => h1 x y z h rfl, fun h1 x' y' z' h' h2 => ?_⟩
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h2.symm
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl, rfl⟩ := ha
  rw [hF, h1, mul_zero]

section Equations
variable {x y z : ℝ} (h : ((x, y, z) : ℝ × ℝ × ℝ) ≠ 0)

theorem mem_C : mk ℝ (x, y, z) h ∈ C ↔ x ^ 2 + y ^ 2 - z ^ 2 = 0 :=
  mk_mem_curve 2 (fun a x y z => by ring) h

theorem mem_P : mk ℝ (x, y, z) h ∈ P ↔ y * z - x ^ 2 = 0 :=
  mk_mem_curve 2 (fun a x y z => by ring) h

theorem mem_H : mk ℝ (x, y, z) h ∈ H ↔ x * y - z ^ 2 = 0 :=
  mk_mem_curve 2 (fun a x y z => by ring) h

theorem mem_inf : mk ℝ (x, y, z) h ∈ inf ↔ z = 0 :=
  mk_mem_curve 1 (fun a x y z => by ring) h

end Equations

theorem e1 : ((1, 0, 0) : ℝ × ℝ × ℝ) ≠ 0 := by simp
theorem e2 : ((0, 1, 0) : ℝ × ℝ × ℝ) ≠ 0 := by simp

/-- Step 1. The circle has no point at infinity. -/
theorem C_inf : C ∩ inf = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [mem_C, mem_inf]
  rintro ⟨h, rfl⟩
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact hw (by rw [hx, hy]; rfl)

/-- Step 1. The parabola has the point `[0 : 1 : 0]` at infinity. -/
theorem P_inf : P ∩ inf = {mk ℝ (0, 1, 0) e2} := by
  ext p
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [Set.mem_inter_iff, mem_P, mem_inf, Set.mem_singleton_iff, mk_eq_mk_iff']
  constructor
  · rintro ⟨h, rfl⟩
    have hx : x = 0 := by simpa using h
    exact ⟨y, by simp [hx]⟩
  · rintro ⟨a, h⟩
    simp [Prod.ext_iff] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp

/-- Step 1. The hyperbola has the points `[1 : 0 : 0]` and `[0 : 1 : 0]` at infinity. -/
theorem H_inf : H ∩ inf = {mk ℝ (1, 0, 0) e1, mk ℝ (0, 1, 0) e2} := by
  ext p
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [Set.mem_inter_iff, mem_H, mem_inf, Set.mem_insert_iff, Set.mem_singleton_iff, mk_eq_mk_iff',
    mk_eq_mk_iff']
  constructor
  · rintro ⟨h, rfl⟩
    have hxy : x * y = 0 := by simpa using h
    rcases mul_eq_zero.1 hxy with hx | hy
    · exact Or.inr ⟨y, by simp [hx]⟩
    · exact Or.inl ⟨x, by simp [hy]⟩
  · rintro (⟨a, h⟩ | ⟨a, h⟩) <;>
    · simp [Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp [← h1, ← h2, ← h3]

theorem two_points : mk ℝ ((1, 0, 0) : ℝ × ℝ × ℝ) e1 ≠ mk ℝ (0, 1, 0) e2 := by
  rw [Ne, mk_eq_mk_iff']
  rintro ⟨a, h⟩
  simp [Prod.ext_iff] at h

/-- Step 2. The map `(x, y, z) ↦ (z - y, z + y, x)`. -/
noncomputable def A₁ : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun w := (w.2.2 - w.2.1, w.2.2 + w.2.1, w.1)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' a w := by ext <;> simp [mul_sub, mul_add]
  invFun w := (w.2.2, (w.2.1 - w.1) / 2, (w.1 + w.2.1) / 2)
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp <;> ring

/-- Step 2. The map `(x, y, z) ↦ (x, z + y, z - y)`. -/
noncomputable def A₂ : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun w := (w.1, w.2.2 + w.2.1, w.2.2 - w.2.1)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' a w := by ext <;> simp [mul_sub, mul_add]
  invFun w := (w.1, (w.2.1 - w.2.2) / 2, (w.2.1 + w.2.2) / 2)
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp <;> ring

/-- A point is on `C` exactly if its image is on `H`, since `X Y - Z² = z² - y² - x²`. -/
theorem A₁_mem (p : Plane) : pmap A₁ p ∈ H ↔ p ∈ C := by
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [pmap_mk, mem_C]
  refine (mem_H _).trans ?_
  have h : (z - y) * (z + y) - x ^ 2 = -(x ^ 2 + y ^ 2 - z ^ 2) := by ring
  change (z - y) * (z + y) - x ^ 2 = 0 ↔ _
  rw [h, neg_eq_zero]

/-- A point is on `C` exactly if its image is on `P`, since `Y Z - X² = z² - y² - x²`. -/
theorem A₂_mem (p : Plane) : pmap A₂ p ∈ P ↔ p ∈ C := by
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [pmap_mk, mem_C]
  refine (mem_P _).trans ?_
  have h : (z + y) * (z - y) - x ^ 2 = -(x ^ 2 + y ^ 2 - z ^ 2) := by ring
  change (z + y) * (z - y) - x ^ 2 = 0 ↔ _
  rw [h, neg_eq_zero]

/-- A projective map is surjective. -/
theorem pmap_surjective (A : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) : Function.Surjective (pmap A) := by
  intro q
  induction q using Projectivization.ind with | h w hw =>
  refine ⟨mk ℝ (A.symm w) (A.symm.map_ne_zero_iff.2 hw), ?_⟩
  simp only [pmap_mk, LinearEquiv.apply_symm_apply]

theorem image_eq (A : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) {S T : Set Plane}
    (h : ∀ p, pmap A p ∈ T ↔ p ∈ S) : pmap A '' S = T := by
  rw [← Set.image_preimage_eq T (pmap_surjective A)]
  congr 1
  ext p
  exact (h p).symm

/-- Under the first map exactly the points `(0, 1)` and `(0, -1)` of the circle go to infinity. -/
theorem A₁_inf {p : Plane} (hp : p ∈ C) : pmap A₁ p ∈ inf ↔ p = aff (0, 1) ∨ p = aff (0, -1) := by
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [mem_C] at hp
  rw [pmap_mk, aff, aff, mk_eq_mk_iff', mk_eq_mk_iff']
  refine (mem_inf _).trans ?_
  change x = 0 ↔ _
  constructor
  · rintro rfl
    have h : (y - z) * (y + z) = 0 := by linear_combination hp
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ⟨z, by ext <;> simp; linarith⟩
    · exact Or.inr ⟨z, by ext <;> simp; linarith⟩
  · rintro (⟨a, h⟩ | ⟨a, h⟩) <;> simpa using (congrArg Prod.fst h).symm

/-- Under the second map only the point `(0, 1)` of the circle goes to infinity. -/
theorem A₂_inf {p : Plane} (hp : p ∈ C) : pmap A₂ p ∈ inf ↔ p = aff (0, 1) := by
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [mem_C] at hp
  rw [pmap_mk, aff, mk_eq_mk_iff']
  refine (mem_inf _).trans ?_
  change z - y = 0 ↔ _
  constructor
  · intro h
    obtain rfl : z = y := by linarith
    have hx : x = 0 := by
      have : x ^ 2 = 0 := by linear_combination hp
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact ⟨z, by simp [hx]⟩
  · rintro ⟨a, h⟩
    simp [Prod.ext_iff] at h
    linarith [h.2.1, h.2.2]

/-- The change of the order of the coordinates, `(x, y, z) ↦ (z, (x, y))`. It leads to the completion
`ℙ(ℝ × ℝ²)` with the height written first. -/
def order : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)) where
  toFun w := (w.2.2, (w.1, w.2.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := (w.2.1, w.2.2, w.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 3. The projective extension `g` of a bijective affine map sends points at infinity to points
at infinity, and the others to others. -/
theorem keeps_inf {f : ℝ × ℝ → ℝ × ℝ} (hf : Function.Bijective f) (hfa : IsAffine ℝ f)
    {g : Plane → Plane} (hg : IsProjective g) (hgf : ∀ v, g (aff v) = aff (f v)) (p : Plane) :
    g p ∈ inf ↔ p ∈ inf := by
  obtain ⟨A, rfl⟩ := hg
  let B := (order.symm.trans A).trans order
  have hB : ∀ p, pmap B (pmap order p) = pmap order (pmap A p) := fun p => by
    induction p using Projectivization.ind with | h w hw =>
    simp only [pmap_mk]
    congr 1
  have hpt : ∀ v : ℝ × ℝ, pmap order (aff v) = pt ℝ (0 : ℝ × ℝ) v := fun v => by
    rw [aff, pmap_mk, pt]
    congr 1
    ext <;> simp [order]
  -- `B` is the extension of `f` in `geo.infinity.affine-maps`
  obtain ⟨L, hL⟩ := id hfa
  obtain ⟨g₀, -, huniq, hdir⟩ := (affine_maps (0 : ℝ × ℝ) (0 : ℝ × ℝ)).1 f hf hfa
  have hBg : pmap B = g₀ := huniq _ ⟨B, rfl⟩ fun v => by rw [← hpt, hB, hgf, hpt]
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨x, y, z⟩ := w
  rw [mem_inf]
  constructor
  · -- a point with `z ≠ 0` is a point of `ℝ²`
    intro h
    by_contra hz
    have h1 : mk ℝ (x, y, z) hw = aff (x / z, y / z) :=
      mk_eq_of_smul _ _ z (by ext <;> simp <;> field_simp)
    rw [h1, hgf, aff, mem_inf] at h
    exact one_ne_zero h
  · rintro rfl
    have hv : ((x, y) : ℝ × ℝ) ≠ 0 := fun h0 => hw (by
      rw [Prod.mk_eq_zero] at h0; rw [h0.1, h0.2]; rfl)
    obtain ⟨hLv, h1⟩ := hdir L hL (x, y) hv
    have h2 : pmap order (pmap A (mk ℝ (x, y, 0) hw)) = dirPt ℝ (L (x, y)) hLv := by
      rw [← hB, hBg]; exact h1
    have h3 : (order (A (x, y, 0))).1 = 0 :=
      (mk_mem_infinity (order.map_ne_zero_iff.2 (A.map_ne_zero_iff.2 hw))).1
        (show pmap order (pmap A (mk ℝ (x, y, 0) hw)) ∈ infinity ℝ (ℝ × ℝ) by
          rw [h2]; exact (mk_mem_infinity _).2 rfl)
    exact (mem_inf _).2 h3

/-- Step 3. So a set and its image have the same number of points at infinity. -/
theorem same_number {f : ℝ × ℝ → ℝ × ℝ} (hf : Function.Bijective f) (hfa : IsAffine ℝ f)
    {g : Plane → Plane} (hg : IsProjective g) (hgf : ∀ v, g (aff v) = aff (f v)) (S : Set Plane) :
    (g '' S ∩ inf).encard = (S ∩ inf).encard := by
  have h : g '' S ∩ inf = g '' (S ∩ inf) := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, (keeps_inf hf hfa hg hgf p).1 hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hi⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (keeps_inf hf hfa hg hgf p).2 hi⟩
  obtain ⟨A, rfl⟩ := hg
  rw [h]
  exact Function.Injective.encard_image (Projectivization.map_injective _ A.injective) _

/-- Certifies `x.geo.infinity.conics.solution`.
(a) The equations of the three curves in `ℝ²`, their points at infinity and the numbers of these.
(b) The two projective maps, the images of the circle, and the points of the circle that go to
infinity. (c) If `g` is the projective extension of a bijective affine map of `ℝ²`, it sends none of the
three curves onto another. -/
theorem conics :
    ((∀ x y : ℝ, (aff (x, y) ∈ C ↔ x ^ 2 + y ^ 2 = 1) ∧ (aff (x, y) ∈ P ↔ y = x ^ 2) ∧
        (aff (x, y) ∈ H ↔ x * y = 1)) ∧
      C ∩ inf = ∅ ∧ P ∩ inf = {mk ℝ (0, 1, 0) e2} ∧
      H ∩ inf = {mk ℝ (1, 0, 0) e1, mk ℝ (0, 1, 0) e2} ∧
      (C ∩ inf).encard = 0 ∧ (P ∩ inf).encard = 1 ∧ (H ∩ inf).encard = 2) ∧
    ((∃ g : Plane → Plane, IsProjective g ∧
        (∀ x y z h, ∃ h', g (mk ℝ (x, y, z) h) = mk ℝ (z - y, z + y, x) h') ∧ g '' C = H ∧
        ∀ p ∈ C, g p ∈ inf ↔ p = aff (0, 1) ∨ p = aff (0, -1)) ∧
      ∃ g : Plane → Plane, IsProjective g ∧
        (∀ x y z h, ∃ h', g (mk ℝ (x, y, z) h) = mk ℝ (x, z + y, z - y) h') ∧ g '' C = P ∧
        ∀ p ∈ C, g p ∈ inf ↔ p = aff (0, 1)) ∧
    ∀ f : ℝ × ℝ → ℝ × ℝ, Function.Bijective f → IsAffine ℝ f →
      ∀ g : Plane → Plane, IsProjective g → (∀ v, g (aff v) = aff (f v)) →
        g '' C ≠ P ∧ g '' C ≠ H ∧ g '' P ≠ C ∧ g '' P ≠ H ∧ g '' H ≠ C ∧ g '' H ≠ P := by
  have nC : (C ∩ inf).encard = 0 := by rw [C_inf, Set.encard_empty]
  have nP : (P ∩ inf).encard = 1 := by rw [P_inf, Set.encard_singleton]
  have nH : (H ∩ inf).encard = 2 := by rw [H_inf, Set.encard_pair two_points]
  refine ⟨⟨fun x y => ⟨?_, ?_, ?_⟩, C_inf, P_inf, H_inf, nC, nP, nH⟩,
    ⟨⟨pmap A₁, ⟨A₁, rfl⟩, fun x y z h => ⟨_, rfl⟩, image_eq A₁ A₁_mem, fun p => A₁_inf⟩,
      pmap A₂, ⟨A₂, rfl⟩, fun x y z h => ⟨_, rfl⟩, image_eq A₂ A₂_mem, fun p => A₂_inf⟩,
    fun f hf hfa g hg hgf => ?_⟩
  · rw [aff, mem_C, one_pow, sub_eq_zero]
  · rw [aff, mem_P, mul_one, sub_eq_zero]
  · rw [aff, mem_H, one_pow, sub_eq_zero]
  · have key : ∀ S T : Set Plane, (S ∩ inf).encard ≠ (T ∩ inf).encard → g '' S ≠ T :=
      fun S T hne h => hne (by rw [← h, same_number hf hfa hg hgf])
    refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩ <;>
      simp only [nC, nP, nH] <;> norm_num

end Arche.Lessons.First.G1Infinity.Conics
