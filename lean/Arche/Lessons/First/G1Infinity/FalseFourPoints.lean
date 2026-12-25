import Arche.Lessons.First.G1Affine.Lines
import Arche.Lessons.First.G1Infinity.Projection

set_option autoImplicit false

/-!
An affine map cannot send four points of a plane to four given points: the square
`(0,0), (1,0), (0,1), (1,1)` and the kite `(0,0), (1,0), (0,1), (2,2)`. A projective map can.
-/

namespace Arche.Lessons.First.G1Infinity.FalseFourPoints

open Projectivization Finset
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Averages (IsAffine average average_three map_averages)
open Arche.Lessons.First.G1Affine.Lines (IsLine OnOneLine line)
open Arche.Lessons.First.G1Infinity.AffineMaps
open Arche.Lessons.First.G1Infinity.Projection (cone mem_cone)

/-- No three of the four points are on one line. -/
def General {V X : Type} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (A B C D : X) : Prop :=
  ¬ OnOneLine ℝ A B C ∧ ¬ OnOneLine ℝ A B D ∧ ¬ OnOneLine ℝ A C D ∧ ¬ OnOneLine ℝ B C D

/-- The claim `geo.infinity.false-four-points`. A real affine plane is an affine space over `ℝ` whose
direction has the dimension 2. -/
def Claim : Prop :=
  ∀ (V X V' X' : Type) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] [AddCommGroup V']
    [Module ℝ V'] [AddTorsor V' X'], Module.finrank ℝ V = 2 → Module.finrank ℝ V' = 2 →
    ∀ (A B C D : X) (A' B' C' D' : X'), General A B C D → General A' B' C' D' →
      ∃ f : X → X', IsAffine ℝ f ∧ f A = A' ∧ f B = B' ∧ f C = C' ∧ f D = D'

/-- Three points of `ℝ²` on one line have the determinant 0. -/
theorem det_eq_zero {A B C : ℝ × ℝ} (h : OnOneLine ℝ A B C) :
    (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) = 0 := by
  obtain ⟨s, ⟨P, v, -, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := h
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem square_general : General ((0, 0) : ℝ × ℝ) (1, 0) (0, 1) (1, 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := det_eq_zero h
      norm_num at this

theorem kite_general : General ((0, 0) : ℝ × ℝ) (1, 0) (0, 1) (2, 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := det_eq_zero h
      norm_num at this

theorem weights : ∑ i, (![1, 1, -1] : Fin 3 → ℝ) i = 1 := by simp [Fin.sum_univ_three]

/-- The average `B + C - A`, with the weights `1`, `1`, `-1`. -/
theorem average_eq (A B C : ℝ × ℝ) : average univ ![(1 : ℝ), 1, -1] ![B, C, A] = B + C - A := by
  rw [average_three (by norm_num) B C A 0]
  simp [sub_eq_add_neg]

/-- An affine map with the images `A'`, `B'`, `C'` sends `D = B + C - A` to `B' + C' - A' = (1, 1)`. -/
theorem image_fourth {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAffine ℝ f) (hA : f (0, 0) = (0, 0))
    (hB : f (1, 0) = (1, 0)) (hC : f (0, 1) = (0, 1)) : f (1, 1) = (1, 1) := by
  have hD : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) - (0, 0) := by simp
  have h := (map_averages f).1.1 hf 3 ![1, 1, -1] ![(1, 0), (0, 1), (0, 0)] weights
  have h3 : (fun i => f ((![(1, 0), (0, 1), (0, 0)] : Fin 3 → ℝ × ℝ) i)) =
      ![(1, 0), (0, 1), (0, 0)] := by
    ext i : 1; fin_cases i
    · exact hB
    · exact hC
    · exact hA
  rw [h3, average_eq, ← hD] at h
  exact h

/-- The linear bijection `(t, x, y) ↦ (3 t - x - y, 2 x, 2 y)`. -/
noncomputable def A₀ : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)) where
  toFun w := (3 * w.1 - w.2.1 - w.2.2, (2 * w.2.1, 2 * w.2.2))
  map_add' v w := by ext <;> simp <;> ring
  map_smul' a w := by ext <;> simp <;> ring
  invFun w := ((w.1 + w.2.1 / 2 + w.2.2 / 2) / 3, (w.2.1 / 2, w.2.2 / 2))
  left_inv w := by ext <;> simp; ring
  right_inv w := by ext <;> simp <;> ring

theorem A₀_apply (t x y : ℝ) : A₀ (t, (x, y)) = (3 * t - x - y, (2 * x, 2 * y)) := rfl

/-- The point of the completed plane that belongs to `(x, y)`, with the origin `(0, 0)`. -/
noncomputable def pl (x y : ℝ) : ℙ ℝ (ℝ × (ℝ × ℝ)) := pt ℝ (0 : ℝ × ℝ) ((x, y) : ℝ × ℝ)

theorem pl_eq (x y : ℝ) : pl x y = mk ℝ (1, (x, y)) (height_one_ne_zero ℝ _) := by
  simp [pl, pt]

/-- The map in coordinates. -/
theorem formula {x y : ℝ} (h : 3 - x - y ≠ 0) :
    pmap A₀ (pl x y) = pl (2 * x / (3 - x - y)) (2 * y / (3 - x - y)) := by
  rw [pl_eq, pl_eq, pmap_mk]
  refine mk_eq_of_smul _ _ (3 - x - y) ?_
  rw [A₀_apply]
  ext <;> simp <;> field_simp

/-- The square goes to the kite. -/
theorem maps_four : pmap A₀ (pl 0 0) = pl 0 0 ∧ pmap A₀ (pl 1 0) = pl 1 0 ∧
    pmap A₀ (pl 0 1) = pl 0 1 ∧ pmap A₀ (pl 1 1) = pl 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [formula (by norm_num)] <;> norm_num

/-- There is only one such projective map. The images of `(1,0,0)`, `(1,1,0)`, `(1,0,1)`, `(1,1,1)` are
known up to factors `a`, `b`, `c`, `d`, and the sum relation between the vectors gives
`b = c = 2 d`, `a = 3 d`. -/
theorem unique_four (A : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ))) (h1 : pmap A (pl 0 0) = pl 0 0)
    (h2 : pmap A (pl 1 0) = pl 1 0) (h3 : pmap A (pl 0 1) = pl 0 1)
    (h4 : pmap A (pl 1 1) = pl 2 2) : pmap A = pmap A₀ := by
  simp only [pl_eq, pmap_mk, mk_eq_mk_iff'] at h1 h2 h3 h4
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  obtain ⟨d, hd⟩ := h4
  have hs : ((1, (1, 1)) : ℝ × (ℝ × ℝ)) = (1, (1, 0)) + (1, (0, 1)) - (1, (0, 0)) := by
    ext <;> simp
  rw [hs, map_sub, map_add, ← ha, ← hb, ← hc] at hd
  simp [Prod.ext_iff] at hd
  obtain ⟨e1, e2, e3⟩ := hd
  refine pmap_eq_of_smul A A₀ d fun w => ?_
  obtain ⟨t, x, y⟩ := w
  have hw : ((t, (x, y)) : ℝ × (ℝ × ℝ)) =
      (t - x - y) • (1, (0, 0)) + x • (1, (1, 0)) + y • (1, (0, 1)) := by
    ext <;> simp
    ring
  have hb2 : b = 2 * d := by linarith
  have hc2 : c = 2 * d := by linarith
  have ha3 : a = 3 * d := by linarith
  rw [A₀_apply, hw, map_add, map_add, map_smul, map_smul, map_smul, ← ha, ← hb, ← hc, hb2, hc2, ha3]
  ext <;> simp <;> ring

/-- The points that go to infinity are the points of the completion of the line `x + y = 3`. -/
theorem to_infinity (p : ℙ ℝ (ℝ × (ℝ × ℝ))) : pmap A₀ p ∈ infinity ℝ (ℝ × ℝ) ↔
    p ∈ flat (cone (0 : ℝ × ℝ) ((3, 0) : ℝ × ℝ) (Submodule.span ℝ {((1, -1) : ℝ × ℝ)})) := by
  induction p using Projectivization.ind with | h w hw =>
  obtain ⟨t, x, y⟩ := w
  rw [pmap_mk, mk_mem_infinity, mk_mem_flat, mem_cone, Submodule.mem_span_singleton, A₀_apply]
  constructor
  · intro h
    refine ⟨-y, ?_⟩
    ext <;> simp
    linarith
  · rintro ⟨a, h⟩
    simp [Prod.ext_iff] at h
    simp only
    linarith [h.1, h.2]

/-- Certifies `geo.infinity.false-four-points.witness`. No three points of either list are on one line,
`D = B + C - A` is the average with the weights `1, 1, -1`, every affine map with the first three
images sends `D` to `(1, 1) ≠ (2, 2)`, and the claim is false. The rest is the remark: there is exactly
one projective map of the completed planes that sends the first four points to the second four, it is
given by the formula, and exactly the points of the completed line `x + y = 3` go to infinity. -/
theorem witness :
    (General ((0, 0) : ℝ × ℝ) (1, 0) (0, 1) (1, 1) ∧
      General ((0, 0) : ℝ × ℝ) (1, 0) (0, 1) (2, 2)) ∧
    ((1, 1) : ℝ × ℝ) = average univ ![(1 : ℝ), 1, -1] ![(1, 0), (0, 1), (0, 0)] ∧
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f → f (0, 0) = (0, 0) → f (1, 0) = (1, 0) →
      f (0, 1) = (0, 1) → f (1, 1) = (1, 1) ∧ f (1, 1) ≠ (2, 2)) ∧
    ¬ Claim ∧
    ∃ g : ℙ ℝ (ℝ × (ℝ × ℝ)) → ℙ ℝ (ℝ × (ℝ × ℝ)),
      (IsProjective g ∧ g (pl 0 0) = pl 0 0 ∧ g (pl 1 0) = pl 1 0 ∧ g (pl 0 1) = pl 0 1 ∧
        g (pl 1 1) = pl 2 2) ∧
      (∀ g', IsProjective g' → g' (pl 0 0) = pl 0 0 → g' (pl 1 0) = pl 1 0 →
        g' (pl 0 1) = pl 0 1 → g' (pl 1 1) = pl 2 2 → g' = g) ∧
      (∀ x y : ℝ, 3 - x - y ≠ 0 →
        g (pl x y) = pl (2 * x / (3 - x - y)) (2 * y / (3 - x - y))) ∧
      ∀ p, g p ∈ infinity ℝ (ℝ × ℝ) ↔
        p ∈ flat (cone (0 : ℝ × ℝ) ((3, 0) : ℝ × ℝ) (Submodule.span ℝ {((1, -1) : ℝ × ℝ)})) := by
  have hf : ∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f → f (0, 0) = (0, 0) → f (1, 0) = (1, 0) →
      f (0, 1) = (0, 1) → f (1, 1) = (1, 1) ∧ f (1, 1) ≠ (2, 2) := fun f h hA hB hC => by
    have h1 := image_fourth h hA hB hC
    exact ⟨h1, by rw [h1]; norm_num⟩
  refine ⟨⟨square_general, kite_general⟩, by rw [average_eq]; simp, hf, fun h => ?_,
    pmap A₀, ⟨⟨A₀, rfl⟩, maps_four⟩, ?_, fun x y => formula, to_infinity⟩
  · obtain ⟨f, ha, hA, hB, hC, hD⟩ := h (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) (by simp) (by simp)
      _ _ _ _ _ _ _ _ square_general kite_general
    exact (hf f ha hA hB hC).2 hD
  · rintro _ ⟨A, rfl⟩ h1 h2 h3 h4
    exact unique_four A h1 h2 h3 h4

end Arche.Lessons.First.G1Infinity.FalseFourPoints
