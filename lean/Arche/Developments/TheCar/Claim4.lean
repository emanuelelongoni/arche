import Mathlib.Tactic
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

namespace Arche.Developments.TheCar.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.infinity.cross-ratio.the-car`, stated in the section "A ratio
of ratios".

`cr` is the cross ratio of the certificate of `geo.infinity.cross-ratio-kept`, for points of a
projective space; its values are numbers or `∞`. There `hat O P` is the point `K (1, P - O)` that belongs
to the point `P` of an affine space, `IsPt P w` says that `P = K w` with `w ≠ 0`, and `pmap T` is the
projective map of the linear bijection `T`. The number `crNum` is the formula with two quotients.
-/

open scoped LinearAlgebra.Projectivization OnePoint
open Module Arche.Lessons.First.G1Infinity.CrossRatio

/-- The formula `(D - B) / (C - B) * ((C - A) / (D - A))` for four numbers. -/
def crNum {K : Type*} [Field K] (A B C D : K) : K := (D - B) / (C - B) * ((C - A) / (D - A))

/-- The number `x` as the point `K (1, x)` of the projective line. -/
def pt {K : Type*} [Field K] (x : K) : ℙ K (K × K) := hat (0 : K) x

/-- On the line of numbers the formula gives the cross ratio of the four points. -/
theorem cr_eq_crNum {K : Type*} [Field K] {A B C D : K} (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) (hDA : D ≠ A) :
    cr (pt A) (pt B) (pt C) (pt D) = ((crNum A B C D : K) : OnePoint K) := by
  have h1 : C - B ≠ 0 := sub_ne_zero.2 hBC.symm
  have h2 : D - A ≠ 0 := sub_ne_zero.2 hDA
  have h3 : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  have h4 : C - A ≠ 0 := sub_ne_zero.2 hAC.symm
  have hp : ∀ P : K, IsPt (pt P) ((1 : K), P) := fun P => by
    simpa [pt] using isPt_hat (K := K) (0 : K) P
  -- the vectors `a = (B - C) (1, A)` and `b = (C - A) (1, B)`
  refine cr_eq ((hat_injective _).ne hAB) ((hp A).smul (sub_ne_zero.2 hBC)) ((hp B).smul h4) ?_ ?_
  · convert (hp C).smul h3 using 1
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  · convert (hp D).smul (div_ne_zero (mul_ne_zero h3 h4) h2) using 1
    unfold crNum
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring

/-- The picture of the post `s` has the cross ratio `s` with 60, 0 and 15. -/
theorem crNum_post {s : ℝ} (hs : s ≠ -3) : crNum 60 0 15 (60 * s / (3 + s)) = s := by
  have h : 3 + s ≠ 0 := fun h => hs (by linarith)
  have e : 60 * s / (3 + s) - 60 = -180 / (3 + s) := by field_simp; ring
  unfold crNum
  rw [e]
  field_simp
  ring

/-- The claim `m4`. -/
theorem certificate :
    -- the points 60, 0, 15, 40 of the picture, and the picture of every post `s`
    crNum (60 : ℝ) 0 15 40 = 6 ∧
    (∀ s : ℝ, s ≠ -3 → crNum 60 0 15 (60 * s / (3 + s)) = s) ∧
    -- these numbers are the cross ratios of the points of the projective line
    cr (pt 60) (pt 0) (pt 15) (pt 40) = ((6 : ℝ) : OnePoint ℝ) ∧
    (∀ s : ℝ, s ≠ -3 → cr (pt 60) (pt 0) (pt 15) (pt (60 * s / (3 + s))) =
      (s : OnePoint ℝ)) ∧
    -- the road `P₀ + s v` in an affine space: `I` is its point at infinity; the cross ratio of `I`, the
    -- posts 0 and 1 and the point `s` is `s`
    (∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (O P₀ : X) (v : V),
      v ≠ 0 → ∀ I : ℙ K (K × V), IsPt I ((0 : K), v) → ∀ s : K,
        cr I (hat O P₀) (hat O (v +ᵥ P₀)) (hat O (s • v +ᵥ P₀)) = (s : OnePoint K)) ∧
    -- a linear bijection `T` and linearly independent vectors `a`, `b`
    (∀ (K W W' : Type*) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
      (T : W ≃ₗ[K] W') (a b : W), LinearIndependent K ![a, b] →
      LinearIndependent K ![T a, T b] ∧
      -- `K (t a + b)` is a point, and it is sent to `K (t T a + T b)`
      (∀ t : K, t • a + b ≠ 0 ∧ ∀ D : ℙ K W, IsPt D (t • a + b) →
        IsPt (pmap T D) (t • T a + T b)) ∧
      -- so the four points with the cross ratio `t` are sent to four points with the cross ratio `t`
      ∀ (t : K) (A B C D : ℙ K W), IsPt A a → IsPt B b → IsPt C (a + b) → IsPt D (t • a + b) →
        cr A B C D = (t : OnePoint K) ∧
        cr (pmap T A) (pmap T B) (pmap T C) (pmap T D) = (t : OnePoint K)) ∧
    -- and the cross ratio of any four points of a line, the first three different, is kept
    (∀ (K W W' : Type*) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
      (T : W ≃ₗ[K] W') (L : Submodule K W), finrank K L = 2 → ∀ A B C D : ℙ K W,
      A.submodule ≤ L → B.submodule ≤ L → C.submodule ≤ L → D.submodule ≤ L →
      A ≠ B → A ≠ C → B ≠ C →
      cr (pmap T A) (pmap T B) (pmap T C) (pmap T D) = cr A B C D) := by
  have h6 : crNum (60 : ℝ) 0 15 40 = 6 := by norm_num [crNum]
  refine ⟨h6, fun s hs => crNum_post hs, ?_, fun s hs => ?_, ?_, ?_, ?_⟩
  · rw [cr_eq_crNum (by norm_num) (by norm_num) (by norm_num) (by norm_num), h6]
  · have h : 3 + s ≠ 0 := fun h => hs (by linarith)
    have h60 : 60 * s / (3 + s) ≠ 60 := by
      rw [Ne, div_eq_iff h]
      intro h
      linarith
    rw [cr_eq_crNum (by norm_num) (by norm_num) (by norm_num) h60, crNum_post hs]
  · intro K V X _ _ _ _ O P₀ v _ I hI s
    refine cr_eq (infinity_ne_hat hI O P₀) hI (isPt_hat O P₀) ?_ ?_
    · convert isPt_hat (K := K) O (v +ᵥ P₀) using 1
      simp [vadd_vsub_assoc]
    · convert isPt_hat (K := K) O (s • v +ᵥ P₀) using 1
      simp [vadd_vsub_assoc]
  · intro K W W' _ _ _ _ _ T a b hab
    have hi := LinearIndependent.pair_iff.1 hab
    refine ⟨LinearIndependent.pair_iff.2 fun s t e => hi s t (T.injective (by simpa using e)),
      fun t => ⟨fun h => one_ne_zero (hi t 1 (by simpa using h)).2, fun D hD => ?_⟩, ?_⟩
    · simpa using hD.pmap T
    · intro t A B C D hA hB hC hD
      have hAB := hA.ne hB hi
      exact ⟨cr_eq hAB hA hB hC hD, cr_eq ((pmap_injective T).ne hAB) (hA.pmap T) (hB.pmap T)
        (by simpa using hC.pmap T) (by simpa using hD.pmap T)⟩
  · intro K W W' _ _ _ _ _ T L hL A B C D hA hB hC hD
    exact cr_pmap T hL hA hB hC hD

end Arche.Developments.TheCar.Claim4
