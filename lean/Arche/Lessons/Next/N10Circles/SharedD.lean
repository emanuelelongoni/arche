import Arche.Lessons.CircleInversion.Circles
import Arche.Lessons.CircleInversion.Moebius

/-! Lemmas for `CircleMaps`, `Antipodes`, `Turns` and `Period`. A fractional linear map of the
extended plane is `z ↦ M • z` for an invertible matrix `M`. Inversions are written as conjugation
followed by a fractional linear map. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.SharedD

open Complex OnePoint Matrix Matrix.ProjGenLinGroup
open Arche.Lessons.CircleInversion
open Arche.Lessons.CircleInversion.Shared Arche.Lessons.CircleInversion.Circles
open Arche.Lessons.CircleInversion.Moebius (scaling scalingMap mkEq sameMap matrixOfFixed colNe)
open scoped ComplexConjugate MatrixGroups

/-- The invertible matrix with the rows `(a, b)` and `(c, d)`. -/
def gl (a b c d : ℂ) (h : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])

lemma gl_val (a b c d : ℂ) (h) : (gl a b c d h).val = !![a, b; c, d] := rfl

lemma gl_coe (a b c d : ℂ) (h) (z : ℂ) : gl a b c d h • (z : Plane) =
    if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : ℂ) : Plane) := by
  rw [smul_some_eq_ite]; rfl

lemma gl_infty (a b c d : ℂ) (h) : gl a b c d h • (∞ : Plane) =
    if c = 0 then ∞ else ((a / c : ℂ) : Plane) := by
  rw [smul_infty_eq_ite]; rfl

lemma gl_eta (M : GL (Fin 2) ℂ) : ∃ a b c d, ∃ h : a * d - b * c ≠ 0, M = gl a b c d h := by
  have h := M.det_ne_zero
  rw [det_fin_two] at h
  exact ⟨_, _, _, _, h, Units.ext (by rw [gl_val]; exact eta_fin_two _)⟩

/-- `f` is a fractional linear map. -/
def IsFrac (f : Plane → Plane) : Prop := ∃ M : GL (Fin 2) ℂ, ∀ z, f z = M • z

/-- `f` carries generalised circles to generalised circles. -/
def Keeps (f : Plane → Plane) : Prop := ∀ C, GenCircle C → GenCircle (f '' C)

lemma Keeps.comp {f g : Plane → Plane} (hf : Keeps f) (hg : Keeps g) : Keeps (f ∘ g) :=
  fun C hC => by rw [Set.image_comp]; exact hf _ (hg C hC)

lemma keeps_smul (M : GL (Fin 2) ℂ) : Keeps (fun z => M • z) := by
  obtain ⟨a, b, c, d, h, rfl⟩ := gl_eta M
  have e : (fun z : Plane => gl a b c d h • z) = mob ⟨a, b, c, d⟩ := by
    funext z
    induction z using OnePoint.rec with
    | infty => rw [gl_infty, mob_infty]
    | coe x => rw [gl_coe, mob_coe]
  intro C hC
  rw [e]
  exact mob_gen (M := ⟨a, b, c, d⟩) h hC

lemma keeps_bar : Keeps bar := fun _ => bar_gen

/-- The matrix with the conjugate entries. -/
def cj (M : GL (Fin 2) ℂ) : GL (Fin 2) ℂ := M.map (starRingEnd ℂ)

lemma bar_smul (M : GL (Fin 2) ℂ) (z : Plane) : bar (M • z) = cj M • bar z := by
  have e (y : Plane) : bar y = OnePoint.map (starRingEnd ℂ) y := by
    induction y using OnePoint.rec <;> rfl
  rw [e, e, OnePoint.map_smul]; rfl

/-- The inversion in the generalised circle is conjugation followed by a fractional linear map. -/
lemma inversion_form {C : Set Plane} {I : Plane → Plane} (h : InversionIn C I) :
    ∃ M : GL (Fin 2) ℂ, ∀ z, I z = M • bar z := by
  rcases h with ⟨c, r, hr, -, rfl⟩ | ⟨w, t, hw, -, rfl⟩
  · refine ⟨gl c ((r : ℂ) ^ 2 - c * conj c) 1 (-conj c) (by
      rw [show c * -conj c - ((r : ℂ) ^ 2 - c * conj c) * 1 = -(r : ℂ) ^ 2 by ring]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (ofReal_ne_zero.mpr hr.ne'))), fun z => ?_⟩
    rw [inv_eq]
    induction z using OnePoint.rec with
    | infty => rw [bar_infty, gl_infty, mob_infty]; rfl
    | coe x => rw [bar_coe, gl_coe, mob_coe]; rfl
  · have w' : conj w ≠ 0 := (map_ne_zero _).mpr hw
    refine ⟨gl (-w) (2 * t) 0 (conj w) (by simpa using hw), fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => rw [bar_infty, gl_infty, ite_eq_left rfl, refl_infty]
    | coe x =>
      rw [bar_coe, gl_coe, ite_eq_right (by simpa using hw), refl_coe, OnePoint.coe_eq_coe]
      have re : (((conj w * x).re : ℝ) : ℂ) = (conj w * x + w * conj x) / 2 := by
        rw [re_eq_add_conj, map_mul, conj_conj]
      push_cast
      rw [re, ← mul_conj, zero_mul, zero_add]
      generalize conj w = v at w' ⊢
      field_simp
      ring

lemma inversion_keeps {C : Set Plane} {I : Plane → Plane} (h : InversionIn C I) : Keeps I := by
  obtain ⟨M, hM⟩ := inversion_form h
  rw [show I = (fun z => M • z) ∘ bar from funext hM]
  exact (keeps_smul M).comp keeps_bar

lemma refl_invol {w : ℂ} (t : ℝ) (hw : w ≠ 0) : Function.Involutive (refl w t) := by
  intro z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have n : normSq w ≠ 0 := (normSq_pos.mpr hw).ne'
    have re (q : ℝ) : (conj w * (x - (q : ℂ) * w)).re = (conj w * x).re - q * normSq w := by
      simp [normSq_apply]; ring
    rw [refl_coe, refl_coe, re, OnePoint.coe_eq_coe, div_mul_cancel₀ _ n, sub_sub, ← add_mul,
      ← ofReal_add, sub_eq_self]
    refine mul_eq_zero_of_left ?_ _
    rw [ofReal_eq_zero]; field_simp; ring

lemma inversion_invol {C : Set Plane} {I : Plane → Plane} (h : InversionIn C I) :
    Function.Involutive I := by
  rcases h with ⟨c, r, hr, -, rfl⟩ | ⟨w, t, hw, -, rfl⟩
  · exact inv_involutive c hr
  · exact refl_invol t hw

/-- An inversion fixes every point of its circle. -/
lemma inversion_fixes {C : Set Plane} {I : Plane → Plane} (h : InversionIn C I) {z : Plane}
    (hz : z ∈ C) : I z = z := by
  rcases h with ⟨c, r, hr, rfl, rfl⟩ | ⟨w, t, hw, rfl, rfl⟩
  · exact (fixed c hr z).mpr hz
  · induction z using OnePoint.rec with
    | infty => rfl
    | coe x => rw [mem_line_coe] at hz; rw [refl_coe, hz]; simp

lemma exists_inversion {C : Set Plane} (h : GenCircle C) : ∃ I, InversionIn C I := by
  rcases h with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · exact ⟨_, .inl ⟨a, s, hs, rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨w, t, hw, rfl, rfl⟩⟩

/-- `f` is an inversion in some generalised circle. -/
def IsInversion (f : Plane → Plane) : Prop := ∃ C, GenCircle C ∧ InversionIn C f

/-- The product of a list of maps. -/
def prod (L : List (Plane → Plane)) : Plane → Plane := L.foldr (· ∘ ·) id

lemma prod_append (L K : List (Plane → Plane)) : prod (L ++ K) = prod L ∘ prod K := by
  induction L with
  | nil => rfl
  | cons f L ih => change f ∘ prod (L ++ K) = _; rw [ih]; rfl

lemma isInversion_inv (c : ℂ) {r : ℝ} (hr : 0 < r) : IsInversion (inv c r) :=
  ⟨_, .inl ⟨c, r, hr, rfl⟩, .inl ⟨c, r, hr, rfl, rfl⟩⟩
lemma isInversion_refl {w : ℂ} (hw : w ≠ 0) (t : ℝ) : IsInversion (refl w t) :=
  ⟨_, .inr ⟨w, t, hw, rfl⟩, .inr ⟨w, t, hw, rfl, rfl⟩⟩

/-- The reflection in a line through `0`. -/
lemma refl_zero {w : ℂ} (hw : w ≠ 0) (x : ℂ) :
    refl w 0 x = ((-(w / conj w) * conj x : ℂ) : Plane) := by
  have w' : conj w ≠ 0 := (map_ne_zero _).mpr hw
  rw [refl_coe, OnePoint.coe_eq_coe]
  have re : (((conj w * x).re : ℝ) : ℂ) = (conj w * x + w * conj x) / 2 := by
    rw [re_eq_add_conj, map_mul, conj_conj]
  push_cast
  rw [re, ← mul_conj]
  generalize conj w = v at w' ⊢
  field_simp
  ring

/-- Conjugation is the reflection in the real line. -/
lemma refl_I : refl I 0 = bar := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => rw [refl_zero I_ne_zero, bar_coe]; simp

/-- With three fixed points a fractional linear map is the identity. -/
lemma three_fixed (M : GL (Fin 2) ℂ) {x y z : Plane} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : M • x = x) (hy : M • y = y) (hz : M • z = z) (p : Plane) : M • p = p := by
  refine (matrixOfFixed M).mp ?_ p
  by_contra n
  have tw : ({x, y, z} : Set Plane) ⊆ {p | M • p = p} := by
    rintro p (rfl | rfl | rfl) <;> assumption
  have c3 : ({x, y, z} : Set Plane).encard = 3 := Set.encard_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
  have le := Set.encard_le_encard tw
  rw [c3] at le
  by_cases h : Arche.Lessons.CircleInversion.Moebius.tau M = 4
  · obtain ⟨u, -, hu⟩ := (Arche.Lessons.CircleInversion.Moebius.parabolic n h).1
    exact xy ((hu x hx).trans (hu y hy).symm)
  · rw [(Arche.Lessons.CircleInversion.Moebius.twoFixed h).1] at le
    exact absurd le (by decide)

/-- The matrix that sends `∞` to `x` and `0` to `y`. -/
def frame {x y : Plane} (h : x ≠ y) : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero _ (colNe h)

lemma frame_infty {x y : Plane} (h : x ≠ y) : frame h • (∞ : Plane) = x := by
  rw [smul_infty_eq_ite]
  change (if (Moebius.col _ _) 1 0 = 0 then ∞ else (((Moebius.col _ _) 0 0 / (Moebius.col _ _) 1 0 : ℂ) : Plane)) = x
  induction x using OnePoint.rec <;> simp [Moebius.col]

lemma frame_zero {x y : Plane} (h : x ≠ y) : frame h • ((0 : ℂ) : Plane) = y := by
  rw [smul_some_eq_ite]
  change (if (Moebius.col _ _) 1 0 * 0 + (Moebius.col _ _) 1 1 = 0 then ∞ else
    ((((Moebius.col _ _) 0 0 * 0 + (Moebius.col _ _) 0 1) / ((Moebius.col _ _) 1 0 * 0 + (Moebius.col _ _) 1 1) : ℂ) : Plane)) = y
  induction y using OnePoint.rec <;> simp [Moebius.col]

/-- A fractional linear map that fixes `0` and `∞` is `z ↦ k z`. -/
lemma of_fixes {M : GL (Fin 2) ℂ} (hi : M • (∞ : Plane) = ∞) (h0 : M • ((0 : ℂ) : Plane) = (0 : ℂ)) :
    ∃ (k : ℂ) (hk : k ≠ 0), mk M = mk (scaling k hk) := by
  obtain ⟨a, b, c, d, h, rfl⟩ := gl_eta M
  rw [gl_infty] at hi
  have c0 : c = 0 := by by_contra n; rw [ite_eq_right n] at hi; exact coe_ne_infty _ hi
  subst c0
  have d0 : d ≠ 0 := by rintro rfl; simp at h
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  rw [gl_coe, ite_eq_right (by simpa using d0), OnePoint.coe_eq_coe] at h0
  have b0 : b = 0 := by simpa [d0] using h0
  subst b0
  refine ⟨a / d, div_ne_zero a0 d0, (mkEq.mpr ⟨d, d0, ?_⟩).symm⟩
  rw [gl_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaling, GeneralLinearGroup.mkOfDetNeZero]
  field_simp

/-- The matrix of `z ↦ 1 / z`. -/
def recip : GL (Fin 2) ℂ := gl 0 1 1 0 (by simp)

/-- Every fractional linear map is `z ↦ a z + b`, or it is made of two such maps and `1 / z`:
`(a z + b) / (c z + d) = a / c + (b c - a d) / c * 1 / (c z + d)`. -/
lemma factor (M : GL (Fin 2) ℂ) : (∃ a b h, a ≠ 0 ∧ ∀ z : Plane, M • z = gl a b 0 1 h • z) ∨
    ∃ a b h c d k, a ≠ 0 ∧ c ≠ 0 ∧
      ∀ z : Plane, M • z = gl a b 0 1 h • recip • gl c d 0 1 k • z := by
  obtain ⟨a, b, c, d, h, rfl⟩ := gl_eta M
  by_cases c0 : c = 0
  · subst c0
    have d0 : d ≠ 0 := by rintro rfl; simp at h
    have a0 : a ≠ 0 := by rintro rfl; simp at h
    refine .inl ⟨a / d, b / d, by simpa using ⟨a0, d0⟩, div_ne_zero a0 d0, fun z => ?_⟩
    refine ((sameMap _ _).mp (mkEq.mpr ⟨d, d0, ?_⟩) z).symm
    rw [gl_val, gl_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · have k0 : (b * c - a * d) / c ≠ 0 := div_ne_zero (fun e => h (by linear_combination -e)) c0
    refine .inr ⟨(b * c - a * d) / c, a / c, by simpa using k0, c, d, by simpa using c0, k0, c0,
      fun z => ?_⟩
    simp only [← mul_smul]
    congr 1
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, recip, gl_val, gl_val, gl_val, gl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    ring

/-- If the classes are conjugate, the maps are conjugate by a fractional linear map `H`. -/
lemma conj_maps {M N : GL (Fin 2) ℂ} (h : IsConj (mk M) (mk N)) :
    ∃ H : GL (Fin 2) ℂ, ∀ z : Plane, H • M • z = N • H • z := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain ⟨H, rfl⟩ := mk_surjective g
  rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul] at hg
  exact ⟨H, fun z => by rw [← mul_smul, ← mul_smul]; exact (sameMap _ _).mp hg z⟩

end Arche.Lessons.Next.N10Circles.SharedD
end
