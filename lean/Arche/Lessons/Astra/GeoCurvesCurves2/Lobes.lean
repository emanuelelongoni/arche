import Arche.Lessons.Astra.GeoCurvesCurves2.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Lobes
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves2.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side

variable {z w : ℂ} {t : ℝ}

def H (x : ℝ) : ℝ := x * √(1 - x^2)
lemma cH : Continuous H := by unfold H; fun_prop

lemma unit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
lemma positive {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < H x :=
  mul_pos hx.1 (Real.sqrt_pos.mpr (unit hx))

lemma bounds (h : F z < 0) : z.re ≠ 0 ∧ z.re ^ 2 < 1 ∧ z.im ^ 2 < 1 := by
  have e := sub_neg.mp h
  have pos := (sq_nonneg _).trans_lt e
  have lt := sub_pos.mp (pos_of_mul_pos_right pos (sq_nonneg _))
  refine ⟨fun hz => by simp [hz] at pos, lt, ?_⟩
  nlinarith [sq_nonneg (z.re ^ 2)]

lemma right : z ∈ R ↔ z.re ∈ Ioo (0:ℝ) 1 ∧ z.im ∈ Ioo (-H z.re) (H z.re) := by
  have eq (h : z.re ∈ Ioo (0:ℝ) 1) : F z < 0 ↔ z.im ∈ Ioo (-H z.re) (H z.re) := by
    have e : H z.re ^ 2 = z.re ^ 2 * (1-z.re ^ 2) := by
      rw [H, mul_pow, Real.sq_sqrt (unit h).le]
    rw [F, sub_neg, ← e, sq_lt_sq, abs_of_pos (positive h), abs_lt]
    rfl
  constructor
  · intro h
    have u : z.re ∈ Ioo (0:ℝ) 1 := ⟨h.1,by nlinarith [(bounds h.2).2.1]⟩
    exact ⟨u,(eq u).mp h.2⟩
  · rintro ⟨u,e⟩
    exact ⟨u.1,(eq u).mpr e⟩

lemma neg_right : -z ∈ R ↔ z ∈ L := by simp [R,L]
lemma neg_left : -z ∈ L ↔ z ∈ R := by simp [R,L]

lemma rightConnected : IsPreconnected R := by
  let f (p : ℝ × ℝ) : ℂ := p.1 + (p.2 * H p.1 : ℝ) * I
  have eq : R = f '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
    ext z
    rw [right]
    constructor
    · rintro ⟨h,k⟩
      have p := positive h
      refine ⟨(z.re,z.im/H z.re),⟨h,?_,?_⟩,?_⟩
      · exact (lt_div_iff₀ p).mpr (by simpa using k.1)
      · exact (div_lt_iff₀ p).mpr (by simpa using k.2)
      · apply Complex.ext <;> simp [f,div_mul_cancel₀ _ p.ne']
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      change x ∈ Ioo (0:ℝ) 1 at hx
      change y ∈ Ioo (-1:ℝ) 1 at hy
      have h := positive hx
      have l := mul_lt_mul_of_pos_right hy.1 h
      have r := mul_lt_mul_of_pos_right hy.2 h
      simpa [f] using (show x ∈ Ioo (0:ℝ) 1 ∧ y * H x ∈ Ioo (-H x) (H x)
        from ⟨hx, by simpa using l, by simpa using r⟩)
  rw [eq]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f
    (by unfold f H; fun_prop)

lemma leftConnected : IsPreconnected L := by
  have eq : L = (fun z : ℂ => -z) '' R := by
    ext z; constructor
    · intro hz
      exact ⟨-z,neg_right.mpr hz,neg_neg z⟩
    · rintro ⟨u,hu,rfl⟩
      exact neg_left.mpr hu
  rw [eq]
  exact rightConnected.image _ (by fun_prop)

lemma openR : IsOpen R :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter (isOpen_lt cF (continuous_const (y := (0:ℝ))))
lemma openL : IsOpen L :=
  (isOpen_lt continuous_re (continuous_const (y := (0:ℝ)))).inter (isOpen_lt cF (continuous_const (y := (0:ℝ))))
lemma separate : Disjoint R L :=
  disjoint_left.mpr fun _ hr hl => hr.1.not_ge hl.1.le

lemma negative : z ∈ R ∪ L ↔ F z < 0 := by
  constructor
  · rintro (h|h) <;> exact h.2
  · intro h
    rcases (bounds h).1.lt_or_gt with neg|pos
    · exact .inr ⟨neg,h⟩
    · exact .inl ⟨pos,h⟩

lemma bounded : Bornology.IsBounded (R ∪ L) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun z hz => ?_⟩
  obtain ⟨_,x,y⟩ := bounds (negative.mp hz)
  have := Complex.sq_norm z
  rw [normSq_apply] at this
  nlinarith
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Lobes

