import Arche.Lessons.Next.N10Shapes.Obtuse
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Three points on a circle at random

Certificate for `x.geo.shapes.circle-points.solution`. The circle is the unit circle of `ℂ`. The
uniform law is the rotation invariant probability measure.
-/

namespace Arche.Lessons.Next.N10Shapes.CirclePoints

open MeasureTheory ProbabilityTheory EuclideanGeometry Set
open Arche.Lessons.Next.N10Shapes.Obtuse (ObtuseAt inner_eq cross_zero_of_collinear graph_null)
open scoped Real ENNReal ComplexConjugate

/-- Twice the signed area of the triangle `0, a, b`. -/
def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- `0` is inside the triangle `a, b, c`. -/
def Inside (a b c : ℂ) : Prop :=
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧ (u * a + v * b + w * c : ℂ) = 0

/-- The three angles are acute. -/
def Acute (a b c : ℂ) : Prop := ∠ b a c < π / 2 ∧ ∠ c b a < π / 2 ∧ ∠ a c b < π / 2

lemma unit_eq {a : ℂ} (ha : ‖a‖ = 1) : a.re ^ 2 + a.im ^ 2 = 1 := by
  have h := Complex.sq_norm a
  rw [ha, Complex.normSq_apply] at h
  linarith

lemma cr_ne {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h1 : a ≠ b) (h2 : a ≠ -b) : cr a b ≠ 0 := by
  intro h
  have ha := unit_eq ha
  have hb := unit_eq hb
  rw [cr] at h
  have h3 : (a.re * b.re + a.im * b.im - 1) * (a.re * b.re + a.im * b.im + 1) = 0 := by
    linear_combination (b.re ^ 2 + b.im ^ 2) * ha + hb - (a.re * b.im - a.im * b.re) * h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · apply h1
    have h5 : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = 0 := by linear_combination ha + hb - 2 * h4
    apply Complex.ext <;> nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
  · apply h2
    have h5 : (a.re + b.re) ^ 2 + (a.im + b.im) ^ 2 = 0 := by linear_combination ha + hb + 2 * h4
    apply Complex.ext <;> simp <;>
      nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]

/-- Three different points of the circle are not on one line. -/
lemma area_ne {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h1 : a ≠ b) (h2 : b ≠ c)
    (h3 : c ≠ a) : cr b c + cr c a + cr a b ≠ 0 := by
  intro h
  have u : ∀ {z : ℂ}, ‖z‖ = 1 → z * conj z = 1 := fun hz => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have e : ∀ x y : ℂ, (cr x y : ℂ) * (2 * Complex.I) = conj x * y - x * conj y := by
    intro x y
    apply Complex.ext
    · simp [cr]
    · simp [cr]; ring
  have h4 : ((cr b c + cr c a + cr a b : ℝ) : ℂ) * (2 * Complex.I) * (a * b * c) =
      -((a - b) * (b - c) * (c - a)) := by
    push_cast
    linear_combination (a * b * c) * (e b c + e c a + e a b) + (b ^ 2 * c - c ^ 2 * b) * u ha + (c ^ 2 * a - a ^ 2 * c) * u hb +
      (a ^ 2 * b - b ^ 2 * a) * u hc
  rw [h] at h4
  simp [sub_eq_zero, h1, h2, h3] at h4

/-! ### Step 1 -/

lemma lt_iff (a b c : ℂ) : ∠ b a c < π / 2 ↔ 0 < inner ℝ (b - a) (c - a) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  rw [← not_le, ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle, not_le]

/-- With the midpoint `m = (b + c) / 2`, the inner product at `a` is `2 ⟨m, m - a⟩`, and `0` divides
the segment from the line `bc` to `a` as the weight `u` says. -/
lemma weight {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {u v w : ℝ}
    (hs : u + v + w = 1) (h0 : (u * a + v * b + w * c : ℂ) = 0) :
    inner ℝ (b - a) (c - a) = 2 * (((b.re + c.re) / 2) * ((b.re + c.re) / 2 - a.re) +
      ((b.im + c.im) / 2) * ((b.im + c.im) / 2 - a.im)) ∧
    u * inner ℝ (b - a) (c - a) = 2 * (((b.re + c.re) / 2) ^ 2 + ((b.im + c.im) / 2) ^ 2) := by
  have ha := unit_eq ha
  have hb := unit_eq hb
  have hc := unit_eq hc
  have e1 : u * a.re + v * b.re + w * c.re = 0 := by simpa using congrArg Complex.re h0
  have e2 : u * a.im + v * b.im + w * c.im = 0 := by simpa using congrArg Complex.im h0
  have h : inner ℝ (b - a) (c - a) = 2 * (((b.re + c.re) / 2) * ((b.re + c.re) / 2 - a.re) +
      ((b.im + c.im) / 2) * ((b.im + c.im) / 2 - a.im)) := by
    rw [inner_eq]; linear_combination ha - hb / 2 - hc / 2
  refine ⟨h, ?_⟩
  rw [h]
  -- `b` and `c` are on the line `⟨m, m - p⟩ = 0`
  have hB : ((b.re + c.re) / 2) * ((b.re + c.re) / 2 - b.re) +
      ((b.im + c.im) / 2) * ((b.im + c.im) / 2 - b.im) = 0 := by linear_combination hc / 4 - hb / 4
  have hC : ((b.re + c.re) / 2) * ((b.re + c.re) / 2 - c.re) +
      ((b.im + c.im) / 2) * ((b.im + c.im) / 2 - c.im) = 0 := by linear_combination hb / 4 - hc / 4
  linear_combination -2 * v * hB - 2 * w * hC + 2 * (((b.re + c.re) / 2) ^ 2 +
    ((b.im + c.im) / 2) ^ 2) * hs - (b.re + c.re) * e1 - (b.im + c.im) * e2

/-- The angle at `a` is acute if and only if `u > 0`. -/
lemma acute_at {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h1 : a ≠ b) (h3 : c ≠ a)
    {u v w : ℝ} (hs : u + v + w = 1) (h0 : (u * a + v * b + w * c : ℂ) = 0) :
    ∠ b a c < π / 2 ↔ 0 < u := by
  obtain ⟨k1, k2⟩ := weight ha hb hc hs h0
  rw [lt_iff]
  by_cases hm : b.re + c.re = 0 ∧ b.im + c.im = 0
  · -- `0` is the midpoint of `bc`: the angle is right and `u = 0`
    have hK : inner ℝ (b - a) (c - a) = 0 := by rw [k1, hm.1, hm.2]; ring
    have hcb : c = -b := by
      apply Complex.ext <;> simp <;> linarith [hm.1, hm.2]
    have hu : u * cr a b = 0 := by
      have e1 : u * a.re + v * b.re + w * c.re = 0 := by simpa using congrArg Complex.re h0
      have e2 : u * a.im + v * b.im + w * c.im = 0 := by simpa using congrArg Complex.im h0
      rw [hcb, Complex.neg_re] at e1
      rw [hcb, Complex.neg_im] at e2
      rw [cr]; linear_combination b.im * e1 - b.re * e2
    have h4 : cr a b ≠ 0 := cr_ne ha hb h1 fun h => h3 (by rw [hcb, h])
    have h5 : u = 0 := (mul_eq_zero.1 hu).resolve_right h4
    rw [hK, h5]
  · have h4 : 0 < u * inner ℝ (b - a) (c - a) := by
      rw [k2]
      rcases not_and_or.1 hm with h | h <;> positivity
    exact (pos_iff_pos_of_mul_pos h4).symm

/-- Step 1. A triangle with corners on the unit circle has three acute angles if and only if `0` is
inside. -/
lemma step1 {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h1 : a ≠ b) (h2 : b ≠ c)
    (h3 : c ≠ a) : Acute a b c ↔ Inside a b c := by
  have key : ∀ {u v w : ℝ}, u + v + w = 1 → (u * a + v * b + w * c : ℂ) = 0 →
      (Acute a b c ↔ 0 < u ∧ 0 < v ∧ 0 < w) := by
    intro u v w hs h0
    rw [Acute, acute_at ha hb hc h1 h3 hs h0,
      acute_at hb hc ha h2 h1 (u := v) (v := w) (w := u) (by linarith) (by linear_combination h0),
      acute_at hc ha hb h3 h2 (u := w) (v := u) (w := v) (by linarith) (by linear_combination h0)]
  constructor
  · intro h
    have hΔ := area_ne ha hb hc h1 h2 h3
    set Δ := cr b c + cr c a + cr a b with hd
    have hs : cr b c / Δ + cr c a / Δ + cr a b / Δ = 1 := by
      rw [← add_div, ← add_div, ← hd, div_self hΔ]
    have h0 : ((cr b c / Δ : ℝ) * a + (cr c a / Δ : ℝ) * b + (cr a b / Δ : ℝ) * c : ℂ) = 0 := by
      apply Complex.ext <;> simp [cr] <;> ring
    obtain ⟨p, q, r⟩ := (key hs h0).1 h
    exact ⟨_, _, _, p, q, r, hs, h0⟩
  · rintro ⟨u, v, w, p, q, r, hs, h0⟩
    exact (key hs h0).2 ⟨p, q, r⟩

/-! ### Step 2 -/

/-- The sign that belongs to a toss. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma sg_pos {b : Bool} {u : ℝ} (hu : u ≠ 0) : 0 < sg b * u ↔ b = decide (0 < u) := by
  rcases lt_or_gt_of_ne hu with h | h <;> cases b <;> simp [sg, h, h.le]

lemma sg_neg {b : Bool} {u : ℝ} (hu : u ≠ 0) : sg b * u < 0 ↔ b = !decide (0 < u) := by
  rcases lt_or_gt_of_ne hu with h | h <;> cases b <;> simp [sg, h, h.le]

/-- `0` is inside the triangle `ε₁ a, ε₂ b, ε₃ c` exactly if `ε₁ u, ε₂ v, ε₃ w` have one sign. -/
lemma inside_iff {a b c : ℂ} (h1 : cr a b ≠ 0) {e f g : ℝ}
    (he : e * e = 1) (hf : f * f = 1) (hg : g * g = 1) :
    Inside (e * a) (f * b) (g * c) ↔
      (0 < e * cr b c ∧ 0 < f * cr c a ∧ 0 < g * cr a b) ∨
        (e * cr b c < 0 ∧ f * cr c a < 0 ∧ g * cr a b < 0) := by
  -- the relation between the three vectors
  have rel : ∀ t : ℝ, ((e * cr b c / t : ℝ) * (e * a) + (f * cr c a / t : ℝ) * (f * b) +
      (g * cr a b / t : ℝ) * (g * c) : ℂ) = 0 := by
    intro t
    have h : ((e * cr b c / t : ℝ) * (e * a) + (f * cr c a / t : ℝ) * (f * b) +
        (g * cr a b / t : ℝ) * (g * c) : ℂ) =
        ((e * e : ℝ) * cr b c * a + (f * f : ℝ) * cr c a * b + (g * g : ℝ) * cr a b * c) / t := by
      push_cast; ring
    rw [h, he, hf, hg]
    have h' : ((1 : ℝ) * cr b c * a + (1 : ℝ) * cr c a * b + (1 : ℝ) * cr a b * c : ℂ) = 0 := by
      apply Complex.ext <;> simp [cr] <;> ring
    rw [h', zero_div]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, -, h0⟩
    have e1 : u * (e * a.re) + v * (f * b.re) + w * (g * c.re) = 0 := by
      simpa using congrArg Complex.re h0
    have e2 : u * (e * a.im) + v * (f * b.im) + w * (g * c.im) = 0 := by
      simpa using congrArg Complex.im h0
    -- the relation is unique up to a common factor
    have r1 : v * f * cr a b = w * g * cr c a := by
      rw [cr, cr]; linear_combination a.re * e2 - a.im * e1
    have r2 : u * e * cr a b = w * g * cr b c := by
      rw [cr, cr]; linear_combination b.im * e1 - b.re * e2
    set k := w * g / cr a b with hk
    have k3 : w * g = k * cr a b := by rw [hk, div_mul_cancel₀ _ h1]
    have k1 : u * e = k * cr b c := by
      apply mul_right_cancel₀ h1; rw [r2, k3]; ring
    have k2 : v * f = k * cr c a := by
      apply mul_right_cancel₀ h1; rw [r1, k3]; ring
    have p1 : 0 < k * (e * cr b c) := by
      have : k * (e * cr b c) = u := by linear_combination -e * k1 + u * he
      rwa [this]
    have p2 : 0 < k * (f * cr c a) := by
      have : k * (f * cr c a) = v := by linear_combination -f * k2 + v * hf
      rwa [this]
    have p3 : 0 < k * (g * cr a b) := by
      have : k * (g * cr a b) = w := by linear_combination -g * k3 + w * hg
      rwa [this]
    rcases lt_or_ge 0 k with h | h
    · left
      exact ⟨(mul_pos_iff_of_pos_left h).1 p1, (mul_pos_iff_of_pos_left h).1 p2,
        (mul_pos_iff_of_pos_left h).1 p3⟩
    · right
      exact ⟨neg_of_mul_pos_right p1 h, neg_of_mul_pos_right p2 h, neg_of_mul_pos_right p3 h⟩
  · intro h
    have ht : e * cr b c + f * cr c a + g * cr a b ≠ 0 := by
      rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
      · exact (by linarith : 0 < e * cr b c + f * cr c a + g * cr a b).ne'
      · exact (by linarith : e * cr b c + f * cr c a + g * cr a b < 0).ne
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, rel (e * cr b c + f * cr c a + g * cr a b)⟩
    · rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
      · exact div_pos x (by linarith)
      · exact div_pos_of_neg_of_neg x (by linarith)
    · rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
      · exact div_pos y (by linarith)
      · exact div_pos_of_neg_of_neg y (by linarith)
    · rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
      · exact div_pos z (by linarith)
      · exact div_pos_of_neg_of_neg z (by linarith)
    · rw [← add_div, ← add_div, div_self ht]

/-- No two of the points are parallel. -/
def General (a b c : ℂ) : Prop :=
  (a ≠ b ∧ a ≠ -b) ∧ (b ≠ c ∧ b ≠ -c) ∧ (c ≠ a ∧ c ≠ -a)

open Classical in
/-- Step 2. Of the eight triangles with the corners `±a, ±b, ±c` exactly two contain `0`. -/
lemma step2 {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : General a b c) :
    (Finset.univ.filter fun s : Fin 3 → Bool =>
      Inside (sg (s 0) * a) (sg (s 1) * b) (sg (s 2) * c)).card = 2 := by
  have hu := cr_ne hb hc h.2.1.1 h.2.1.2
  have hv := cr_ne hc ha h.2.2.1 h.2.2.2
  have hw := cr_ne ha hb h.1.1 h.1.2
  have e : (Finset.univ.filter fun s : Fin 3 → Bool =>
      Inside (sg (s 0) * a) (sg (s 1) * b) (sg (s 2) * c)) =
      {![decide (0 < cr b c), decide (0 < cr c a), decide (0 < cr a b)],
        ![!decide (0 < cr b c), !decide (0 < cr c a), !decide (0 < cr a b)]} := by
    ext s
    rw [Finset.mem_filter, inside_iff hw (sg_sq _) (sg_sq _) (sg_sq _), sg_pos hu, sg_pos hv,
      sg_pos hw, sg_neg hu, sg_neg hv, sg_neg hw, Finset.mem_insert, Finset.mem_singleton,
      funext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp
  rw [e, Finset.card_pair]
  intro h
  have := congrFun h 0
  simp at this

/-! ### Step 3 -/

/-- The sign as a rotation of the circle, by nothing or by a half turn. -/
noncomputable def half (b : Bool) : Circle := if b then 1 else Circle.exp π

lemma half_mul (b : Bool) (z : Circle) : ((half b * z : Circle) : ℂ) = sg b * z := by
  cases b <;> simp [half, sg]

lemma measurable_acute : MeasurableSet {x : Fin 3 → Circle | Acute (x 0) (x 1) (x 2)} := by
  have hc : ∀ i, Continuous fun x : Fin 3 → Circle => (x i : ℂ) := fun i =>
    continuous_subtypeVal.comp (continuous_apply i)
  have h : ∀ i j k, MeasurableSet {x : Fin 3 → Circle | ∠ (x j : ℂ) (x i) (x k) < π / 2} := by
    intro i j k
    have e : {x : Fin 3 → Circle | ∠ (x j : ℂ) (x i) (x k) < π / 2} =
        {x | 0 < inner ℝ ((x j : ℂ) - x i) ((x k : ℂ) - x i)} := by
      ext x; exact lt_iff _ _ _
    rw [e]
    exact (isOpen_lt continuous_const
      (((hc j).sub (hc i)).inner ((hc k).sub (hc i)))).measurableSet
  exact (h 0 1 2).inter ((h 1 2 0).inter (h 2 0 1))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- One point has the probability `0`: by invariance all points have the same one, and there are
infinitely many. -/
lemma point_null (z : Circle) : μ {z} = 0 := by
  have : Infinite Circle := by
    refine Set.infinite_univ_iff.1 fun hf => ?_
    have h1 : InjOn Circle.exp (Ioo 0 1) := fun s hs t ht h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have hπ := Real.two_le_pi
      have a : (m : ℝ) < 1 := by
        by_contra hc
        push Not at hc
        nlinarith [hs.1, hs.2, ht.1, ht.2]
      have b : (-1 : ℝ) < m := by
        by_contra hc
        push Not at hc
        nlinarith [hs.1, hs.2, ht.1, ht.2]
      have h0 : m = 0 := by
        have a' : m < 1 := by exact_mod_cast a
        have b' : -1 < m := by exact_mod_cast b
        omega
      rw [hm, h0]; simp
    exact (Set.Ioo_infinite (zero_lt_one' ℝ)) (Set.Finite.of_finite_image (hf.subset (subset_univ _)) h1)
  have same : ∀ w, μ {w} = μ {z} := by
    intro w
    have h := measure_preimage_mul μ (z * w⁻¹) {z}
    rw [← h]
    congr 1; ext x
    simp only [mem_singleton_iff, mem_preimage]
    constructor
    · rintro rfl; simp
    · intro h; have := congrArg (fun y => w * z⁻¹ * y) h
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
  by_contra h0
  have h1 := tsum_measure_le_measure_univ (μ := μ) (s := fun w : Circle => {w})
    (fun w => (measurableSet_singleton w).nullMeasurableSet)
    (fun i j hij => (Set.disjoint_singleton.2 hij).aedisjoint)
  simp only [same, ENNReal.tsum_const_eq_top_of_ne_zero h0, measure_univ] at h1
  exact absurd h1 (by simp)

/-- **Certifies `x.geo.shapes.circle-points.solution`.** The points `A 0, A 1, A 2` are independent
and have the uniform law `μ` on the unit circle. -/
theorem circle_points {A : Fin 3 → Ω → Circle} (hind : iIndepFun A P)
    (hlaw : ∀ i, HasLaw (A i) μ P) :
    P {ω | ObtuseAt (A 0 ω) (A 1 ω) (A 2 ω) ∨ ObtuseAt (A 1 ω) (A 2 ω) (A 0 ω) ∨
      ObtuseAt (A 2 ω) (A 0 ω) (A 1 ω)} = 3 / 4 ∧
    P {ω | Acute (A 0 ω) (A 1 ω) (A 2 ω)} = 1 / 4 ∧
    ∀ᵐ ω ∂P, ¬ Collinear ℝ ({(A 0 ω : ℂ), (A 1 ω : ℂ), (A 2 ω : ℂ)} : Set ℂ) ∧
      ∠ (A 1 ω : ℂ) (A 0 ω) (A 2 ω) ≠ π / 2 ∧ ∠ (A 2 ω : ℂ) (A 1 ω) (A 0 ω) ≠ π / 2 ∧
      ∠ (A 0 ω : ℂ) (A 2 ω) (A 1 ω) ≠ π / 2 := by
  classical
  have hA : ∀ i, AEMeasurable (A i) P := fun i => (hlaw i).aemeasurable
  have hv : AEMeasurable (fun ω i => A i ω) P := AEMeasurable.of_eval hA
  have un : ∀ z : Circle, ‖(z : ℂ)‖ = 1 := Circle.norm_coe
  -- with probability `1` no two of the points are parallel
  have npar : ∀ i j, i ≠ j → ∀ᵐ ω ∂P, (A i ω : ℂ) ≠ A j ω ∧ (A i ω : ℂ) ≠ -A j ω := by
    intro i j hij
    have h : ∀ b, P {ω | A i ω = half b * A j ω} = 0 := fun b =>
      graph_null (hA j) (hA i) (hind.indepFun hij.symm)
        (fun x => by rw [(hlaw i).map_eq]; exact point_null x) (measurable_const_mul (half b))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h true),
      measure_eq_zero_iff_ae_notMem.1 (h false)] with ω h1 h2
    refine ⟨fun e => h1 (Circle.ext ?_), fun e => h2 (Circle.ext ?_)⟩
    · rw [half_mul, e]; simp [sg]
    · rw [half_mul, e]; simp [sg]
  have gen : ∀ᵐ ω ∂P, General (A 0 ω) (A 1 ω) (A 2 ω) := by
    filter_upwards [npar 0 1 (by decide), npar 1 2 (by decide), npar 2 0 (by decide)] with ω x y z
    exact ⟨x, y, z⟩
  -- the law of the triple does not change under signs
  have joint : P.map (fun ω i => A i ω) = Measure.pi fun _ : Fin 3 => μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hA).1 hind]
    congr 1; funext i; exact (hlaw i).map_eq
  have signs : ∀ s : Fin 3 → Bool,
      P {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)} =
        P {ω | Acute (A 0 ω) (A 1 ω) (A 2 ω)} := by
    intro s
    have hT : MeasurePreserving (fun (x : Fin 3 → Circle) i => half (s i) * x i)
        (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
      measurePreserving_pi _ _ fun i => measurePreserving_mul_left μ (half (s i))
    have h1 := hT.measure_preimage measurable_acute.nullMeasurableSet
    rw [← joint, Measure.map_apply_of_aemeasurable hv (hT.measurable measurable_acute),
      Measure.map_apply_of_aemeasurable hv measurable_acute] at h1
    rw [show {ω | Acute (A 0 ω) (A 1 ω) (A 2 ω)} =
      (fun ω i => A i ω) ⁻¹' {x : Fin 3 → Circle | Acute (x 0) (x 1) (x 2)} from rfl, ← h1]
    congr 1; ext ω
    simp only [mem_preimage, mem_ofPred_eq, half_mul]
  have meas : ∀ s : Fin 3 → Bool, NullMeasurableSet
      {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)} P := by
    intro s
    have hT : Measurable fun (x : Fin 3 → Circle) i => half (s i) * x i :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_mul _
    have h := hv.nullMeasurable (hT measurable_acute)
    have e : (fun ω i => A i ω) ⁻¹' ((fun (x : Fin 3 → Circle) i => half (s i) * x i) ⁻¹'
        {x | Acute (x 0) (x 1) (x 2)}) =
        {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)} := by
      ext ω; simp only [mem_preimage, mem_ofPred_eq, half_mul]
    rwa [e] at h
  -- two of the eight choices of signs give an acute triangle
  have two : ∀ᵐ ω ∂P, ∑ s : Fin 3 → Bool,
      {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)}.indicator
        (1 : Ω → ℝ≥0∞) ω = 2 := by
    filter_upwards [gen] with ω g
    have h1 : ∀ s : Fin 3 → Bool, Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω) ↔
        Inside (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω) := by
      intro s
      have ne : ∀ {x y : ℂ} (p q : Bool), x ≠ y ∧ x ≠ -y → (sg p * x : ℂ) ≠ sg q * y := by
        intro x y p q h e
        cases p <;> cases q <;> simp [sg] at e
        · exact h.1 e
        · exact h.2 (by rw [← e, neg_neg])
        · exact h.2 e
        · exact h.1 e
      refine step1 ?_ ?_ ?_ (ne _ _ g.1) (ne _ _ g.2.1) (ne _ _ g.2.2) <;>
        · rw [← half_mul]; exact un _
    have h2 := step2 (un (A 0 ω)) (un (A 1 ω)) (un (A 2 ω)) g
    simp only [indicator, mem_ofPred_eq, h1, Pi.one_apply]
    rw [Finset.sum_boole, h2]; simp
  have acute : P {ω | Acute (A 0 ω) (A 1 ω) (A 2 ω)} = 1 / 4 := by
    have h1 : ∑ s : Fin 3 → Bool,
        P {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)} = 2 := by
      have h2 : ∀ s : Fin 3 → Bool,
          P {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)} =
          ∫⁻ ω, {ω | Acute (sg (s 0) * A 0 ω) (sg (s 1) * A 1 ω)
            (sg (s 2) * A 2 ω)}.indicator (1 : Ω → ℝ≥0∞) ω ∂P := fun s =>
        (lintegral_indicator_one₀ (meas s)).symm
      simp only [h2]
      have h3 : ∀ s : Fin 3 → Bool, AEMeasurable ({ω | Acute (sg (s 0) * A 0 ω)
          (sg (s 1) * A 1 ω) (sg (s 2) * A 2 ω)}.indicator (1 : Ω → ℝ≥0∞)) P := fun s =>
        aemeasurable_one.indicator₀ (meas s)
      refine (lintegral_finsetSum' _ fun s _ => h3 s).symm.trans ?_
      rw [lintegral_congr_ae two]
      simp
    simp only [signs, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
    have h3 : (2 : ℝ≥0∞) * (4 * P {ω | Acute (A 0 ω) (A 1 ω) (A 2 ω)}) = 2 * 1 := by
      rw [mul_one, ← mul_assoc]
      refine Eq.trans ?_ h1
      norm_num
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h3
  -- a right angle needs two opposite points
  have right : ∀ {a b c : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → General a b c → ∠ b a c ≠ π / 2 := by
    intro a b c ha hb hc g h
    have hΔ := area_ne ha hb hc g.1.1 g.2.1.1 g.2.2.1
    set Δ := cr b c + cr c a + cr a b with hd
    have hs : cr b c / Δ + cr c a / Δ + cr a b / Δ = 1 := by
      rw [← add_div, ← add_div, ← hd, div_self hΔ]
    have h0 : ((cr b c / Δ : ℝ) * a + (cr c a / Δ : ℝ) * b + (cr a b / Δ : ℝ) * c : ℂ) = 0 := by
      apply Complex.ext <;> simp [cr] <;> ring
    have hK : inner ℝ (b - a) (c - a) = 0 := by
      rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]; exact h
    have k := (weight ha hb hc hs h0).2
    rw [hK] at k
    apply g.2.1.2
    apply Complex.ext <;> simp <;>
      nlinarith [sq_nonneg (b.re + c.re), sq_nonneg (b.im + c.im)]
  have last : ∀ᵐ ω ∂P, ¬ Collinear ℝ ({(A 0 ω : ℂ), (A 1 ω : ℂ), (A 2 ω : ℂ)} : Set ℂ) ∧
      ∠ (A 1 ω : ℂ) (A 0 ω) (A 2 ω) ≠ π / 2 ∧ ∠ (A 2 ω : ℂ) (A 1 ω) (A 0 ω) ≠ π / 2 ∧
      ∠ (A 0 ω : ℂ) (A 2 ω) (A 1 ω) ≠ π / 2 := by
    filter_upwards [gen] with ω g
    refine ⟨fun h => ?_, right (un _) (un _) (un _) g,
      right (un _) (un _) (un _) ⟨g.2.1, g.2.2, g.1⟩,
      right (un _) (un _) (un _) ⟨g.2.2, g.1, g.2.1⟩⟩
    apply area_ne (un (A 0 ω)) (un (A 1 ω)) (un (A 2 ω)) g.1.1 g.2.1.1 g.2.2.1
    have := cross_zero_of_collinear h
    simp only [cr]; linear_combination this
  refine ⟨?_, acute, last⟩
  have h := prob_compl_eq_one_sub₀ (μ := P)
    (s := {ω | Acute (A 0 ω) (A 1 ω) (A 2 ω)}) (hv.nullMeasurable measurable_acute)
  rw [acute] at h
  have h34 : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    rw [ENNReal.div_add_div_same]; norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  rw [← h34, ← h]
  refine measure_congr ?_
  filter_upwards [last] with ω hω
  obtain ⟨n, a0, a1, a2⟩ := hω
  have p1 : ({(A 1 ω : ℂ), (A 2 ω : ℂ), (A 0 ω : ℂ)} : Set ℂ) = {(A 0 ω : ℂ), (A 1 ω : ℂ), (A 2 ω : ℂ)} := by
    ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have p2 : ({(A 2 ω : ℂ), (A 0 ω : ℂ), (A 1 ω : ℂ)} : Set ℂ) = {(A 0 ω : ℂ), (A 1 ω : ℂ), (A 2 ω : ℂ)} := by
    ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  change (ObtuseAt _ _ _ ∨ ObtuseAt _ _ _ ∨ ObtuseAt _ _ _) ↔ ¬ Acute _ _ _
  rw [ObtuseAt, ObtuseAt, ObtuseAt, p1, p2, Acute, not_and_or, not_and_or, not_lt, not_lt, not_lt,
    le_iff_lt_or_eq, le_iff_lt_or_eq, le_iff_lt_or_eq]
  have := a0.symm
  have := a1.symm
  have := a2.symm
  tauto

end Arche.Lessons.Next.N10Shapes.CirclePoints
