import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.bases.maps.any-values`, the problem
"Squares that do not fit".

The reading adds up over a grid. Here the grid is replaced by an integral. Only finitely many
numbers occur as coordinates of corners. A polynomial `P` takes the same values as `f` at these
numbers. So the integral of `P'(x) P'(y)` over a rectangle with such corners is
`f(width) f(height)`, and integrals add up when a rectangle is cut.
-/

open MeasureTheory Set

/-- The closed rectangle with lower left corner `(x, y)`, width `w` and height `h`, and with sides
parallel to the axes. A square with side `s` is `rect x y s s`. -/
def rect (x y w h : ℝ) : Set (ℝ × ℝ) := Icc x (x + w) ×ˢ Icc y (y + h)

/-- `IsCut R x y w h`: the closed rectangles `rect (x i) (y i) (w i) (h i)` have pairwise disjoint
interiors, and their union is `R`. -/
def IsCut {ι : Type*} (R : Set (ℝ × ℝ)) (x y w h : ι → ℝ) : Prop :=
  (∀ i j, i ≠ j →
    Disjoint (interior (rect (x i) (y i) (w i) (h i)))
      (interior (rect (x j) (y j) (w j) (h j)))) ∧
  ⋃ i, rect (x i) (y i) (w i) (h i) = R

/-- There is a map that respects sums, with the value 1 at 1 and any chosen value at √2. -/
theorem exists_additive (c : ℝ) :
    ∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧ f 1 = 1 ∧ f (√2) = c := by
  have hli : LinearIndependent ℚ ![(1 : ℝ), √2] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro r hr
    refine irrational_sqrt_two ⟨r, ?_⟩
    rw [← hr, Rat.smul_def, mul_one]
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr ℚ ![(1 : ℝ), c])
  have key : ∀ i, g (![(1 : ℝ), √2] i) = ![(1 : ℝ), c] i := fun i => by
    have h := LinearMap.congr_fun hg (Module.Basis.span hli i)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at h
    exact h
  exact ⟨g, map_add g, key 0, key 1⟩

/-- For finitely many numbers there is a polynomial with the same values as `f` at them. -/
theorem exists_polynomial (f : ℝ → ℝ) (S : Finset ℝ) :
    ∃ P : Polynomial ℝ, ∀ s ∈ S, P.eval s = f s :=
  ⟨Lagrange.interpolate S id f, fun _ hs =>
    Lagrange.eval_interpolate_at_node (v := id) f (injOn_id _) hs⟩

/-- The integral of `P'(x) P'(y)` over a rectangle. -/
theorem integral_rect (P : Polynomial ℝ) (x y w h : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∫ z in rect x y w h, P.derivative.eval z.1 * P.derivative.eval z.2 =
      (P.eval (x + w) - P.eval x) * (P.eval (y + h) - P.eval y) := by
  have one : ∀ a l : ℝ, 0 ≤ l →
      ∫ t in Icc a (a + l), P.derivative.eval t = P.eval (a + l) - P.eval a := by
    intro a l hl
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => P.hasDerivAt t)
      ((Polynomial.continuous _).intervalIntegrable _ _)
  rw [rect, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun t => P.derivative.eval t) (fun t => P.derivative.eval t), one x w hw, one y h hh]

/-- The number `f(width) f(height)` adds up over every cut of a rectangle into finitely many
rectangles. -/
theorem sum_cut {ι : Type*} [Fintype ι] {f : ℝ → ℝ} (hf : ∀ x y, f (x + y) = f x + f y)
    {p q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y w h : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ i, 0 ≤ h i) (hc : IsCut (rect p q a b) x y w h) :
    f a * f b = ∑ i, f (w i) * f (h i) := by
  classical
  obtain ⟨hd, hu⟩ := hc
  -- the coordinates of all corners
  let S : Finset ℝ := {p, p + a, q, q + b} ∪
    Finset.univ.biUnion fun i => {x i, x i + w i, y i, y i + h i}
  obtain ⟨P, hP⟩ := exists_polynomial f S
  have hS : ∀ i, ∀ t ∈ ({x i, x i + w i, y i, y i + h i} : Finset ℝ), P.eval t = f t :=
    fun i t ht => hP t (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ht⟩))
  have hS' : ∀ t ∈ ({p, p + a, q, q + b} : Finset ℝ), P.eval t = f t :=
    fun t ht => hP t (Finset.mem_union_left _ ht)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- the boundary of a rectangle has area 0
  have hint : ∀ i, interior (rect (x i) (y i) (w i) (h i)) =ᵐ[volume]
      rect (x i) (y i) (w i) (h i) := fun i =>
    interior_ae_eq_of_null_frontier
      (((convex_Icc _ _).prod (convex_Icc _ _)).addHaar_frontier volume)
  have hae : Pairwise (Function.onFun (AEDisjoint (volume : Measure (ℝ × ℝ)))
      fun i => rect (x i) (y i) (w i) (h i)) := fun i j hij =>
    (hd i j hij).aedisjoint.congr (hint i).symm (hint j).symm
  have hcont : Continuous fun z : ℝ × ℝ => P.derivative.eval z.1 * P.derivative.eval z.2 :=
    ((Polynomial.continuous _).comp continuous_fst).mul
      ((Polynomial.continuous _).comp continuous_snd)
  have hsum := integral_iUnion_ae (μ := (volume : Measure (ℝ × ℝ)))
    (s := fun i => rect (x i) (y i) (w i) (h i))
    (f := fun z : ℝ × ℝ => P.derivative.eval z.1 * P.derivative.eval z.2)
    (fun i => (measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet (rect (x i) (y i) (w i) (h i))).nullMeasurableSet) hae
    (by
      rw [hu]
      exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  rw [hu, tsum_fintype, integral_rect P p q a b ha hb,
    hS' p (by simp), hS' (p + a) (by simp), hS' q (by simp), hS' (q + b) (by simp),
    hf, hf, add_sub_cancel_left, add_sub_cancel_left] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_rect P _ _ _ _ (hw i) (hh i), hS i (x i) (by simp), hS i (x i + w i) (by simp),
    hS i (y i) (by simp), hS i (y i + h i) (by simp), hf, hf, add_sub_cancel_left,
    add_sub_cancel_left]

/-- The claim `m7`. -/
theorem certificate :
    -- there is a map that respects sums with `f(1) = 1` and `f(√2) = -1`
    (∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧ f 1 = 1 ∧ f (√2) = -1) ∧
    -- cutting by lines that go all the way through
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → ∀ (k l : ℕ) (a : Fin k → ℝ) (b : Fin l → ℝ),
      f (∑ i, a i) * f (∑ j, b j) = ∑ i, ∑ j, f (a i) * f (b j)) ∧
    -- cutting a rectangle into finitely many rectangles in any way
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → ∀ (n : ℕ) (p q a b : ℝ) (x y w h : Fin n → ℝ),
      0 < a → 0 < b → (∀ i, 0 < w i) → (∀ i, 0 < h i) → IsCut (rect p q a b) x y w h →
      f a * f b = ∑ i, f (w i) * f (h i)) ∧
    -- a rectangle with the sides 1 and √2, anywhere in the plane, is not cut into finitely many
    -- squares
    (∀ p q : ℝ, ¬ ∃ (n : ℕ) (x y s : Fin n → ℝ),
      (∀ i, 0 < s i) ∧ IsCut (rect p q 1 (√2)) x y s s) := by
  refine ⟨exists_additive (-1), fun f hf k l a b => ?_,
    fun f hf n p q a b x y w h ha hb hw hh hc =>
      sum_cut hf ha.le hb.le (fun i => (hw i).le) (fun i => (hh i).le) hc, ?_⟩
  · have hs : ∀ (m : ℕ) (c : Fin m → ℝ), f (∑ i, c i) = ∑ i, f (c i) :=
      fun m c => map_sum (AddMonoidHom.mk' f hf) c Finset.univ
    rw [hs, hs, Finset.sum_mul_sum]
  · rintro p q ⟨n, x, y, s, hs, hc⟩
    obtain ⟨f, hf, h1, h2⟩ := exists_additive (-1)
    have h := sum_cut hf zero_le_one (Real.sqrt_nonneg 2) (fun i => (hs i).le)
      (fun i => (hs i).le) hc
    rw [h1, h2] at h
    have h0 : 0 ≤ ∑ i, f (s i) * f (s i) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith

end Arche.Developments.AnyValues.Claim7
