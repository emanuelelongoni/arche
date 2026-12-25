import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `x.ana.linearise.lengths.solution`. The derivative is Mathlib's `HasFDerivAt`.
-/

namespace Arche.Lessons.First.W5Linearise.Lengths

open Filter Topology Set
open scoped RealInnerProductSpace

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along a line (`ana.linearise.first-properties` (c)): the difference quotients in
the direction `v` tend to `D v`. -/
theorem quotients {f : V → ℝ} {D : V →L[ℝ] ℝ} {a : V} (h : HasFDerivAt f D a) (v : V) :
    Tendsto (fun t : ℝ => (f (a + t • v) - f a) / t) (𝓝[≠] 0) (𝓝 (D v)) := by
  have h₁ := (hasDerivAt_iff_tendsto_slope_zero.1 (h.hasLineDerivAt v))
  refine h₁.congr fun t => ?_
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_eq_div]

/-- If the quotients in the direction `v` are `p` for small `t > 0` and `q ≠ p` for small `t < 0`,
there is no derivative. -/
theorem no_derivative {f : V → ℝ} {a : V} (v : V) {p q : ℝ} (hpq : p ≠ q)
    (hr : ∀ᶠ t : ℝ in 𝓝[>] 0, (f (a + t • v) - f a) / t = p)
    (hl : ∀ᶠ t : ℝ in 𝓝[<] 0, (f (a + t • v) - f a) / t = q) : ¬ DifferentiableAt ℝ f a := by
  rintro ⟨D, hD⟩
  have h := quotients hD v
  have h₁ : D v = p := tendsto_nhds_unique
    ((h.mono_left (nhdsWithin_mono (s := Ioi 0) _ fun t ht => ne_of_gt ht)).congr' hr) tendsto_const_nhds
  have h₂ : D v = q := tendsto_nhds_unique
    ((h.mono_left (nhdsWithin_mono (s := Iio 0) _ fun t ht => ne_of_lt ht)).congr' hl) tendsto_const_nhds
  exact hpq (h₁.symm.trans h₂)

/-- Part (a): the norm has no derivative at `0`. -/
theorem part_a [Nontrivial V] : ¬ DifferentiableAt ℝ (fun x : V => ‖x‖) 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine no_derivative v (p := ‖v‖) (q := -‖v‖) (by linarith) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_neg ht]
    have := ht.ne
    field_simp

end

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Part (b), first step: the inner product is a bounded bilinear map, so `x ↦ ⟨x, x⟩` has the
derivative `h ↦ 2⟨a, h⟩`. -/
theorem square (a : V) : HasFDerivAt (fun x : V => ⟪x, x⟫) ((2 : ℝ) • innerSL ℝ a) a := by
  have hB : IsBoundedBilinearMap ℝ fun p : V × V => ⟪p.1, p.2⟫ := isBoundedBilinearMap_inner
  have hpair : HasFDerivAt (fun x : V => (x, x))
      ((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_id a)
  have h := HasFDerivAt.comp (g := fun p : V × V => ⟪p.1, p.2⟫) (f := fun x : V => (x, x)) a
    (hB.hasFDerivAt (a, a)) hpair
  refine h.congr_fderiv ?_
  ext h
  simp [real_inner_comm a h, two_mul]

/-- Part (b): at `a ≠ 0` the length has the derivative `h ↦ ⟨a, h⟩ / |a|`. -/
theorem part_b {a : V} (ha : a ≠ 0) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun x : V => √⟪x, x⟫) D a ∧ ∀ h, D h = ⟪a, h⟫ / √⟪a, a⟫ := by
  have hs : ⟪a, a⟫ ≠ 0 := inner_self_ne_zero.2 ha
  -- the chain rule with the derivative `1 / (2 √s)` of the square root
  refine ⟨_, HasDerivAt.comp_hasFDerivAt (h₂ := Real.sqrt) (f := fun x : V => ⟪x, x⟫) a
    (Real.hasDerivAt_sqrt hs) (square a), fun h => ?_⟩
  have h0 : √⟪a, a⟫ ≠ 0 := (Real.sqrt_pos.2 (real_inner_self_pos.2 ha)).ne'
  change 1 / (2 * √⟪a, a⟫) * (2 * ⟪a, h⟫) = ⟪a, h⟫ / √⟪a, a⟫
  field_simp

end

/-- The largest entry `max (|x|, |y|)`. -/
noncomputable def largest (p : ℝ × ℝ) : ℝ := max |p.1| |p.2|

theorem largest_eq_norm : largest = fun p : ℝ × ℝ => ‖p‖ := rfl

/-- Part (c), the first region: where `|y| < |x|` the derivative is `(h, k) ↦ ± h`. -/
theorem first_region {x y : ℝ} (h : |y| < |x|) :
    HasFDerivAt largest ((SignType.sign x : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
  have hx : x ≠ 0 := abs_pos.1 ((abs_nonneg y).trans_lt h)
  -- near `(x, y)` the function is `|x|`
  have hopen : IsOpen {p : ℝ × ℝ | |p.2| < |p.1|} :=
    isOpen_lt continuous_snd.abs continuous_fst.abs
  have hnear : largest =ᶠ[𝓝 (x, y)] fun p => |p.1| := by
    filter_upwards [hopen.mem_nhds h] with p hp
    exact max_eq_left (le_of_lt hp)
  have habs : HasFDerivAt (fun p : ℝ × ℝ => |p.1|)
      ((SignType.sign x : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    HasDerivAt.comp_hasFDerivAt (x, y) (hasDerivAt_abs hx) hasFDerivAt_fst
  exact habs.congr_of_eventuallyEq hnear

/-- Part (c), the second region: where `|x| < |y|` the derivative is `(h, k) ↦ ± k`. -/
theorem second_region {x y : ℝ} (h : |x| < |y|) :
    HasFDerivAt largest ((SignType.sign y : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hy : y ≠ 0 := abs_pos.1 ((abs_nonneg x).trans_lt h)
  have hopen : IsOpen {p : ℝ × ℝ | |p.1| < |p.2|} :=
    isOpen_lt continuous_fst.abs continuous_snd.abs
  have hnear : largest =ᶠ[𝓝 (x, y)] fun p => |p.2| := by
    filter_upwards [hopen.mem_nhds h] with p hp
    exact max_eq_right (le_of_lt hp)
  have habs : HasFDerivAt (fun p : ℝ × ℝ => |p.2|)
      ((SignType.sign y : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    HasDerivAt.comp_hasFDerivAt (x, y) (hasDerivAt_abs hy) hasFDerivAt_snd
  exact habs.congr_of_eventuallyEq hnear

/-- A step of `t` in the direction of the sign `σ` of `x` changes `|x|` by `t`, if `-|x| < t`. -/
theorem abs_step {x σ t : ℝ} (hσ : σ = 1 ∧ 0 < x ∨ σ = -1 ∧ x < 0) (ht : -|x| < t) :
    |x + t * σ| = |x| + t := by
  rcases hσ with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · rw [abs_of_pos hx] at ht ⊢
    rw [abs_of_pos (by linarith)]
    ring
  · rw [abs_of_neg hx] at ht ⊢
    rw [abs_of_neg (by linarith)]
    ring

/-- Part (c), the diagonals: where `|x| = |y|` there is no derivative. -/
theorem diagonals {x y : ℝ} (h : |x| = |y|) : ¬ DifferentiableAt ℝ largest (x, y) := by
  by_cases hx : x = 0
  · -- the point `0`, by part (a)
    subst hx
    have hy : y = 0 := by rw [abs_zero] at h; exact abs_eq_zero.1 h.symm
    subst hy
    exact part_a (V := ℝ × ℝ)
  · have hpos : 0 < |x| := abs_pos.2 hx
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 ∧ 0 < x ∨ σ = -1 ∧ x < 0 := by
      rcases lt_or_gt_of_ne hx with h' | h'
      · exact ⟨-1, Or.inr ⟨rfl, h'⟩⟩
      · exact ⟨1, Or.inl ⟨rfl, h'⟩⟩
    have hbase : largest (x, y) = |x| := by simp [largest, h]
    have hval : ∀ t : ℝ, -|x| < t →
        largest ((x, y) + t • ((σ, 0) : ℝ × ℝ)) = max (|x| + t) |x| := by
      intro t ht
      simp only [largest, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      rw [abs_step hσ ht, ← h]
    refine no_derivative ((σ, 0) : ℝ × ℝ) (p := 1) (q := 0) one_ne_zero ?_ ?_
    · -- for `t > 0` the norm grows to `|x| + t`
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hval t (by linarith), hbase, max_eq_left (by linarith), add_sub_cancel_left,
        div_self ht.ne']
    · -- for small `t < 0` it stays `|x|`
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.2 hpos))] with t (ht : t < 0) ht'
      rw [hval t ht', hbase, max_eq_right (by linarith), sub_self, zero_div]

/-- Part (c): the largest entry is differentiable exactly at the points with `|x| ≠ |y|`. -/
theorem part_c (x y : ℝ) : DifferentiableAt ℝ largest (x, y) ↔ |x| ≠ |y| := by
  constructor
  · exact fun hd h => diagonals h hd
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · exact (second_region h).differentiableAt
    · exact (first_region h).differentiableAt

/-- `x.ana.linearise.lengths.solution`. All three parts, with the derivatives. -/
theorem lengths :
    -- (a)
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V],
      ¬ DifferentiableAt ℝ (fun x : V => ‖x‖) 0) ∧
    -- (b)
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : V), a ≠ 0 →
      ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun x : V => √⟪x, x⟫) D a ∧ ∀ h, D h = ⟪a, h⟫ / √⟪a, a⟫) ∧
    -- (c)
    (∀ x y : ℝ, DifferentiableAt ℝ (fun p : ℝ × ℝ => max |p.1| |p.2|) (x, y) ↔ |x| ≠ |y|) :=
  ⟨fun _ _ _ _ => part_a, fun _ _ _ _ ha => part_b ha, part_c⟩

end Arche.Lessons.First.W5Linearise.Lengths
