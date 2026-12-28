import Arche.Lessons.Next.CxPlane.LoopArea

set_option autoImplicit false

/-!
Certificate for `x.ana.plane.area-as-integral.solution`.

The integral `loop f p q r` round a triangle, its area and the counterclockwise order are those of
the certificate of `ana.plane.loop-area.proof`. The closed triangle is the convex hull of its
corners.
-/

namespace Arche.Lessons.Next.CxPlane.AreaAsIntegral

open Complex ComplexConjugate Metric Set
open Arche.Lessons.ComplexAnalysis Arche.Lessons.ComplexAnalysis.Primitive
open Arche.Lessons.Next.CxPlane.LoopArea

/-- `f` is continuous on `D`, and its integral round every triangle in `D` that is run through
counterclockwise is the area. -/
def Measures (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ContinuousOn f D ∧ ∀ p q r : ℂ, convexHull ℝ {p, q, r} ⊆ D → Counterclockwise p q r →
    loop f p q r = area p q r

/-- A continuous function on a segment gives a continuous function of the time. -/
theorem continuousOn_time {f : ℂ → ℂ} {u v : ℂ} (hf : ContinuousOn f (segment ℝ u v)) :
    ContinuousOn (fun t : ℝ => f (AffineMap.lineMap u v t)) (uIcc 0 1) := by
  have c : Continuous fun t : ℝ => AffineMap.lineMap u v t := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  refine hf.comp c.continuousOn fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [segment_eq_image_lineMap]
  exact mem_image_of_mem _ ht

/-- Adding a multiple of the conjugate adds a multiple of `S` to the integral. -/
theorem loop_add_conj {f : ℂ → ℂ} {p q r : ℂ} (hf : ContinuousOn f (convexHull ℝ {p, q, r}))
    (b : ℂ) : loop (fun z => f z + b * conj z) p q r = loop f p q r + 2 * I * b * S p q r := by
  have cv := convex_convexHull ℝ ({p, q, r} : Set ℂ)
  have mem : ∀ z ∈ ({p, q, r} : Set ℂ), z ∈ convexHull ℝ {p, q, r} :=
    fun z hz => subset_convexHull ℝ _ hz
  have side : ∀ u ∈ ({p, q, r} : Set ℂ), ∀ v ∈ ({p, q, r} : Set ℂ),
      seg (fun z => f z + b * conj z) u v =
        seg f u v + seg (fun z => 0 + 0 * z + b * conj z) u v := by
    intro u hu v hv
    have h₁ := continuousOn_time (hf.mono (cv.segment_subset (mem u hu) (mem v hv)))
    have h₂ := continuousOn_time (u := u) (v := v) (f := fun z => 0 + 0 * z + b * conj z)
      (Continuous.continuousOn (by
        exact (by fun_prop : Continuous fun z : ℂ => 0 + 0 * z).add
          (continuous_const.mul continuous_conj)))
    unfold seg
    rw [← add_mul, ← intervalIntegral.integral_add h₁.intervalIntegrable h₂.intervalIntegrable]
    simp only [zero_mul, zero_add]
  have key := loop_eq p q r 0 b 0
  simp only [loop, Goursat.Tri.J] at key ⊢
  rw [side p (by simp) q (by simp), side q (by simp) r (by simp), side r (by simp) p (by simp),
    ← key]
  ring

/-- Round three points on a line the integral of a continuous function is `0`. -/
theorem loop_collinear {f : ℂ → ℂ} {p q r : ℂ} (hf : ContinuousOn f (convexHull ℝ {p, q, r}))
    (col : Collinear ℝ {p, q, r}) : loop f p q r = 0 := by
  have cv := convex_convexHull ℝ ({p, q, r} : Set ℂ)
  have mem : ∀ z ∈ ({p, q, r} : Set ℂ), z ∈ convexHull ℝ {p, q, r} :=
    fun z hz => subset_convexHull ℝ _ hz
  have back : ∀ x ∈ ({p, q, r} : Set ℂ), ∀ y, ∀ z ∈ ({p, q, r} : Set ℂ), Wbtw ℝ x y z →
      seg f x y + seg f y z + seg f z x = 0 := by
    rintro x hx y z hz ⟨t, ht, rfl⟩
    rw [Goursat.splitSeg (hf.mono (cv.segment_subset (mem x hx) (mem z hz))) ht, reverseSeg f x z,
      add_neg_cancel]
  simp only [loop, Goursat.Tri.J]
  rcases col.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact back p (by simp) q r (by simp) h
  · linear_combination back q (by simp) r p (by simp) h
  · linear_combination back r (by simp) p q (by simp) h

/-- If the integral round every counterclockwise triangle is `0`, it is `0` round all triples. -/
theorem all_triples {D : Set ℂ} {g : ℂ → ℂ} (hg : ContinuousOn g D)
    (h : ∀ p q r : ℂ, convexHull ℝ {p, q, r} ⊆ D → Counterclockwise p q r → loop g p q r = 0)
    {p q r : ℂ} (sub : convexHull ℝ {p, q, r} ⊆ D) : loop g p q r = 0 := by
  by_cases h₁ : Counterclockwise p q r
  · exact h p q r sub h₁
  by_cases h₂ : Clockwise p q r
  · have h₃ : Counterclockwise p r q := by
      rw [counterclockwise_iff]
      rw [clockwise_iff] at h₂
      rw [S_eq] at h₂ ⊢
      linarith
    have := h p r q (by rwa [pair_comm r q]) h₃
    simp only [loop, Goursat.Tri.J] at this ⊢
    rw [reverseSeg g r p, reverseSeg g q r, reverseSeg g p q] at this
    linear_combination -this
  · exact loop_collinear (hg.mono sub) ((loopArea p q r).2.2.1 h₁ h₂).1

/-- A continuous function on a disc whose integral round all triples is `0` is holomorphic: it is
the derivative of a holomorphic function. -/
theorem holomorphic {z₀ : ℂ} {ρ : ℝ} {g : ℂ → ℂ} (hg : ContinuousOn g (ball z₀ ρ))
    (h : ∀ p q r : ℂ, convexHull ℝ {p, q, r} ⊆ ball z₀ ρ → loop g p q r = 0) :
    DifferentiableOn ℂ g (ball z₀ ρ) := by
  have prim := (primitive g z₀ ρ hg fun x hx y hy z hz => h x y z (convexHull_min (by
    rintro w (rfl | rfl | rfl) <;> assumption) (convex_ball _ _))).1
  have d : DifferentiableOn ℂ (seg g z₀) (ball z₀ ρ) :=
    fun z hz => (prim z hz).differentiableAt.differentiableWithinAt
  exact (d.deriv isOpen_ball).congr fun z hz => (prim z hz).deriv.symm

/-- `x.ana.plane.area-as-integral`: the functions that measure the area are exactly the functions
`z̄ / (2i) + g(z)` with `g` holomorphic on the disc. -/
theorem areaAsIntegral (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f : ℂ → ℂ) :
    Measures (ball z₀ ρ) f ↔
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ ρ) ∧
        ∀ z ∈ ball z₀ ρ, f z = conj z / (2 * I) + g z := by
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨fun z => f z + -(1 / (2 * I)) * conj z, ?_, fun z _ => by ring⟩
    have cg : ContinuousOn (fun z => f z + -(1 / (2 * I)) * conj z) (ball z₀ ρ) :=
      hf.add (continuous_const.mul continuous_conj).continuousOn
    refine holomorphic cg fun p q r => all_triples cg fun p q r sub hcc => ?_
    rw [loop_add_conj (hf.mono sub), h p q r sub hcc, (loopArea p q r).1 hcc]
    field_simp
    ring
  · rintro ⟨g, hg, h⟩
    refine ⟨?_, fun p q r sub hcc => ?_⟩
    · exact (((continuous_conj.div_const (2 * I)).continuousOn).add hg.continuousOn).congr h
    · -- `f` may be replaced by the formula, because the sides lie in the disc
      have side : ∀ u ∈ ({p, q, r} : Set ℂ), ∀ v ∈ ({p, q, r} : Set ℂ),
          seg f u v = seg (fun z => g z + 1 / (2 * I) * conj z) u v := by
        intro u hu v hv
        unfold seg
        congr 1
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        have m : AffineMap.lineMap u v t ∈ ball z₀ ρ :=
          sub ((convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hu)
            (subset_convexHull ℝ _ hv) ht)
        simp only [h _ m]
        ring
      have e : loop f p q r = loop (fun z => g z + 1 / (2 * I) * conj z) p q r := by
        simp only [loop, Goursat.Tri.J]
        rw [side p (by simp) q (by simp), side q (by simp) r (by simp), side r (by simp) p (by simp)]
      have g0 : loop g p q r = 0 :=
        Goursat.goursat (ball z₀ ρ) isOpen_ball z₀ (mem_ball_self hρ) g hg.continuousOn
          (fun w hw _ => hg w hw) ⟨p, q, r⟩ sub
      rw [e, loop_add_conj (hg.continuousOn.mono sub), g0, (loopArea p q r).1 hcc]
      field_simp
      ring

end Arche.Lessons.Next.CxPlane.AreaAsIntegral
