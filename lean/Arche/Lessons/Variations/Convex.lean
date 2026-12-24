import Mathlib
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace Arche.Lessons.Variations.Convex

open AffineMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma support {f : E → ℝ} {D : E →L[ℝ] ℝ} {p q : E}
    (d : HasFDerivAt f D p) (c : ConvexOn ℝ univ f) :
    f p + D (q-p) ≤ f q ∧
    ((StrictConvexOn ℝ univ (f ∘ lineMap (k := ℝ) p q)) → f p + D (q-p) < f q) := by
  have der : HasDerivAt (f ∘ lineMap (k := ℝ) p q) (D (q-p)) (0 : ℝ) := by
    have d' : HasFDerivAt f D (lineMap p q (0 : ℝ)) := by simpa using d
    exact d'.comp_hasDerivAt 0 hasDerivAt_lineMap
  have C : ConvexOn ℝ univ (f ∘ lineMap (k := ℝ) p q) := c.comp_affineMap _
  have eq : slope (f ∘ lineMap (k := ℝ) p q) (0 : ℝ) 1 = f q - f p := by simp [slope_def_field]
  constructor
  · have h := C.le_slope_of_hasDerivAt trivial trivial zero_lt_one der
    rw [eq] at h
    linarith
  · intro S
    have h := S.lt_slope_of_hasDerivAt trivial trivial zero_lt_one der
    rw [eq] at h
    linarith

lemma strictLine {f : E → ℝ} (h : StrictConvexOn ℝ univ f) {p q : E} (ne : p ≠ q) :
    StrictConvexOn ℝ univ (f ∘ lineMap (k := ℝ) p q) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy n a b ha hb hab
  simp only [Function.comp_apply]
  rw [Convex.combo_affine_apply hab]
  exact h.2 trivial trivial ((lineMap_injective (k := ℝ) ne).ne n) ha hb hab

/-- ana.variations.convex.proof. Strict convexity is expressed on each nonconstant
affine line. The partial derivatives act as covectors. -/
theorem minimum {a b : ℝ} (ab : a < b)
    (L : ℝ → E × E → ℝ) (x v y w : ℝ → E) (P Q : ℝ → E →L[ℝ] ℝ)
    (cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b))
    (cv : ContinuousOn v (Icc a b)) (cw : ContinuousOn w (Icc a b))
    (dx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ Ioo a b, HasDerivAt y (w t) t)
    (left : y a = x a) (right : y b = x b)
    (cL : ContinuousOn (Function.uncurry L) (Icc a b ×ˢ univ))
    (cP : ContinuousOn P (Icc a b)) (cQ : ContinuousOn Q (Icc a b))
    (dL : ∀ t ∈ Icc a b, HasFDerivAt (L t) ((Q t).coprod (P t)) (x t,v t))
    (stationary : ∀ t ∈ Ioo a b, HasDerivAt P (Q t) t)
    (conv : ∀ t ∈ Icc a b, ConvexOn ℝ univ (L t)) :
    (∫ t in a..b, L t (x t,v t)) ≤ (∫ t in a..b, L t (y t,w t)) ∧
    ((∀ t ∈ Icc a b, StrictConvexOn ℝ univ (L t)) →
      (∫ t in a..b, L t (x t,v t)) = (∫ t in a..b, L t (y t,w t)) →
      EqOn y x (Icc a b)) := by
  let F := fun t => L t (x t,v t)
  let G := fun t => L t (y t,w t)
  let B := fun t => P t (y t-x t)
  let D := fun t => Q t (y t-x t) + P t (w t-v t)
  have tangent (t) (ht : t ∈ Icc a b) :
      F t + D t ≤ G t ∧
      (StrictConvexOn ℝ univ (L t ∘ lineMap (k := ℝ) (x t,v t) (y t,w t)) → F t + D t < G t) :=
    support (q := (y t,w t)) (dL t ht) (conv t ht)
  have db (t) (ht : t ∈ Ioo a b) : HasDerivAt B (D t) t :=
    (stationary t ht).clm_apply ((dy t ht).sub (dx t ht))
  have cb : ContinuousOn B (Icc a b) := cP.clm_apply (cy.sub cx)
  have cd : ContinuousOn D (Icc a b) :=
    (cQ.clm_apply (cy.sub cx)).add (cP.clm_apply (cw.sub cv))
  have cf : ContinuousOn F (Icc a b) := cL.comp
    (continuousOn_id.prodMk (cx.prodMk cv)) (fun _ ht => ⟨ht,trivial⟩)
  have cg : ContinuousOn G (Icc a b) := cL.comp
    (continuousOn_id.prodMk (cy.prodMk cw)) (fun _ ht => ⟨ht,trivial⟩)
  have di : IntervalIntegrable D volume a b := cd.intervalIntegrable_of_Icc ab.le
  have z := integral_eq_sub_of_hasDerivAt_of_le ab.le cb db di
  simp [B,left,right] at z
  have eq : (∫ t in a..b, F t + D t) = ∫ t in a..b, F t := by
    rw [intervalIntegral.integral_add (cf.intervalIntegrable_of_Icc ab.le) di,z,add_zero]
  have sum : ContinuousOn (fun t => F t + D t) (Icc a b) := cf.add cd
  constructor
  · change (∫ t in a..b, F t) ≤ ∫ t in a..b, G t
    rw [← eq]
    exact integral_mono_on ab.le (sum.intervalIntegrable_of_Icc ab.le)
      (cg.intervalIntegrable_of_Icc ab.le) fun t ht => (tangent t ht).1
  · intro strict same t ht
    by_contra ne
    have diff : (x t,v t) ≠ (y t,w t) := fun h => ne (congrArg Prod.fst h.symm)
    have lt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt ab sum cg
      (fun s hs => (tangent s (Ioc_subset_Icc_self hs)).1)
      ⟨t,ht,(tangent t ht).2 (strictLine (strict t ht) diff)⟩
    exact lt.ne (eq.trans same)

end Arche.Lessons.Variations.Convex
