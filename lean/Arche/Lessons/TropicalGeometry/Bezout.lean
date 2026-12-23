import Arche.Lessons.TropicalGeometry.Newton
import Arche.Lessons.TropicalGeometry.Balancing
import Arche.Lessons.TropicalGeometry.Lines

open MeasureTheory Set Topology Filter
open scoped Pointwise
namespace Arche.Lessons.TropicalGeometry.Bezout
open PlaneCurve Newton Balancing

/-- The determinant of two integer vectors. -/
def det (s t : ℤ × ℤ) : ℤ := s.1 * t.2 - s.2 * t.1

/-- The curves meet transversally: at every common point the two polygons are segments that are
not parallel. -/
def Transversal (f g : Poly) : Prop := ∀ w ∈ f.curve ∩ g.curve, ∃ u u' v v',
  Ends (f.minSet w) u u' ∧ Ends (g.minSet w) v v' ∧ det (u - u') (v - v') ≠ 0

/-- The multiplicity `m(w) = |det(s, t)|` with the differences `s` and `t` of the ends. -/
noncomputable def mult (f g : Poly) (w : ℝ × ℝ) : ℤ :=
  |det (diff (f.minSet w)) (diff (g.minSet w))|

lemma mult_eq {f g : Poly} {w : ℝ × ℝ} {u u' v v' : ℤ × ℤ} (h : Ends (f.minSet w) u u')
    (k : Ends (g.minSet w) v v') : mult f g w = |det (u - u') (v - v')| := by
  rw [mult]
  rcases h.diff with a | a <;> rcases k.diff with b | b <;> rw [a, b]
  · rw [← abs_neg]; congr 1; simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
  · rw [← abs_neg]; congr 1; simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
  · congr 1; simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

/-- `δ` is the primitive direction of the curve at `w`: near `w` the curve is the line through `w`
with the direction `δ`. -/
def IsDirection (f : Poly) (w : ℝ × ℝ) (δ : ℤ × ℤ) : Prop :=
  Primitive δ ∧ ∀ᶠ w' in 𝓝 w, w' ∈ f.curve ↔ ∃ t : ℝ, w' = w + t • pt δ

/-! ### Step 1: the product -/

/-- The pairs with the sum `s`. -/
def pairs (f g : Poly) (s : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (f.A ×ˢ g.A).filter fun p => p.1 + p.2 = s

/-- The tropical polynomial with the exponents `A + B` and the coefficients
`c_s = min {a_u + b_v : u + v = s}`. -/
noncomputable def prod (f g : Poly) : Poly where
  A := f.A + g.A
  ne := f.ne.add g.ne
  a s := if h : (pairs f g s).Nonempty then (pairs f g s).inf' h fun p => f.a p.1 + g.a p.2 else 0

lemma prod_le (f g : Poly) {u v : ℤ × ℤ} (hu : u ∈ f.A) (hv : v ∈ g.A) (w : ℝ × ℝ) :
    (prod f g).val (u + v) w ≤ f.val u w + g.val v w := by
  have m : (u, v) ∈ pairs f g (u + v) := by simp [pairs, hu, hv]
  have : (prod f g).a (u + v) ≤ f.a u + g.a v := by
    refine (dite_eq_left (⟨_, m⟩ : (pairs f g (u + v)).Nonempty)).trans_le ?_
    exact Finset.inf'_le (fun p : (ℤ × ℤ) × (ℤ × ℤ) => f.a p.1 + g.a p.2) m
  simp only [Poly.val, pt_add, add_dot]; linarith

lemma prod_attained (f g : Poly) {s : ℤ × ℤ} (hs : s ∈ (prod f g).A) :
    ∃ u ∈ f.A, ∃ v ∈ g.A, u + v = s ∧ ∀ w, (prod f g).val s w = f.val u w + g.val v w := by
  obtain ⟨u, hu, v, hv, e⟩ := Finset.mem_add.1 hs
  have m : (pairs f g s).Nonempty := ⟨(u, v), by simp [pairs, hu, hv, e]⟩
  obtain ⟨⟨x, y⟩, hp, k⟩ := Finset.exists_mem_eq_inf' m fun p => f.a p.1 + g.a p.2
  simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
  refine ⟨x, hp.1.1, y, hp.1.2, hp.2, fun w => ?_⟩
  have a : (prod f g).a s = f.a x + g.a y := (dite_eq_left m).trans k
  have b : pt s = pt x + pt y := by rw [← hp.2, pt_add]
  simp only [Poly.val, a, b, add_dot]; ring

/-- The minimising exponents of `f + g` are the sums of minimising exponents. -/
lemma prod_minSet (f g : Poly) (w : ℝ × ℝ) :
    (prod f g).minSet w = f.minSet w + g.minSet w := by
  ext s
  rw [Finset.mem_add]
  constructor
  · intro h
    obtain ⟨hs, m⟩ := (prod f g).mem_minSet.1 h
    obtain ⟨u, hu, v, hv, e, k⟩ := prod_attained f g hs
    rw [k w] at m
    refine ⟨u, f.mem_minSet.2 ⟨hu, fun x hx => ?_⟩, v, g.mem_minSet.2 ⟨hv, fun y hy => ?_⟩, e⟩
    · have := (m _ (Finset.add_mem_add hx hv)).trans (prod_le f g hx hv w); linarith
    · have := (m _ (Finset.add_mem_add hu hy)).trans (prod_le f g hu hy w); linarith
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hu, mu⟩ := f.mem_minSet.1 hu
    obtain ⟨hv, mv⟩ := g.mem_minSet.1 hv
    refine (prod f g).mem_minSet.2 ⟨Finset.add_mem_add hu hv, fun s hs => ?_⟩
    obtain ⟨x, hx, y, hy, -, k⟩ := prod_attained f g hs
    rw [k w]
    linarith [prod_le f g hu hv w, mu x hx, mv y hy]

/-- `h = f + g` as functions. -/
lemma prod_eval (f g : Poly) (w : ℝ × ℝ) : (prod f g).eval w = f.eval w + g.eval w := by
  obtain ⟨s, hs⟩ := (prod f g).minSet_nonempty w
  obtain ⟨x, hx, y, hy, -, k⟩ := prod_attained f g ((prod f g).minSet_subset w hs)
  obtain ⟨u, hu⟩ := f.minSet_nonempty w
  obtain ⟨v, hv⟩ := g.minSet_nonempty w
  have m : u + v ∈ (prod f g).minSet w := by rw [prod_minSet]; exact Finset.add_mem_add hu hv
  have a := prod_le f g (f.minSet_subset w hu) (g.minSet_subset w hv) w
  rw [(prod f g).val_eq m, f.val_eq hu, g.val_eq hv] at a
  have b := k w
  rw [(prod f g).val_eq hs] at b
  linarith [f.eval_le hx w, g.eval_le hy w]

lemma hull_add (S T : Finset (ℤ × ℤ)) : hull (S + T) = hull S + hull T := by
  rw [hull, hull, hull, ← convexHull_add, Finset.coe_add]
  congr 1
  ext p
  simp only [mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, (pt_add u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, v, hv, rfl⟩, pt_add u v⟩

lemma prod_cell (f g : Poly) (w : ℝ × ℝ) : (prod f g).cell w = f.cell w + g.cell w := by
  rw [Poly.cell, prod_minSet, hull_add]; rfl

/-! ### Step 2: the cells of the product -/

/-- The area of a sum of two segments. -/
lemma parallelogram {S T : Finset (ℤ × ℤ)} {u u' v v' : ℤ × ℤ} (h : Ends S u u')
    (k : Ends T v v') : volume (hull S + hull T) = ENNReal.ofReal |(det (u - u') (v - v') : ℝ)| := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let s := pt u' - pt u
  let t := pt v' - pt v
  let φ : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => x.1 • s + x.2 • t
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module }
  have φd : LinearMap.det φ = s.1 * t.2 - t.1 * s.2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, φ]
  have e : hull S + hull T = (fun x => (pt u + pt v) + x) '' (φ '' (Icc 0 1 ×ˢ Icc 0 1)) := by
    rw [h.2.2.2, k.2.2.2, segment_eq_image', segment_eq_image']
    have φa : ∀ x, φ x = x.1 • (pt u' - pt u) + x.2 • (pt v' - pt v) := fun x => rfl
    ext p
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨_, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, ?_⟩
      simp only [φa]; module
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, ?_⟩
      simp only [φa]; module
  rw [e, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, φd,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]
  congr 2
  simp only [s, t, det, pt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

lemma vertex_iff (f : Poly) (w : ℝ × ℝ) : f.IsVertex w ↔ ¬ Collinear ℝ (f.cell w) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra k
  obtain ⟨u, e⟩ := f.not_mem_curve k
  apply h
  rw [Poly.cell, e, hull]
  simpa using collinear_singleton ℝ (pt u)

lemma collinear_add {s : Set (ℝ × ℝ)} {q : ℝ × ℝ} : Collinear ℝ (s + {q}) ↔ Collinear ℝ s := by
  rw [collinear_iff, collinear_iff]
  constructor
  · rintro ⟨h, hh, c, k⟩
    refine ⟨h, hh, c - dot q h, fun p hp => ?_⟩
    have := k _ (add_mem_add hp rfl)
    rw [add_dot] at this; linarith
  · rintro ⟨h, hh, c, k⟩
    refine ⟨h, hh, c + dot q h, ?_⟩
    rintro _ ⟨p, hp, _, rfl, rfl⟩
    rw [add_dot, k p hp]

lemma cell_point (f : Poly) {w : ℝ × ℝ} (h : w ∉ f.curve) : ∃ q, f.cell w = {q} := by
  obtain ⟨u, e⟩ := f.not_mem_curve h
  exact ⟨pt u, by rw [Poly.cell, e, hull]; simp⟩

lemma volume_translate (s : Set (ℝ × ℝ)) (q : ℝ × ℝ) : volume (s + {q}) = volume s := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [add_singleton, image_add_right, measure_preimage_add_right]

/-- Outside of `C_g` the cell of `f + g` is a translate of the cell of `f`. -/
lemma off_right (f g : Poly) {w : ℝ × ℝ} (h : w ∉ g.curve) :
    ((prod f g).IsVertex w ↔ f.IsVertex w) ∧
      volume ((prod f g).cell w) = volume (f.cell w) := by
  obtain ⟨q, e⟩ := cell_point g h
  rw [vertex_iff, vertex_iff, prod_cell, e, collinear_add]
  exact ⟨Iff.rfl, volume_translate _ _⟩

lemma off_left (f g : Poly) {w : ℝ × ℝ} (h : w ∉ f.curve) :
    ((prod f g).IsVertex w ↔ g.IsVertex w) ∧
      volume ((prod f g).cell w) = volume (g.cell w) := by
  obtain ⟨q, e⟩ := cell_point f h
  rw [vertex_iff, vertex_iff, prod_cell, e, add_comm, collinear_add]
  exact ⟨Iff.rfl, volume_translate _ _⟩

/-- At a common point `Δ_w(h)` is a parallelogram with the area `m(w)`, and `w` is a vertex of
`C_h` and of neither factor. -/
lemma crossing {f g : Poly} (tr : Transversal f g) {w : ℝ × ℝ} (h : w ∈ f.curve ∩ g.curve) :
    (prod f g).IsVertex w ∧ ¬ f.IsVertex w ∧ ¬ g.IsVertex w ∧
      volume ((prod f g).cell w) = ENNReal.ofReal (mult f g w) := by
  obtain ⟨u, u', v, v', a, b, n⟩ := tr w h
  refine ⟨(vertex_iff _ _).2 fun c => ?_, fun k => k.2 a.collinear, fun k => k.2 b.collinear, ?_⟩
  · obtain ⟨x, hx, c, k⟩ := collinear_iff.1 c
    rw [prod_cell] at k
    have k1 := k _ (add_mem_add (pt_mem_hull a.1) (pt_mem_hull b.1))
    have k2 := k _ (add_mem_add (pt_mem_hull a.2.1) (pt_mem_hull b.1))
    have k3 := k _ (add_mem_add (pt_mem_hull a.1) (pt_mem_hull b.2.1))
    have n' : (det (u - u') (v - v') : ℝ) ≠ 0 := by exact_mod_cast n
    have e1 : ((u.1 : ℝ) - u'.1) * x.1 + (u.2 - u'.2) * x.2 = 0 := by
      simp only [dot, pt, Prod.fst_add, Prod.snd_add] at *; linarith
    have e2 : ((v.1 : ℝ) - v'.1) * x.1 + (v.2 - v'.2) * x.2 = 0 := by
      simp only [dot, pt, Prod.fst_add, Prod.snd_add] at *; linarith
    simp only [det, Prod.fst_sub, Prod.snd_sub] at n'
    push_cast at n'
    refine hx (Prod.ext ((mul_eq_zero.1 ?_).resolve_left n') ((mul_eq_zero.1 ?_).resolve_left n'))
    · linear_combination ((v.2 : ℝ) - v'.2) * e1 - ((u.2 : ℝ) - u'.2) * e2
    · linear_combination ((u.1 : ℝ) - u'.1) * e2 - ((v.1 : ℝ) - v'.1) * e1
  · rw [prod_cell, mult_eq a b, Int.cast_abs]; exact parallelogram a b

/-! ### Step 3: counting areas -/

/-- The triangle `T_k`. -/
def triangle (k : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ k}

lemma hull_degree {f : Poly} {d : ℕ} (hd : 1 ≤ d) (h : f.HasDegree d) :
    hull f.A = triangle d := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨sub, a, b, c⟩ := h
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, y, z⟩ := sub u hu
    exact ⟨by simpa [pt] using x, by simpa [pt] using y, by simp only [pt]; exact_mod_cast z⟩
  · rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ s t hs ht st
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · positivity
    · positivity
    · have : (d : ℝ) = s * d + t * d := by rw [← add_mul, st, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left x3 hs, mul_le_mul_of_nonneg_left y3 ht]
  · rintro p ⟨p1, p2, p3⟩
    have := (convex_convexHull ℝ (pt '' (f.A : Set (ℤ × ℤ)))).sum_mem (t := Finset.univ)
      (w := ![1 - (p.1 + p.2) / d, p.1 / d, p.2 / d])
      (z := ![pt (0, 0), pt ((d : ℤ), 0), pt (0, (d : ℤ))]) (fun i _ => by
        fin_cases i
        · simpa using (div_le_one d0).2 p3
        · exact div_nonneg p1 d0.le
        · exact div_nonneg p2 d0.le)
      (by simp [Fin.sum_univ_three]; ring) (fun i _ => by
        fin_cases i
        · exact pt_mem_hull a
        · exact pt_mem_hull b
        · exact pt_mem_hull c)
    rw [Fin.sum_univ_three] at this
    have e : p = (1 - (p.1 + p.2) / d) • pt (0, 0) + (p.1 / d) • pt ((d : ℤ), 0) +
        (p.2 / d) • pt (0, (d : ℤ)) := by
      ext <;> simp [pt] <;> field_simp
    rw [e]; exact this

lemma volume_triangle {k : ℝ} (hk : 0 ≤ k) :
    volume (triangle k) = ENNReal.ofReal (k ^ 2 / 2) := by
  have cl : IsClosed (triangle k) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have slice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' triangle k) =
      (Icc 0 k).indicator (fun x => ENNReal.ofReal (k - x)) x := by
    intro x
    by_cases h : x ∈ Icc 0 k
    · rw [indicator_of_mem h]
      have : Prod.mk x ⁻¹' triangle k = Icc 0 (k - x) := by
        ext y; exact ⟨fun ⟨_, b, c⟩ => ⟨b, by simp only at c; linarith⟩,
          fun ⟨b, c⟩ => ⟨h.1, b, by simp only; linarith⟩⟩
      rw [this, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem h]
      have : Prod.mk x ⁻¹' triangle k = ∅ := by
        refine eq_empty_of_forall_notMem fun y ⟨a, b, c⟩ => h ⟨a, ?_⟩
        simp only at b c; linarith
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply cl.measurableSet]
  simp only [slice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
  · exact (by fun_prop : Continuous fun x : ℝ => k - x).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.2 hx.2

/-- `conv (A + B) = T_{d+e}`, because `f + g` has the degree `d + e`. -/
lemma prod_degree {f g : Poly} {d e : ℕ} (hf : f.HasDegree d) (hg : g.HasDegree e) :
    (prod f g).HasDegree (d + e) := by
  obtain ⟨a, b, c, k⟩ := hf
  obtain ⟨a', b', c', k'⟩ := hg
  refine ⟨fun s hs => ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hs
    have := a u hu; have := a' v hv
    simp only [Prod.fst_add, Prod.snd_add]; push_cast; omega
  · exact Finset.mem_add.2 ⟨_, b, _, b', by simp⟩
  · exact Finset.mem_add.2 ⟨_, c, _, c', by simp⟩
  · exact Finset.mem_add.2 ⟨_, k, _, k', by simp⟩

/-- Part (d) of the theorem on the dual subdivision for a polynomial of degree `d`. -/
lemma area_sum {f : Poly} {d : ℕ} (hd : 1 ≤ d) (h : f.HasDegree d) :
    (d : ℝ) ^ 2 / 2 = ∑ w ∈ (vertices_finite f).toFinset, (volume (f.cell w)).toReal := by
  have := congrArg ENNReal.toReal (areas f)
  rw [hull_degree hd h, volume_triangle (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (f := fun w => volume (f.cell w))
      fun w _ => (hull_compact _).measure_lt_top.ne] at this
  exact this

lemma common_finite {f g : Poly} (tr : Transversal f g) : (f.curve ∩ g.curve).Finite :=
  (vertices_finite (prod f g)).subset fun _ h => (crossing tr h).1

/-- Step 3: the sum of the multiplicities. -/
lemma sum_mult {f g : Poly} {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hf : f.HasDegree d)
    (hg : g.HasDegree e) (tr : Transversal f g) :
    ∑ w ∈ (common_finite tr).toFinset, mult f g w = d * e := by
  classical
  have split : (vertices_finite (prod f g)).toFinset = ((vertices_finite f).toFinset ∪
      (vertices_finite g).toFinset) ∪ (common_finite tr).toFinset := by
    ext w
    simp only [Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq]
    by_cases a : w ∈ f.curve
    · by_cases b : w ∈ g.curve
      · exact iff_of_true (crossing tr ⟨a, b⟩).1 (Or.inr ⟨a, b⟩)
      · rw [(off_right f g b).1]
        exact ⟨fun h => Or.inl (Or.inl h), fun h => (h.resolve_right fun k => b k.2).resolve_right
          fun k => b k.1⟩
    · rw [(off_left f g a).1]
      exact ⟨fun h => Or.inl (Or.inr h), fun h => (h.resolve_right fun k => a k.1).resolve_left
        fun k => a k.1⟩
  -- a vertex of one factor does not lie on the other curve
  have excl : ∀ {w}, w ∈ f.curve → w ∈ g.curve → ¬ f.IsVertex w ∧ ¬ g.IsVertex w := fun a b =>
    ⟨(crossing tr ⟨a, b⟩).2.1, (crossing tr ⟨a, b⟩).2.2.1⟩
  have dis1 : Disjoint ((vertices_finite f).toFinset ∪ (vertices_finite g).toFinset)
      (common_finite tr).toFinset := by
    rw [Finset.disjoint_left]
    intro w h k
    simp only [Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq] at h k
    exact h.elim (excl k.1 k.2).1 (excl k.1 k.2).2
  have dis2 : Disjoint (vertices_finite f).toFinset (vertices_finite g).toFinset := by
    rw [Finset.disjoint_left]
    intro w h k
    simp only [Finite.mem_toFinset, mem_ofPred_eq] at h k
    exact (excl h.1 k.1).1 h
  have t := area_sum (by omega) (prod_degree hf hg)
  rw [split, Finset.sum_union dis1, Finset.sum_union dis2] at t
  have s1 : ∑ w ∈ (vertices_finite f).toFinset, (volume ((prod f g).cell w)).toReal = d ^ 2 / 2 := by
    rw [area_sum hd hf]
    refine Finset.sum_congr rfl fun w h => ?_
    simp only [Finite.mem_toFinset, mem_ofPred_eq] at h
    rw [(off_right f g fun k => (excl h.1 k).1 h).2]
  have s2 : ∑ w ∈ (vertices_finite g).toFinset, (volume ((prod f g).cell w)).toReal = e ^ 2 / 2 := by
    rw [area_sum he hg]
    refine Finset.sum_congr rfl fun w h => ?_
    simp only [Finite.mem_toFinset, mem_ofPred_eq] at h
    rw [(off_left f g fun k => (excl k h.1).2 h).2]
  have s3 : ∑ w ∈ (common_finite tr).toFinset, (volume ((prod f g).cell w)).toReal =
      ∑ w ∈ (common_finite tr).toFinset, (mult f g w : ℝ) := by
    refine Finset.sum_congr rfl fun w h => ?_
    rw [(crossing tr ((common_finite tr).mem_toFinset.1 h)).2.2.2, ENNReal.toReal_ofReal]
    exact_mod_cast abs_nonneg _
  rw [s1, s2, s3] at t
  have : (∑ w ∈ (common_finite tr).toFinset, (mult f g w : ℝ)) = d * e := by
    push_cast at t; linarith
  exact_mod_cast this

/-! ### Step 4: the formula with weights -/

/-- The primitive direction is a quarter turn of the primitive vector of the difference. -/
lemma turned {f : Poly} {w : ℝ × ℝ} {u u' δ : ℤ × ℤ} (h : Ends (f.minSet w) u u')
    (k : IsDirection f w δ) : ∃ l : ℤ, u - u' = l • J δ ∧ (f.weight w : ℤ) = |l| := by
  have c : Tendsto (fun t : ℝ => w + t • pt δ) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => w + t • pt δ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨a, b⟩, ht⟩ :=
    ((c.eventually (k.2.and (f.near_edge h))).and self_mem_nhdsWithin).exists
  have o := b.1.1 (a.2 ⟨t, rfl⟩)
  rw [add_sub_cancel_left, dot_smul, dot_pt] at o
  have o := (mul_eq_zero.1 o).resolve_left (ne_of_gt ht)
  obtain ⟨l, e⟩ := parallel k.1 (by exact_mod_cast o)
  exact ⟨l, e, by rw [Poly.weight, h.len, e, len_smul (primitive_J k.1), Int.natCast_natAbs]⟩

lemma weights {f g : Poly} {w : ℝ × ℝ} {u u' v v' δ δ' : ℤ × ℤ} (h : Ends (f.minSet w) u u')
    (k : Ends (g.minSet w) v v') (hδ : IsDirection f w δ) (hδ' : IsDirection g w δ') :
    mult f g w = f.weight w * g.weight w * |det δ δ'| := by
  obtain ⟨l, e, a⟩ := turned h hδ
  obtain ⟨l', e', a'⟩ := turned k hδ'
  rw [mult_eq h k, a, a', e, e', ← abs_mul, ← abs_mul]
  congr 1
  simp only [det, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- There is a primitive direction at every point of an edge. -/
lemma direction_exists {f : Poly} {w : ℝ × ℝ} {u u' : ℤ × ℤ} (h : Ends (f.minSet w) u u') :
    ∃ δ, IsDirection f w δ := by
  obtain ⟨s, ps, e⟩ := exists_primitive (sub_ne_zero.2 h.2.2.1)
  have l0 : (len (u - u') : ℝ) ≠ 0 := by
    exact_mod_cast (len_pos (sub_ne_zero.2 h.2.2.1)).ne'
  have es : pt (u - u') = (len (u - u') : ℝ) • pt s := by
    conv_lhs => rw [e]
    ext <;> simp [pt]
  refine ⟨J s, primitive_J ps, (f.near_edge h).mono fun w' hw => ?_⟩
  rw [hw.1, es, smul_dot]
  constructor
  · intro o
    have o := (mul_eq_zero.1 o).resolve_left l0
    obtain ⟨r, hr⟩ := exists_perp (p := w' - w) (h := pt s)
      (fun e => ps.ne_zero (pt_inj (by rw [e]; ext <;> simp [pt])))
      (by simp only [dot] at *; linarith)
    exact ⟨r, by rw [pt_J, ← hr]; abel⟩
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, dot_smul, pt_J]; simp only [dot]; ring

/-! ### A point that counts twice -/

/-- The curves of `min(2x, x+y, 2y, x, y, 0)` and `min(1+x, 3+y, 0)` have degrees `2` and `1`, and
their only common point `(-1, -1)` counts twice. -/
lemma example_two : ∃ f g : Poly, f.HasDegree 2 ∧ g.HasDegree 1 ∧ Transversal f g ∧
    f.curve ∩ g.curve = {(-1, -1)} ∧ mult f g (-1, -1) = 2 := by
  let p := Lines.poly 0 0 0
  let g := Lines.poly 1 3 0
  have dp : ∀ a b c, (Lines.poly a b c).HasDegree 1 := fun a b c => by
    simp [Poly.HasDegree, Lines.poly]
  have p0 : p.minSet (-1, -1) = {(1, 0), (0, 1)} := by
    rw [p.minSet_eq_iff (by simp [p, Lines.poly]) (u₀ := (1, 0)) (by simp)]
    simp [p, Lines.poly, Poly.val, dot, pt]
  have g0 : g.minSet (-1, -1) = {(1, 0), (0, 0)} := by
    rw [g.minSet_eq_iff (by simp [g, Lines.poly]) (u₀ := (1, 0)) (by simp)]
    simp [g, Lines.poly, Poly.val, dot, pt]
  have ef : Ends ((prod p p).minSet (-1, -1)) (2, 0) (0, 2) := by
    rw [prod_minSet, p0]
    have S : ({(1, 0), (0, 1)} + {(1, 0), (0, 1)} : Finset (ℤ × ℤ)) = {(2, 0), (1, 1), (0, 2)} := by
      decide
    rw [S]
    refine ⟨by simp, by simp, by simp, Subset.antisymm (convexHull_min ?_ (convex_segment _ _))
      ((convex_convexHull ℝ _).segment_subset (pt_mem_hull (by simp)) (pt_mem_hull (by simp)))⟩
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> simp [pt]⟩
    · exact right_mem_segment ℝ _ _
  have eg : Ends (g.minSet (-1, -1)) (1, 0) (0, 0) := by
    rw [g0]
    exact ⟨by simp, by simp, by simp, by rw [hull]; simp [convexHull_pair]⟩
  have only : (prod p p).curve ∩ g.curve = {(-1, -1)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, ?_⟩, ?_⟩
    · exact (Poly.mem_curve _).2 ⟨_, ef.1, _, ef.2.1, ef.2.2.1⟩
    · exact (Poly.mem_curve _).2 ⟨_, eg.1, _, eg.2.1, eg.2.2.1⟩
    · rintro w ⟨a, b⟩
      have a : w ∈ p.curve := by
        by_contra k
        obtain ⟨u, e⟩ := p.not_mem_curve k
        have a : 2 ≤ ((prod p p).minSet w).card := a
        rw [prod_minSet, e, Finset.singleton_add_singleton, Finset.card_singleton] at a
        omega
      have a := Lines.mem_L.1 a
      have b := Lines.mem_L.1 b
      rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        first
        | (exfalso; linarith)
        | exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  refine ⟨prod p p, g, prod_degree (dp _ _ _) (dp _ _ _), dp _ _ _, fun w hw => ?_, only, ?_⟩
  · rw [only] at hw
    obtain rfl : w = (-1, -1) := hw
    exact ⟨_, _, _, _, ef, eg, by decide⟩
  · rw [mult_eq ef eg]; decide

/-- geo.tropical.bezout.proof -/
theorem bezout :
    (∀ (f g : Poly) (d e : ℕ), 1 ≤ d → 1 ≤ e → f.HasDegree d → g.HasDegree e →
      Transversal f g →
      (∀ w ∈ f.curve ∩ g.curve, ∀ u u' v v', Ends (f.minSet w) u u' → Ends (g.minSet w) v v' →
        mult f g w = |(u.1 - u'.1) * (v.2 - v'.2) - (u.2 - u'.2) * (v.1 - v'.1)|) ∧
      (∃ h : (f.curve ∩ g.curve).Finite, ∑ w ∈ h.toFinset, mult f g w = d * e) ∧
      ∀ w ∈ f.curve ∩ g.curve, (∃ δ, IsDirection f w δ) ∧ (∃ δ', IsDirection g w δ') ∧
        ∀ δ δ', IsDirection f w δ → IsDirection g w δ' →
          mult f g w = f.weight w * g.weight w * |det δ δ'|) ∧
    -- a point can count more than once
    ∃ f g : Poly, f.HasDegree 2 ∧ g.HasDegree 1 ∧ Transversal f g ∧
      f.curve ∩ g.curve = {(-1, -1)} ∧ mult f g (-1, -1) = 2 := by
  refine ⟨fun f g d e hd he hf hg tr => ⟨fun w _ u u' v v' h k => mult_eq h k,
    ⟨common_finite tr, sum_mult hd he hf hg tr⟩, fun w hw => ?_⟩, example_two⟩
  obtain ⟨u, u', v, v', a, b, -⟩ := tr w hw
  exact ⟨direction_exists a, direction_exists b, fun δ δ' => weights a b⟩

end Arche.Lessons.TropicalGeometry.Bezout
