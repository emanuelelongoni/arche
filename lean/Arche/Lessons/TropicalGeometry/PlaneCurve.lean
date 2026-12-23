import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! Plane tropical curves (geo.tropical.curve): the definitions, and lemmas for several files. -/

open MeasureTheory Topology Filter
namespace Arche.Lessons.TropicalGeometry.PlaneCurve

/-- The product `u · w` in the plane. -/
def dot (p w : ℝ × ℝ) : ℝ := p.1 * w.1 + p.2 * w.2

/-- An integer vector as a point of the plane. -/
def pt (u : ℤ × ℤ) : ℝ × ℝ := (u.1, u.2)

/-- A tropical polynomial: a finite nonempty set `A` of exponents and real coefficients. -/
structure Poly where
  A : Finset (ℤ × ℤ)
  ne : A.Nonempty
  a : ℤ × ℤ → ℝ

/-- The value of one term. -/
def Poly.val (f : Poly) (u : ℤ × ℤ) (w : ℝ × ℝ) : ℝ := f.a u + dot (pt u) w

/-- The function `f(w) = min (a_u + u · w)`. -/
noncomputable def Poly.eval (f : Poly) (w : ℝ × ℝ) : ℝ := f.A.inf' f.ne fun u => f.val u w

/-- The set `A_w` of the exponents at which the minimum is attained. -/
noncomputable def Poly.minSet (f : Poly) (w : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  f.A.filter fun u => f.val u w = f.eval w

/-- The real convex hull of a finite set of integer points. -/
def hull (S : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := convexHull ℝ (pt '' (S : Set (ℤ × ℤ)))

/-- The polygon `Δ_w`. -/
noncomputable def Poly.cell (f : Poly) (w : ℝ × ℝ) : Set (ℝ × ℝ) := hull (f.minSet w)

/-- The tropical curve. -/
def Poly.curve (f : Poly) : Set (ℝ × ℝ) := {w | 2 ≤ (f.minSet w).card}

/-- A vertex: a point of the curve for which `Δ_w` is not contained in a line. -/
def Poly.IsVertex (f : Poly) (w : ℝ × ℝ) : Prop := w ∈ f.curve ∧ ¬ Collinear ℝ (f.cell w)

/-- The greatest common divisor of the coordinates; for the difference of the ends of a segment
this is the lattice length. -/
def len (s : ℤ × ℤ) : ℕ := Int.gcd s.1 s.2

/-- A primitive vector. -/
def Primitive (d : ℤ × ℤ) : Prop := len d = 1

/-- The hull of `S` is a segment with the different ends `u` and `u'`. -/
def Ends (S : Finset (ℤ × ℤ)) (u u' : ℤ × ℤ) : Prop :=
  u ∈ S ∧ u' ∈ S ∧ u ≠ u' ∧ hull S = segment ℝ (pt u) (pt u')

open Classical in
/-- The difference of the ends, if the hull of `S` is a segment (one of the two signs is chosen);
otherwise `0`. -/
noncomputable def diff (S : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : ∃ p : (ℤ × ℤ) × (ℤ × ℤ), Ends S p.1 p.2 then h.choose.1 - h.choose.2 else 0

/-- The weight of the curve at a point that is not a vertex. -/
noncomputable def Poly.weight (f : Poly) (w : ℝ × ℝ) : ℕ := len (diff (f.minSet w))

/-- Degree `d`. -/
def Poly.HasDegree (f : Poly) (d : ℕ) : Prop :=
  (∀ u ∈ f.A, 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1 + u.2 ≤ d) ∧
    (0, 0) ∈ f.A ∧ ((d : ℤ), 0) ∈ f.A ∧ (0, (d : ℤ)) ∈ f.A

lemma dot_add (p w v : ℝ × ℝ) : dot p (w + v) = dot p w + dot p v := by simp [dot]; ring
lemma dot_sub (p w v : ℝ × ℝ) : dot p (w - v) = dot p w - dot p v := by simp [dot]; ring
lemma dot_smul (p w : ℝ × ℝ) (t : ℝ) : dot p (t • w) = t * dot p w := by simp [dot]; ring
lemma add_dot (p w v : ℝ × ℝ) : dot (p + w) v = dot p v + dot w v := by simp [dot]; ring
lemma sub_dot (p w v : ℝ × ℝ) : dot (p - w) v = dot p v - dot w v := by simp [dot]; ring
lemma smul_dot (p w : ℝ × ℝ) (t : ℝ) : dot (t • p) w = t * dot p w := by simp [dot]; ring

lemma sum_dot {ι : Type*} (S : Finset ι) (l : ι → ℝ) (z : ι → ℝ × ℝ) (w : ℝ × ℝ) :
    dot (∑ u ∈ S, l u • z u) w = ∑ u ∈ S, l u * dot (z u) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dot]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_dot, smul_dot, ih]

lemma pt_sub (u v : ℤ × ℤ) : pt (u - v) = pt u - pt v := by simp [pt]
lemma pt_add (u v : ℤ × ℤ) : pt (u + v) = pt u + pt v := by simp [pt]

lemma pt_inj : Function.Injective pt := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa [pt] using h

lemma continuous_dot (p : ℝ × ℝ) : Continuous (dot p) := by unfold dot; fun_prop

namespace Poly
variable (f : Poly)

lemma continuous_val (u : ℤ × ℤ) : Continuous (f.val u) := by
  unfold val; exact continuous_const.add (continuous_dot _)

lemma eval_le {u : ℤ × ℤ} (h : u ∈ f.A) (w : ℝ × ℝ) : f.eval w ≤ f.val u w :=
  Finset.inf'_le _ h

lemma mem_minSet {u : ℤ × ℤ} {w : ℝ × ℝ} :
    u ∈ f.minSet w ↔ u ∈ f.A ∧ ∀ v ∈ f.A, f.val u w ≤ f.val v w := by
  rw [minSet, Finset.mem_filter]
  refine and_congr_right fun h => ⟨fun e v hv => e ▸ f.eval_le hv w, fun k => ?_⟩
  exact le_antisymm (Finset.le_inf' _ _ k) (f.eval_le h w)

lemma minSet_subset (w : ℝ × ℝ) : f.minSet w ⊆ f.A := Finset.filter_subset _ _

lemma val_eq {u : ℤ × ℤ} {w : ℝ × ℝ} (h : u ∈ f.minSet w) : f.val u w = f.eval w :=
  (Finset.mem_filter.1 h).2

lemma lt_val {u : ℤ × ℤ} {w : ℝ × ℝ} (hu : u ∈ f.A) (h : u ∉ f.minSet w) :
    f.eval w < f.val u w :=
  lt_of_le_of_ne (f.eval_le hu w) fun e => h (Finset.mem_filter.2 ⟨hu, e.symm⟩)

lemma minSet_nonempty (w : ℝ × ℝ) : (f.minSet w).Nonempty := by
  obtain ⟨u, hu, h⟩ := Finset.exists_mem_eq_inf' f.ne fun u => f.val u w
  exact ⟨u, Finset.mem_filter.2 ⟨hu, h.symm⟩⟩

/-- The equations and strict inequalities that say `A_{w'} = T`. -/
lemma minSet_eq_iff {T : Finset (ℤ × ℤ)} (hT : T ⊆ f.A) {u₀ : ℤ × ℤ} (h₀ : u₀ ∈ T)
    (w : ℝ × ℝ) : f.minSet w = T ↔
      (∀ u ∈ T, f.val u w = f.val u₀ w) ∧ ∀ u ∈ f.A, u ∉ T → f.val u₀ w < f.val u w := by
  constructor
  · rintro rfl
    refine ⟨fun u hu => (f.val_eq hu).trans (f.val_eq h₀).symm, fun u hu h => ?_⟩
    rw [f.val_eq h₀]; exact f.lt_val hu h
  · rintro ⟨h, k⟩
    ext u
    rw [mem_minSet]
    constructor
    · rintro ⟨hu, m⟩
      by_contra n
      exact absurd (m u₀ (hT h₀)) (not_le.2 (k u hu n))
    · refine fun hu => ⟨hT hu, fun v hv => ?_⟩
      rw [h u hu]
      by_cases n : v ∈ T
      · rw [h v n]
      · exact (k v hv n).le

lemma mem_curve {w : ℝ × ℝ} : w ∈ f.curve ↔ ∃ u ∈ f.minSet w, ∃ v ∈ f.minSet w, u ≠ v := by
  change 1 < _ ↔ _
  exact Finset.one_lt_card

lemma not_mem_curve {w : ℝ × ℝ} (h : w ∉ f.curve) : ∃ u, f.minSet w = {u} := by
  refine Finset.card_eq_one.1 ?_
  have : ¬ 2 ≤ (f.minSet w).card := h
  have := (f.minSet_nonempty w).card_pos
  omega

end Poly

/-- Points of the hull as convex combinations, with weights that vanish outside `S`. -/
lemma mem_hull {S T : Finset (ℤ × ℤ)} (h : S ⊆ T) {p : ℝ × ℝ} : p ∈ hull S ↔
    ∃ l : ℤ × ℤ → ℝ, (∀ u, 0 ≤ l u) ∧ (∀ u ∉ S, l u = 0) ∧ ∑ u ∈ T, l u = 1 ∧
      ∑ u ∈ T, l u • pt u = p := by
  classical
  constructor
  · intro hp
    rw [hull, ← Finset.coe_image, Finset.mem_convexHull'] at hp
    obtain ⟨m, h0, h1, e⟩ := hp
    rw [Finset.sum_image fun _ _ _ _ k => pt_inj k] at h1 e
    refine ⟨fun u => if u ∈ S then m (pt u) else 0, fun u => ?_, fun u hu => by simp [hu], ?_, ?_⟩
    · dsimp only
      split_ifs with k
      · exact h0 _ (Finset.mem_image_of_mem _ k)
      · exact le_rfl
    · rw [← Finset.sum_subset h fun u _ k => by simp [k], ← h1]
      exact Finset.sum_congr rfl fun u k => by simp [k]
    · rw [← Finset.sum_subset h fun u _ k => by simp [k], ← e]
      exact Finset.sum_congr rfl fun u k => by simp [k]
  · rintro ⟨l, h0, hS, h1, rfl⟩
    rw [← Finset.sum_subset h fun u _ k => hS u k] at h1
    rw [← Finset.sum_subset h fun u _ k => by simp [hS u k]]
    exact (convex_convexHull ℝ _).sum_mem (fun u _ => h0 u) h1
      fun u hu => subset_convexHull ℝ _ ⟨u, hu, rfl⟩

lemma pt_mem_hull {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ} (h : u ∈ S) : pt u ∈ hull S :=
  subset_convexHull ℝ _ ⟨u, h, rfl⟩

lemma hull_mono {S T : Finset (ℤ × ℤ)} (h : S ⊆ T) : hull S ⊆ hull T :=
  convexHull_mono (Set.image_mono (by exact_mod_cast h))

lemma hull_compact (S : Finset (ℤ × ℤ)) : IsCompact (hull S) :=
  (S.finite_toSet.image pt).isCompact_convexHull (𝕜 := ℝ)

lemma convex_dot_eq (h : ℝ × ℝ) (c : ℝ) : Convex ℝ {p | dot p h = c} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq] at *
  rw [add_dot, smul_dot, smul_dot, hx, hy, ← add_mul, hab, one_mul]

lemma convex_dot_ge (h : ℝ × ℝ) (c : ℝ) : Convex ℝ {p | c ≤ dot p h} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [add_dot, smul_dot, smul_dot]
  have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

lemma dot_hull {S : Finset (ℤ × ℤ)} {h : ℝ × ℝ} {c : ℝ} (k : ∀ u ∈ S, dot (pt u) h = c) :
    ∀ p ∈ hull S, dot p h = c := by
  refine convexHull_min (𝕜 := ℝ) (t := {p | dot p h = c}) ?_ (convex_dot_eq h c)
  rintro _ ⟨u, hu, rfl⟩
  exact k u hu

lemma exists_perp {p h : ℝ × ℝ} (hh : h ≠ 0) (e : dot p h = 0) :
    ∃ r : ℝ, p = r • (-h.2, h.1) := by
  have n : 0 < h.1 ^ 2 + h.2 ^ 2 := by
    by_contra k
    have a : h.1 = 0 := by nlinarith [sq_nonneg h.1, sq_nonneg h.2]
    have b : h.2 = 0 := by nlinarith [sq_nonneg h.1, sq_nonneg h.2]
    exact hh (Prod.ext a b)
  refine ⟨(p.2 * h.1 - p.1 * h.2) / (h.1 ^ 2 + h.2 ^ 2), ?_⟩
  unfold dot at e
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]; field_simp; linear_combination h.1 * e
  · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linear_combination h.2 * e

/-- A set lies in a line exactly if some product `· h` with `h ≠ 0` is constant on it. -/
lemma collinear_iff {s : Set (ℝ × ℝ)} :
    Collinear ℝ s ↔ ∃ h : ℝ × ℝ, h ≠ 0 ∧ ∃ c, ∀ p ∈ s, dot p h = c := by
  constructor
  · intro k
    obtain ⟨p₀, v, k⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).1 k
    by_cases hv : v = 0
    · refine ⟨(1, 0), by simp, dot p₀ (1, 0), fun p hp => ?_⟩
      obtain ⟨r, rfl⟩ := k p hp
      simp [hv]
    · refine ⟨(-v.2, v.1), fun e => hv ?_, dot p₀ (-v.2, v.1), fun p hp => ?_⟩
      · simp only [Prod.mk_eq_zero, neg_eq_zero] at e; exact Prod.ext e.2 e.1
      · obtain ⟨r, rfl⟩ := k p hp
        simp [dot]; ring
  · rintro ⟨h, hh, c, k⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, h₀⟩
    · exact collinear_empty ℝ _
    refine (collinear_iff_exists_forall_eq_smul_vadd s).2 ⟨p₀, (-h.2, h.1), fun p hp => ?_⟩
    obtain ⟨r, e⟩ := exists_perp (p := p - p₀) hh (by rw [sub_dot, k p hp, k p₀ h₀, sub_self])
    exact ⟨r, by rw [← e]; simp⟩

/-- Sets contained in a line have the area `0`. -/
lemma volume_collinear {s : Set (ℝ × ℝ)} (h : Collinear ℝ s) : volume s = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine measure_mono_null (subset_affineSpan ℝ s) (Measure.addHaar_affineSubspace _ _ fun e => ?_)
  have k : Collinear ℝ (Set.univ : Set (ℝ × ℝ)) := by
    have := collinear_iff.1 h
    obtain ⟨v, hv, c, k⟩ := this
    refine collinear_iff.2 ⟨v, hv, c, fun p _ => ?_⟩
    have hp : p ∈ affineSpan ℝ s := e ▸ AffineSubspace.mem_top ℝ _ p
    refine affineSpan_induction hp k fun r u v' w hu hv' hw => ?_
    simp only [vsub_eq_sub, vadd_eq_add, add_dot, smul_dot, sub_dot, hu, hv', hw]; ring
  obtain ⟨v, hv, c, k⟩ := collinear_iff.1 k
  have a := k 0 trivial
  have b := k (1, 0) trivial
  have d := k (0, 1) trivial
  simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, one_mul, add_zero, zero_add] at a b d
  exact hv (Prod.ext (b.trans a.symm) (d.trans a.symm))

/-- A finite set with two elements on a line has a segment as its hull; the ends are the points
at which a product `· J h` is smallest and largest. -/
lemma ends_of_perp {S : Finset (ℤ × ℤ)} (h2 : 2 ≤ S.card) {h : ℝ × ℝ} (hh : h ≠ 0) {c : ℝ}
    (k : ∀ u ∈ S, dot (pt u) h = c) : ∃ u u', Ends S u u' ∧
      ∀ v ∈ S, dot (pt u) (-h.2, h.1) ≤ dot (pt v) (-h.2, h.1) ∧
        dot (pt v) (-h.2, h.1) ≤ dot (pt u') (-h.2, h.1) := by
  have ne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨u, hu, mu⟩ := S.exists_min_image (fun v => dot (pt v) (-h.2, h.1)) ne
  obtain ⟨u', hu', mu'⟩ := S.exists_max_image (fun v => dot (pt v) (-h.2, h.1)) ne
  have key : ∀ v ∈ S, ∀ v' ∈ S, dot (pt v) (-h.2, h.1) = dot (pt v') (-h.2, h.1) → v = v' := by
    intro v hv v' hv' e
    obtain ⟨r, er⟩ := exists_perp (p := pt v - pt v') hh
      (by rw [sub_dot, k v hv, k v' hv', sub_self])
    have q : r * dot (-h.2, h.1) (-h.2, h.1) = 0 := by
      rw [← smul_dot, ← er, sub_dot, e, sub_self]
    have : r = 0 := by
      rcases mul_eq_zero.1 q with q | q
      · exact q
      · exfalso; apply hh; simp only [dot] at q
        exact Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg h.1, sq_nonneg h.2])
          (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg h.1, sq_nonneg h.2])
    rw [this, zero_smul, sub_eq_zero] at er
    exact pt_inj er
  have lt : dot (pt u) (-h.2, h.1) < dot (pt u') (-h.2, h.1) := by
    refine lt_of_le_of_ne (mu u' hu') fun e => ?_
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 h2
    have := mu x hx; have := mu y hy; have := mu' x hx; have := mu' y hy
    exact xy (key x hx y hy (by linarith))
  refine ⟨u, u', ⟨hu, hu', fun e => lt.ne (by rw [e]), ?_⟩, fun v hv => ⟨mu v hv, mu' v hv⟩⟩
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_segment _ _))
    ((convex_convexHull ℝ _).segment_subset (pt_mem_hull hu) (pt_mem_hull hu'))
  rintro _ ⟨v, hv, rfl⟩
  have hv : v ∈ S := hv
  have h1 := mu v hv
  have h2 := mu' v hv
  set D := dot (pt u') (-h.2, h.1) - dot (pt u) (-h.2, h.1) with hD
  have pos : 0 < D := sub_pos.2 lt
  rw [segment_eq_image']
  refine ⟨(dot (pt v) (-h.2, h.1) - dot (pt u) (-h.2, h.1)) / D,
    ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).2 (by linarith)⟩, ?_⟩
  set t := (dot (pt v) (-h.2, h.1) - dot (pt u) (-h.2, h.1)) / D with ht
  obtain ⟨r, er⟩ := exists_perp (p := pt u + t • (pt u' - pt u) - pt v) hh (by
    rw [sub_dot, add_dot, smul_dot, sub_dot, k v hv, k u hu, k u' hu']; ring)
  have q : r * dot (-h.2, h.1) (-h.2, h.1) = 0 := by
    rw [← smul_dot, ← er, sub_dot, add_dot, smul_dot, sub_dot, ← hD, ht, div_mul_cancel₀ _ pos.ne']
    ring
  rcases mul_eq_zero.1 q with q | q
  · rw [q, zero_smul, sub_eq_zero] at er; exact er
  · exfalso; apply hh; simp only [dot] at q
    exact Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg h.1, sq_nonneg h.2])
      (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg h.1, sq_nonneg h.2])

lemma exists_ends {S : Finset (ℤ × ℤ)} (h2 : 2 ≤ S.card) (h : Collinear ℝ (hull S)) :
    ∃ u u', Ends S u u' := by
  obtain ⟨v, hv, c, k⟩ := collinear_iff.1 h
  obtain ⟨u, u', e, -⟩ := ends_of_perp h2 hv fun u hu => k _ (pt_mem_hull hu)
  exact ⟨u, u', e⟩

/-- On the hull of a set with the ends `u` and `u'`, every point is `u` plus a multiple of the
difference. -/
lemma Ends.param {S : Finset (ℤ × ℤ)} {u u' : ℤ × ℤ} (h : Ends S u u') {p : ℝ × ℝ}
    (hp : p ∈ hull S) : ∃ t ∈ Set.Icc (0 : ℝ) 1, p = pt u + t • (pt u' - pt u) := by
  rw [h.2.2.2, segment_eq_image'] at hp
  obtain ⟨t, ht, e⟩ := hp
  exact ⟨t, ht, e.symm⟩

lemma Ends.collinear {S : Finset (ℤ × ℤ)} {u u' : ℤ × ℤ} (h : Ends S u u') :
    Collinear ℝ (hull S) := by
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨pt u, pt u' - pt u, fun p hp => ?_⟩
  obtain ⟨t, -, e⟩ := h.param hp
  exact ⟨t, by rw [e, vadd_eq_add, add_comm]⟩

/-- The ends of a segment are determined up to their order. -/
lemma Ends.unique {S : Finset (ℤ × ℤ)} {u u' v v' : ℤ × ℤ} (h : Ends S u u') (k : Ends S v v') :
    v - v' = u - u' ∨ v - v' = -(u - u') := by
  obtain ⟨a, ha, ea⟩ := h.param (pt_mem_hull k.1)
  obtain ⟨b, hb, eb⟩ := h.param (pt_mem_hull k.2.1)
  obtain ⟨c, hc, ec⟩ := k.param (pt_mem_hull h.1)
  obtain ⟨d, hd, ed⟩ := k.param (pt_mem_hull h.2.1)
  have n : pt u' - pt u ≠ 0 := sub_ne_zero.2 fun e => h.2.2.1 (pt_inj e.symm)
  have e1 : (a + c * (b - a)) • (pt u' - pt u) = (0 : ℝ) • (pt u' - pt u) := by
    rw [ea, eb] at ec
    linear_combination (norm := module) -ec
  have e2 : (a + d * (b - a)) • (pt u' - pt u) = (1 : ℝ) • (pt u' - pt u) := by
    rw [ea, eb] at ed
    linear_combination (norm := module) -ed
  have e1 := smul_left_injective ℝ n e1
  have e2 := smul_left_injective ℝ n e2
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb; obtain ⟨c0, c1⟩ := hc; obtain ⟨d0, d1⟩ := hd
  have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    have e3 : (d - c) * (b - a) = 1 := by linear_combination e2 - e1
    rcases le_total a b with l | l
    · have : b - a = 1 := by nlinarith
      exact Or.inl ⟨by linarith, by linarith⟩
    · have : a - b = 1 := by nlinarith
      exact Or.inr ⟨by linarith, by linarith⟩
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have x : v = u := pt_inj (by rw [ea]; simp)
    have y : v' = u' := pt_inj (by rw [eb]; simp)
    rw [x, y]
  · right
    have x : v = u' := pt_inj (by rw [ea]; simp)
    have y : v' = u := pt_inj (by rw [eb]; simp)
    rw [x, y]; abel

lemma Ends.diff {S : Finset (ℤ × ℤ)} {u u' : ℤ × ℤ} (h : Ends S u u') :
    diff S = u - u' ∨ diff S = -(u - u') := by
  classical
  have ex : ∃ p : (ℤ × ℤ) × (ℤ × ℤ), Ends S p.1 p.2 := ⟨(u, u'), h⟩
  rw [PlaneCurve.diff, dite_eq_left ex]
  exact h.unique ex.choose_spec

lemma len_neg (s : ℤ × ℤ) : len (-s) = len s := by simp [len]

/-- The lattice length does not depend on the order of the ends. -/
lemma Ends.len {S : Finset (ℤ × ℤ)} {u u' : ℤ × ℤ} (h : Ends S u u') :
    PlaneCurve.len (PlaneCurve.diff S) = PlaneCurve.len (u - u') := by
  rcases h.diff with e | e <;> rw [e]
  exact len_neg _

lemma len_pos {s : ℤ × ℤ} (h : s ≠ 0) : 0 < len s := by
  refine Nat.pos_of_ne_zero fun e => h ?_
  rw [len, Int.gcd_eq_zero_iff] at e
  exact Prod.ext e.1 e.2

/-- Every nonzero integer vector is `ℓ d` with exactly one `ℓ ≥ 1` and one primitive `d`. -/
lemma exists_primitive {s : ℤ × ℤ} (h : s ≠ 0) :
    ∃ d, Primitive d ∧ s = (len s : ℤ) • d := by
  have p := len_pos h
  refine ⟨(s.1 / len s, s.2 / len s), Int.gcd_div_gcd_div_gcd p, ?_⟩
  ext
  · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
  · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm

lemma len_smul {d : ℤ × ℤ} (h : Primitive d) (l : ℤ) : len (l • d) = l.natAbs := by
  have := Int.gcd_mul_left l d.1 d.2
  simp only [Primitive, len] at h
  simpa [len, h] using this

lemma Primitive.ne_zero {d : ℤ × ℤ} (h : Primitive d) : d ≠ 0 := by
  rintro rfl; simp [Primitive, len] at h

/-- Two parallel vectors, the first of them primitive: the second is an integral multiple. -/
lemma Primitive.multiple {d s : ℤ × ℤ} (h : Primitive d) (e : d.1 * s.2 = d.2 * s.1) :
    ∃ l : ℤ, s = l • d := by
  obtain ⟨x, y, b⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
  refine ⟨x * s.1 + y * s.2, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]; linear_combination -s.1 * b - y * e
  · simp only [Prod.smul_snd, smul_eq_mul]; linear_combination -s.2 * b + x * e

namespace Poly
variable (f : Poly)

/-- Near `w` only exponents of `A_w` can be minimising. -/
lemma minSet_near (w : ℝ × ℝ) : ∀ᶠ w' in 𝓝 w, f.minSet w' ⊆ f.minSet w := by
  obtain ⟨u₀, h₀⟩ := f.minSet_nonempty w
  have : ∀ᶠ w' in 𝓝 w, ∀ u ∈ f.A, u ∉ f.minSet w → f.val u₀ w' < f.val u w' := by
    rw [Filter.eventually_all_finset]
    intro u hu
    by_cases h : u ∈ f.minSet w
    · simp [h]
    · have := (f.continuous_val u₀).continuousAt.eventually_lt (f.continuous_val u).continuousAt
        (f.val_eq h₀ ▸ f.lt_val hu h)
      exact this.mono fun _ k _ => k
  filter_upwards [this] with w' k u hu
  by_contra n
  exact absurd ((f.mem_minSet.1 hu).2 u₀ (f.minSet_subset w h₀))
    (not_le.2 (k u (f.minSet_subset w' hu) n))

lemma val_move (u : ℤ × ℤ) (w w' : ℝ × ℝ) : f.val u w' = f.val u w + dot (pt u) (w' - w) := by
  rw [dot_sub]; unfold val; ring

/-- Near a point that is not a vertex the curve is the line through `w` perpendicular to `Δ_w`,
and the set of minimising exponents is constant on it. -/
lemma near_edge {w : ℝ × ℝ} {u u' : ℤ × ℤ} (h : Ends (f.minSet w) u u') :
    ∀ᶠ w' in 𝓝 w, (w' ∈ f.curve ↔ dot (pt (u - u')) (w' - w) = 0) ∧
      (w' ∈ f.curve → f.minSet w' = f.minSet w) := by
  have par : ∀ v ∈ f.minSet w, ∃ t : ℝ, pt v = pt u + t • (pt u' - pt u) := fun v hv => by
    obtain ⟨t, -, e⟩ := h.param (pt_mem_hull hv); exact ⟨t, e⟩
  filter_upwards [f.minSet_near w] with w' sub
  have back : dot (pt (u - u')) (w' - w) = 0 → f.minSet w' = f.minSet w := by
    intro e
    have c : ∀ v ∈ f.minSet w, f.val v w' = f.val u w' := by
      intro v hv
      obtain ⟨t, et⟩ := par v hv
      rw [f.val_move v w, f.val_move u w, f.val_eq hv, f.val_eq h.1, et, add_dot, smul_dot, sub_dot]
      rw [pt_sub, sub_dot] at e
      linear_combination -t * e
    refine Finset.Subset.antisymm sub fun v hv => ?_
    obtain ⟨x, hx⟩ := f.minSet_nonempty w'
    rw [mem_minSet]
    refine ⟨f.minSet_subset w hv, fun y hy => ?_⟩
    rw [c v hv, ← c x (sub hx)]
    exact (f.mem_minSet.1 hx).2 y hy
  have forth : w' ∈ f.curve → dot (pt (u - u')) (w' - w) = 0 := by
    intro hw
    obtain ⟨x, hx, y, hy, xy⟩ := f.mem_curve.1 hw
    obtain ⟨s, es⟩ := par x (sub hx)
    obtain ⟨t, et⟩ := par y (sub hy)
    have st : s - t ≠ 0 := fun e => xy (pt_inj (by rw [es, et, sub_eq_zero.1 e]))
    have e := (f.val_eq hx).trans (f.val_eq hy).symm
    rw [f.val_move x w, f.val_move y w, f.val_eq (sub hx), f.val_eq (sub hy), es, et,
      add_dot, smul_dot, add_dot, smul_dot, sub_dot] at e
    rw [pt_sub, sub_dot]
    refine mul_left_cancel₀ st ?_
    linear_combination -e
  exact ⟨⟨forth, fun e => f.mem_curve.2 (by
    rw [back e]; exact ⟨u, h.1, u', h.2.1, h.2.2.1⟩)⟩, fun k => back (forth k)⟩

end Poly

end Arche.Lessons.TropicalGeometry.PlaneCurve
