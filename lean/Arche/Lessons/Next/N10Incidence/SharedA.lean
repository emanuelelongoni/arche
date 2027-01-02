import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! Oriented triangles in the plane `ℂ`, for `Triangles` and `LatticeTriangles`:
the determinant of two vectors, the three inequalities of a triangle, its inner points. -/

namespace Arche.Lessons.Next.N10Incidence.SharedA

open Set Filter Topology

/-- The determinant of two vectors. -/
def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Twice the signed area of `abc`; positive if `c` lies to the left of `ab`. -/
def ori (a b c : ℂ) : ℝ := cr (b - a) (c - a)

/-- unfold to coordinates -/
macro "coords" : tactic => `(tactic|
  simp only [ori, cr, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at *)

lemma ori_cyc (a b c : ℂ) : ori b c a = ori a b c := by coords; ring
lemma ori_cyc' (a b c : ℂ) : ori c a b = ori a b c := by coords; ring
lemma ori_swap (a b c : ℂ) : ori b a c = -ori a b c := by coords; ring
lemma ori_sum (a b c z : ℂ) : ori a b z + ori b c z + ori c a z = ori a b c := by coords; ring
@[simp] lemma ori_l (a b : ℂ) : ori a b a = 0 := by coords; ring
@[simp] lemma ori_r (a b : ℂ) : ori a b b = 0 := by coords; ring
@[simp] lemma ori_e (a b : ℂ) : ori a a b = 0 := by coords; ring

lemma ori_add_smul (a b z v : ℂ) (t : ℝ) :
    ori a b (z + t • v) = ori a b z + t * cr (b - a) v := by coords; ring

lemma ori_comb (a b x y : ℂ) {s t : ℝ} (h : s + t = 1) :
    ori a b (s • x + t • y) = s * ori a b x + t * ori a b y := by
  obtain rfl : s = 1 - t := by linarith
  coords; ring

lemma cr_self (u : ℂ) : cr u u = 0 := by coords; ring

lemma cr_I_pos {u : ℂ} (h : u ≠ 0) : 0 < cr u (Complex.I * u) := by
  have : cr u (Complex.I * u) = u.re ^ 2 + u.im ^ 2 := by simp [cr]; ring
  rw [this]
  by_contra hc
  exact h (Complex.ext (by simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im])
    (by simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im]))

lemma exists_smul {u v : ℂ} (hu : u ≠ 0) (h : cr u v = 0) : ∃ t : ℝ, v = t • u := by
  have hp : 0 < u.re ^ 2 + u.im ^ 2 := by
    have := cr_I_pos hu
    simp [cr] at this; nlinarith
  refine ⟨(u.re * v.re + u.im * v.im) / (u.re ^ 2 + u.im ^ 2), Complex.ext ?_ ?_⟩ <;>
    (coords; field_simp)
  · linear_combination (-u.im) * h
  · linear_combination u.re * h

lemma ne_of_ori {a b c : ℂ} (h : 0 < ori a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h

lemma ori_cont (a b : ℂ) : Continuous (ori a b) := by unfold ori cr; fun_prop

lemma convex_left (a b : ℂ) : Convex ℝ {z | 0 ≤ ori a b z} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq] at *
  rw [ori_comb _ _ _ _ hst]; positivity

lemma hull_left {X : Set ℂ} {a b : ℂ} (h : ∀ x ∈ X, 0 ≤ ori a b x) :
    ∀ x ∈ convexHull ℝ X, 0 ≤ ori a b x :=
  fun _ hx => convexHull_min (t := {z | 0 ≤ ori a b z}) h (convex_left a b) hx

lemma collinear_of {X : Set ℂ} {a b : ℂ} (hab : a ≠ b) (h : ∀ x ∈ X, ori a b x = 0) :
    Collinear ℝ X := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := exists_smul (sub_ne_zero.2 hab.symm) (h x hx)
  exact ⟨t, by rw [← ht]; simp⟩

lemma ori_of_collinear {X : Set ℂ} (h : Collinear ℝ X) {a b c : ℂ} (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) : ori a b c = 0 := by
  rw [collinear_iff_of_mem ha] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs⟩ := hv b hb
  obtain ⟨t, ht⟩ := hv c hc
  rw [hs, ht]; simp only [vadd_eq_add]; coords; ring

/-- A convex combination of three points of a convex set. -/
lemma comb3 {X : Set ℂ} (hX : Convex ℝ X) {a b c : ℂ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : r + s + t = 1) :
    r • a + s • b + t • c ∈ X := by
  have := hX.sum_mem (t := Finset.univ) (w := ![r, s, t]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

/-- The three weights of a point of the plane. -/
lemma weights {a b c : ℂ} (h : ori a b c ≠ 0) (z : ℂ) :
    z = (ori b c z / ori a b c) • a + (ori c a z / ori a b c) • b
      + (ori a b z / ori a b c) • c := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] <;> field_simp <;> (coords; ring)

/-- The closed triangle by its three inequalities. -/
lemma mem_tri {a b c : ℂ} (h : 0 < ori a b c) (z : ℂ) :
    z ∈ convexHull ℝ ({a, b, c} : Set ℂ) ↔ 0 ≤ ori a b z ∧ 0 ≤ ori b c z ∧ 0 ≤ ori c a z := by
  constructor
  · intro hz
    have e1 := ori_cyc a b c
    have e2 := ori_cyc' a b c
    refine ⟨hull_left ?_ z hz, hull_left ?_ z hz, hull_left ?_ z hz⟩ <;>
      · rintro x (rfl | rfl | rfl) <;> simp [e1, e2, h.le]
  · rintro ⟨h1, h2, h3⟩
    rw [weights h.ne' z]
    refine comb3 (convex_convexHull _ _) (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)) ?_ ?_ ?_ ?_
    · positivity
    · positivity
    · positivity
    · have := ori_sum a b c z; field_simp; linarith

/-- The points with three strict inequalities are inner points. -/
lemma mem_int {a b c z : ℂ} (h1 : 0 < ori a b z) (h2 : 0 < ori b c z)
    (h3 : 0 < ori c a z) : z ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) := by
  have h : 0 < ori a b c := by rw [← ori_sum a b c z]; positivity
  rw [mem_interior]
  refine ⟨{z | 0 < ori a b z} ∩ ({z | 0 < ori b c z} ∩ {z | 0 < ori c a z}), ?_, ?_, h1, h2, h3⟩
  · rintro x ⟨h1, h2, h3⟩
    exact (mem_tri h x).2 ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
  · exact (isOpen_lt continuous_const (ori_cont _ _)).inter
      ((isOpen_lt continuous_const (ori_cont _ _)).inter
        (isOpen_lt continuous_const (ori_cont _ _)))

/-- From an inner point one can go a little in each direction. -/
lemma int_step {X : Set ℂ} {z : ℂ} (hz : z ∈ interior X) (v : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ X := by
  have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 (z + (0 : ℝ) • v)) :=
    (by fun_prop : Continuous fun t : ℝ => z + t • v).tendsto 0
  rw [zero_smul, add_zero] at hc
  exact nhdsWithin_le_nhds (hc.eventually (mem_interior_iff_mem_nhds.1 hz))

/-- An inner point of a set to the left of `ab` lies strictly to the left. -/
lemma int_left {X : Set ℂ} {a b z : ℂ} (hab : a ≠ b) (h : ∀ x ∈ X, 0 ≤ ori a b x)
    (hz : z ∈ interior X) : 0 < ori a b z := by
  obtain ⟨t, ht, h0⟩ :=
    ((int_step hz (-(Complex.I * (b - a)))).and self_mem_nhdsWithin).exists
  have h1 := h _ ht
  rw [ori_add_smul] at h1
  have h2 := cr_I_pos (sub_ne_zero.2 hab.symm)
  have h3 : cr (b - a) (-(Complex.I * (b - a))) = - cr (b - a) (Complex.I * (b - a)) := by
    simp [cr]; ring
  rw [h3] at h1
  have : (0 : ℝ) < t := h0
  nlinarith [mul_pos this h2]

lemma int_tri {a b c z : ℂ} (h : 0 < ori a b c)
    (hz : z ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ))) :
    0 < ori a b z ∧ 0 < ori b c z ∧ 0 < ori c a z := by
  obtain ⟨n1, n2, n3⟩ := ne_of_ori h
  exact ⟨int_left n1 (fun x hx => ((mem_tri h x).1 hx).1) hz,
    int_left n2 (fun x hx => ((mem_tri h x).1 hx).2.1) hz,
    int_left n3 (fun x hx => ((mem_tri h x).1 hx).2.2) hz⟩

/-- `ori` stays positive for a short time. -/
lemma pos_step {a b z v : ℂ} (h : 0 < ori a b z ∨ (ori a b z = 0 ∧ 0 < cr (b - a) v)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ori a b (z + t • v) := by
  rcases h with h | ⟨h, h'⟩
  · have hc : Tendsto (fun t : ℝ => ori a b (z + t • v)) (𝓝 0) (𝓝 (ori a b (z + (0 : ℝ) • v))) :=
      ((ori_cont a b).comp (by fun_prop : Continuous fun t : ℝ => z + t • v)).tendsto 0
    rw [zero_smul, add_zero] at hc
    exact nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds h))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : (0 : ℝ) < t := ht
    rw [ori_add_smul, h]; positivity

/-- Three corners not on one line: the corner set of a triangle. -/
def IsTri (T : Finset ℂ) : Prop := T.card = 3 ∧ ¬ Collinear ℝ (T : Set ℂ)

lemma isTri_of {a b c : ℂ} (h : 0 < ori a b c) : IsTri {a, b, c} := by
  obtain ⟨n1, n2, n3⟩ := ne_of_ori h
  refine ⟨Finset.card_eq_three.2 ⟨a, b, c, n1, n3.symm, n2, rfl⟩, fun hc => h.ne' ?_⟩
  exact ori_of_collinear hc (by simp) (by simp) (by simp)

lemma IsTri.orient {T : Finset ℂ} (h : IsTri T) :
    ∃ a b c, T = {a, b, c} ∧ 0 < ori a b c := by
  obtain ⟨a, b, c, hab, -, -, rfl⟩ := Finset.card_eq_three.1 h.1
  have h0 : ori a b c ≠ 0 := fun h0 => h.2 (collinear_of hab (by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [h0]))
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · exact ⟨b, a, c, by ext; simp; tauto, by rw [ori_swap]; linarith⟩
  · exact ⟨a, b, c, rfl, h1⟩

lemma rot (a b c : ℂ) : ({a, b, c} : Finset ℂ) = {b, c, a} := by ext; simp; tauto
lemma rot_set (a b c : ℂ) : ({a, b, c} : Set ℂ) = {b, c, a} := by ext; simp; tauto

lemma IsTri.orient_at {T : Finset ℂ} (h : IsTri T) {p : ℂ} (hp : p ∈ T) :
    ∃ b c, T = {p, b, c} ∧ 0 < ori p b c := by
  obtain ⟨a, b, c, rfl, h0⟩ := h.orient
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨b, c, rfl, h0⟩
  · exact ⟨c, a, rot _ _ _, by rwa [ori_cyc]⟩
  · exact ⟨a, b, by rw [← rot], by rwa [ori_cyc']⟩

lemma coe3 (a b c : ℂ) : ((({a, b, c} : Finset ℂ)) : Set ℂ) = {a, b, c} := by simp

/-- The closed triangle with the corners `T`. -/
noncomputable abbrev hull (T : Finset ℂ) : Set ℂ := convexHull ℝ (T : Set ℂ)

lemma mem_hull {T : Finset ℂ} {x : ℂ} (h : x ∈ T) : x ∈ hull T := subset_convexHull _ _ h

lemma hull_closed (T : Finset ℂ) : IsClosed (hull T) :=
  (T.finite_toSet.isCompact_convexHull ℝ).isClosed

/-- Two segments of one line that overlap, and no end of one inside the other, are equal. -/
lemma seg_eq {S : Finset ℂ} {a b a' b' : ℂ} {α β r : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ha' : a' ∈ S)
    (hb' : b' ∈ S) (h1 : a' = a + α • (b - a)) (h2 : b' = a + β • (b - a))
    (hr : 0 < r) (hr1 : r < 1) (hα : α < r) (hβ : r < β)
    (e : ∀ t : ℝ, 0 < t → t < 1 → a + t • (b - a) ∉ S)
    (e' : ∀ t : ℝ, 0 < t → t < 1 → a' + t • (b' - a') ∉ S) : a' = a ∧ b' = b := by
  have hd : 0 < β - α := by linarith
  have hα0 : α ≤ 0 := by
    by_contra h; exact e α (not_le.1 h) (by linarith) (h1 ▸ ha')
  have hβ1 : 1 ≤ β := by
    by_contra h; exact e β (by linarith) (not_le.1 h) (h2 ▸ hb')
  have hgen : ∀ s : ℝ, a' + ((s - α) / (β - α)) • (b' - a') = a + s • (b - a) := by
    intro s
    rw [h1, h2]
    apply Complex.ext <;> coords <;> field_simp <;> ring
  have hα' : α = 0 := by
    by_contra h
    have : α < 0 := lt_of_le_of_ne hα0 h
    refine e' ((0 - α) / (β - α)) (div_pos (by linarith) hd) ((div_lt_one hd).2 (by linarith)) ?_
    rw [hgen 0]; simpa using ha
  have hβ' : β = 1 := by
    by_contra h
    have : 1 < β := lt_of_le_of_ne hβ1 (Ne.symm h)
    refine e' ((1 - α) / (β - α)) (div_pos (by linarith) hd) ((div_lt_one hd).2 (by linarith)) ?_
    rw [hgen 1]; simpa using hb
  subst hα' hβ'
  simp [h1, h2]

/-- A division of `S`: triangles with corners in `S` and no further point of `S`, with disjoint
interiors, that fill the convex hull of `S`. A triangle is given by the set of its corners. -/
structure IsDivision (S : Finset ℂ) (D : Finset (Finset ℂ)) : Prop where
  corners : ∀ T ∈ D, T ⊆ S ∧ IsTri T
  empty : ∀ T ∈ D, ∀ x ∈ S, x ∈ hull T → x ∈ T
  disj : ∀ T ∈ D, ∀ T' ∈ D, T ≠ T' → Disjoint (interior (hull T)) (interior (hull T'))
  fill : ⋃ T ∈ D, hull T = hull S

variable {S : Finset ℂ} {D : Finset (Finset ℂ)}

lemma IsDivision.sub (hD : IsDivision S D) {T : Finset ℂ} (hT : T ∈ D) : hull T ⊆ hull S := by
  rw [← hD.fill]
  exact subset_biUnion_of_mem (u := fun T => hull T) hT

/-- Going from `M` in a direction that stays in the hull, one enters a triangle at `M`. -/
lemma IsDivision.enter (hD : IsDivision S D) {M y : ℂ} (hM : M ∈ hull S) {ε : ℝ} (hε : 0 < ε)
    (hy : M + ε • y ∈ hull S) : ∃ T ∈ D, M ∈ hull T ∧ ∃ t : ℝ, 0 < t ∧ M + t • y ∈ hull T := by
  by_contra! hc
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ T ∈ D, M + t • y ∉ hull T := by
    rw [Filter.eventually_all_finset]
    intro T hT
    by_cases hMT : M ∈ hull T
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hc T hT hMT t ht
    · have : M ∈ interior (hull T)ᶜ := by
        rw [(hull_closed T).isOpen_compl.interior_eq]; exact hMT
      exact int_step this y
  obtain ⟨t, ⟨ht, ht0⟩, htε⟩ := ((hev.and self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (gt_mem_nhds hε))).exists
  have ht0' : (0 : ℝ) < t := ht0
  have hmem : M + t • y ∈ hull S := by
    have := convex_convexHull ℝ (S : Set ℂ) hM hy (a := 1 - t / ε) (b := t / ε)
      (by rw [sub_nonneg, div_le_one hε]; exact htε.le) (by positivity) (by ring)
    convert this using 1
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hε.ne', ← add_assoc, ← add_smul]; simp
  rw [← hD.fill] at hmem
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨T, hT, h⟩ := hmem
  exact ht T hT h

end Arche.Lessons.Next.N10Incidence.SharedA
