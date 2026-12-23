import Arche.Lessons.RiemannSurfaces.RiemannHurwitzTriangles
import Arche.Lessons.RiemannSurfaces.Functions

/-! The sphere divided into the eight triangles of an octahedron with the vertices `0`, `∞`, `±1`,
`±i`; its Euler number is `2`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzOctahedron
noncomputable section
open Set Filter Topology
open Shared Functions RiemannHurwitzTriangles

/-- The size `|Re z| + |Im z|`. -/
def size (z : ℂ) : ℝ := |z.re| + |z.im|

lemma size_nonneg (z : ℂ) : 0 ≤ size z := by unfold size; positivity
lemma size_cont : Continuous size := by unfold size; fun_prop
lemma size_zero {z : ℂ} : size z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := abs_nonneg z.re
    have h2 := abs_nonneg z.im
    unfold size at h
    exact Complex.ext (abs_eq_zero.mp (by linarith)) (abs_eq_zero.mp (by linarith))
  · rintro rfl; simp [size]
lemma size_smul (r : ℝ) (z : ℂ) : size (r * z) = |r| * size z := by
  simp [size, abs_mul, mul_add]

/-- The reflection in the unit square. -/
def J (z : ℂ) : OnePoint ℂ := if z = 0 then OnePoint.infty else (((size z)⁻¹ ^ 2 : ℝ) * z : ℂ)

lemma J_ne {z : ℂ} (h : z ≠ 0) : J z = (((size z)⁻¹ ^ 2 : ℝ) * z : ℂ) := ite_eq_right h

lemma J_cont : Continuous J := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z = 0
  · subst h
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have e : J 0 = OnePoint.infty := ite_eq_left rfl
    rw [e]
    have t : Tendsto (fun z : ℂ => (((size z)⁻¹ ^ 2 : ℝ) * z : ℂ)) (𝓝[≠] 0) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have k : Tendsto (fun z : ℂ => (4 * ‖z‖)⁻¹) (𝓝[≠] 0) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have : Continuous fun z : ℂ => 4 * ‖z‖ := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have : 0 < ‖z‖ := norm_pos_iff.mpr hz
          exact mem_Ioi.mpr (by positivity)
      refine tendsto_atTop_mono' _ ?_ k
      filter_upwards [self_mem_nhdsWithin] with z hz
      have n0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have s0 : 0 < size z := lt_of_le_of_ne (size_nonneg z) fun h => hz (size_zero.mp h.symm)
      have le : size z ≤ 2 * ‖z‖ := by
        unfold size; linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, ← div_eq_inv_mul,
        ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (OnePoint.tendsto_coe_infty.comp t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (J_ne hz).symm
  · have c : ContinuousAt (fun z : ℂ => (((size z)⁻¹ ^ 2 : ℝ) * z : ℂ)) z := by
      have := size_cont.continuousAt (x := z)
      have s0 : size z ≠ 0 := fun e => h (size_zero.mp e)
      exact (Complex.continuous_ofReal.continuousAt.comp ((this.inv₀ s0).pow 2)).mul continuousAt_id
    refine (OnePoint.continuous_coe.continuousAt.comp c).congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    exact (J_ne hw).symm

open scoped Classical in
/-- The reflection on the whole sphere is defined by the same formula. -/
def J' (y : OnePoint ℂ) : ℂ := if y = OnePoint.infty then 0 else ((size (toC y))⁻¹ ^ 2 : ℝ) * toC y

lemma size_J {z : ℂ} : size (((size z)⁻¹ ^ 2 : ℝ) * z) = (size z)⁻¹ := by
  rw [size_smul, abs_of_nonneg (by positivity)]
  by_cases h : size z = 0
  · simp [h]
  · field_simp

lemma J'_J (z : ℂ) : J' (J z) = z := by
  by_cases h : z = 0
  · simp [h, J, J']
  · have s0 : size z ≠ 0 := fun e => h (size_zero.mp e)
    rw [J_ne h, J', ite_eq_right (OnePoint.coe_ne_infty _), toC_coe, size_J, inv_inv, ← mul_assoc,
      ← Complex.ofReal_mul]
    rw [show (size z ^ 2 * (size z)⁻¹ ^ 2) = 1 by field_simp]
    simp

lemma J_J' {y : OnePoint ℂ} (h0 : y ≠ ((0 : ℂ) : OnePoint ℂ)) : J (J' y) = y := by
  by_cases h : y = OnePoint.infty
  · simp [h, J, J']
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
    have hz : z ≠ 0 := fun e => h0 (by rw [e])
    have s0 : size z ≠ 0 := fun e => hz (size_zero.mp e)
    have n : (((size z)⁻¹ ^ 2 : ℝ) * z : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ hz
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [J', ite_eq_right h, toC_coe, J_ne n, size_J, inv_inv, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show (size z ^ 2 * (size z)⁻¹ ^ 2) = 1 by field_simp]
    simp

/-- The flat triangle with the corners `0`, `±1`, `±i`. -/
def flat (σ : ℤˣ × ℤˣ) (x : Tri) : ℂ := ⟨(σ.1 : ℤ) * x.1 1, (σ.2 : ℤ) * x.1 2⟩

lemma unit_abs (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma flat_size (σ) (x : Tri) : size (flat σ x) = 1 - x.1 0 := by
  have := x.2.2
  rw [Fin.sum_univ_three] at this
  simp only [size, flat, abs_mul, unit_abs, one_mul, abs_of_nonneg (x.2.1 _)]
  linarith

lemma flat_cont (σ) : Continuous (flat σ) := by
  have : flat σ = fun x : Tri => (((σ.1 : ℤ) * x.1 1 : ℝ) : ℂ) + (((σ.2 : ℤ) * x.1 2 : ℝ) : ℂ) * Complex.I := by
    ext x; exact (Complex.re_add_im (flat σ x)).symm
  rw [this]
  have h (i : Fin 3) : Continuous fun x : Tri => x.1 i := (continuous_apply i).comp continuous_subtypeVal
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (h 1))).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (h 2))).mul continuous_const)

lemma flat_inj (σ) : Function.Injective (flat σ) := by
  intro x y h
  have u (a : ℤˣ) : ((a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast a.ne_zero
  have h1 := mul_left_cancel₀ (u _) (congrArg Complex.re h)
  have h2 := mul_left_cancel₀ (u _) (congrArg Complex.im h)
  have h0 := congrArg size h
  rw [flat_size, flat_size] at h0
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change x.1 0 = y.1 0; linarith
  · exact h1
  · exact h2

/-- The label of a point: the signs of the coordinates, and inside, on or outside the square. -/
abbrev Label := SignType × SignType × SignType

def lab (z : ℂ) : Label := (SignType.sign z.re, SignType.sign z.im, SignType.sign (size z - 1))

open scoped Classical in
/-- The label on the sphere. -/
def L (y : OnePoint ℂ) : Label := if y = OnePoint.infty then (0, 0, 1) else lab (toC y)

/-- The number of corners of the face with a given label. -/
def dim (l : Label) : ℕ :=
  (if l.1 ≠ 0 then 1 else 0) + (if l.2.1 ≠ 0 then 1 else 0) + if l.2.2 ≠ 0 then 1 else 0

lemma sign_unit (u : ℤˣ) {r : ℝ} (h : 0 ≤ r) :
    SignType.sign ((u : ℤ) * r) = if r = 0 then 0 else SignType.sign (((u : ℤ) : ℝ)) := by
  split
  · next h => simp [h]
  · next h' => rw [sign_mul, sign_pos (lt_of_le_of_ne h (Ne.symm h')), mul_one]

lemma lab_flat (σ) (x : Tri) : lab (flat σ x) =
    (if x.1 1 = 0 then 0 else SignType.sign (((σ.1 : ℤ) : ℝ)),
      if x.1 2 = 0 then 0 else SignType.sign (((σ.2 : ℤ) : ℝ)), if x.1 0 = 0 then 0 else -1) := by
  rw [lab, flat_size]
  refine Prod.ext (sign_unit _ (x.2.1 1)) (Prod.ext (sign_unit _ (x.2.1 2)) ?_)
  change SignType.sign (1 - x.1 0 - 1) = if x.1 0 = 0 then 0 else -1
  split
  · next h => simp [h]
  · next h => exact sign_neg (by have := lt_of_le_of_ne (x.2.1 0) (Ne.symm h); linarith)

/-- The eight triangles. -/
def tr (t : (ℤˣ × ℤˣ) × Bool) (x : Tri) : OnePoint ℂ :=
  if t.2 then J (flat t.1 x) else (flat t.1 x : OnePoint ℂ)

/-- Change of the last sign. -/
def turn (l : Label) : Label := (l.1, l.2.1, -l.2.2)

lemma L_J (z : ℂ) : L (J z) = turn (lab z) := by
  by_cases h : z = 0
  · subst h; simp [J, L, turn, lab, size]
  · have s0 : 0 < size z := lt_of_le_of_ne (size_nonneg z) fun e => h (size_zero.mp e.symm)
    rw [J_ne h, L, ite_eq_right (OnePoint.coe_ne_infty _), toC_coe, lab, lab, turn, size_J]
    have p : 0 < (size z)⁻¹ ^ 2 := by positivity
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Complex.re_ofReal_mul, sign_mul, sign_pos p, one_mul]
    · change SignType.sign (((((size z)⁻¹ ^ 2 : ℝ) : ℂ) * z).im) = _
      rw [Complex.im_ofReal_mul, sign_mul, sign_pos p, one_mul]
    · change SignType.sign ((size z)⁻¹ - 1) = - SignType.sign (size z - 1)
      rw [← Left.sign_neg, show (size z)⁻¹ - 1 = (size z)⁻¹ * (-(size z - 1)) by field_simp; ring,
        sign_mul, sign_pos (inv_pos.mpr s0), one_mul]

lemma L_tr (t) (x : Tri) : L (tr t x) = if t.2 then turn (lab (flat t.1 x)) else lab (flat t.1 x) := by
  unfold tr
  split
  · exact L_J _
  · rw [L, ite_eq_right (OnePoint.coe_ne_infty _), toC_coe]

lemma sign_ne (u : ℤˣ) : SignType.sign (((u : ℤ) : ℝ)) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma dim_tr (t) (x : Tri) : dim (L (tr t x)) = (supp x).card := by
  have a : dim (lab (flat t.1 x)) = (supp x).card := by
    rw [lab_flat, supp, Finset.card_filter, Fin.sum_univ_three]
    by_cases h0 : x.1 0 = 0 <;> by_cases h1 : x.1 1 = 0 <;> by_cases h2 : x.1 2 = 0 <;>
      simp [dim, h0, h1, h2]
  have b (l) : dim (turn l) = dim l := by revert l; decide
  rw [L_tr]
  split
  · rw [b, a]
  · exact a

/-- A point inside or on the square with the label of a point of a flat triangle lies on the
triangle, on the same face. -/
lemma flat_back (σ) (x : Tri) (z : ℂ) (h : lab z = lab (flat σ x)) :
    ∃ w, supp w = supp x ∧ flat σ w = z := by
  have hs := h
  rw [lab_flat] at h
  have h1 : SignType.sign z.re = _ := congrArg Prod.fst h
  have h2 : SignType.sign z.im = _ := congrArg (fun l => l.2.1) h
  have h3 : SignType.sign (size z - 1) = _ := congrArg (fun l => l.2.2) h
  have le : size z ≤ 1 := by
    by_contra hn
    rw [sign_pos (by linarith)] at h3
    dsimp only at h3
    split at h3 <;> exact absurd h3 (by decide)
  have key (u : ℤˣ) (a r : ℝ) (h : SignType.sign a = if r = 0 then 0 else SignType.sign ((u : ℤ) : ℝ)) :
      (u : ℤ) * |a| = a ∧ (|a| = 0 ↔ r = 0) := by
    split at h
    · next h' => rw [sign_eq_zero_iff] at h; simp [h, h']
    · next h' =>
      rcases Int.units_eq_one_or u with rfl | rfl
      · have : 0 < a := by simpa [sign_eq_one_iff] using h
        simp [abs_of_pos this, this.ne', h']
      · have : a < 0 := by simpa [sign_eq_neg_one_iff] using h
        simp [abs_of_neg this, this.ne, h']
  obtain ⟨a1, b1⟩ := key _ _ _ h1
  obtain ⟨a2, b2⟩ := key _ _ _ h2
  have b0 : 1 - size z = 0 ↔ x.1 0 = 0 := by
    dsimp only at h3
    split at h3
    · next h' => rw [sign_eq_zero_iff] at h3; exact ⟨fun _ => h', fun _ => by linarith⟩
    · next h' =>
      have : size z - 1 < 0 := sign_eq_neg_one_iff.mp h3
      exact ⟨fun e => by linarith, fun e => absurd e h'⟩
  refine ⟨⟨![1 - size z, |z.re|, |z.im|], fun i => ?_, ?_⟩, ?_, Complex.ext a1 a2⟩
  · fin_cases i
    · exact sub_nonneg.mpr le
    · exact abs_nonneg z.re
    · exact abs_nonneg z.im
  · rw [Fin.sum_univ_three]
    change 1 - size z + |z.re| + |z.im| = 1
    unfold size; ring
  · ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
    fin_cases i
    · exact b0
    · exact b1
    · exact b2

lemma turn_turn (l) : turn (turn l) = l := by simp [turn]

/-- The open faces are the sets of the points with a given label. -/
lemma face_label (t) (x : Tri) : tr t '' face (supp x) = {y | L y = L (tr t x)} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have k i : w.1 i = 0 ↔ x.1 i = 0 := by
      have := congrArg (i ∈ ·) (show supp w = supp x from hw)
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
      exact not_iff_not.mp this
    simp only [mem_ofPred_eq, L_tr, lab_flat, k]
  · intro h
    rw [mem_ofPred_eq] at h
    by_cases ht : t.2 = true
    · have e0 : y ≠ ((0 : ℂ) : OnePoint ℂ) := by
        rintro rfl
        rw [L_tr, ite_eq_left ht, L, ite_eq_right (OnePoint.coe_ne_infty _), toC_coe] at h
        have := congrArg (fun l => (turn l).2.2) h
        simp only [turn_turn, lab_flat] at this
        have k : SignType.sign (size 0 - 1) = -1 := by simp [size]
        simp only [turn, lab, k] at this
        split at this <;> exact absurd this (by decide)
      have : lab (J' y) = lab (flat t.1 x) := by
        rw [← turn_turn (lab (J' y)), ← L_J, J_J' e0, h, L_tr, ite_eq_left ht, turn_turn]
      obtain ⟨w, hw, e⟩ := flat_back _ _ _ this
      exact ⟨w, hw, by rw [tr, ite_eq_left ht, e, J_J' e0]⟩
    · rw [L_tr, ite_eq_right ht, L] at h
      split at h
      · have := congrArg (fun l => l.2.2) h
        simp only [lab_flat] at this
        split at this <;> exact absurd this (by decide)
      · next hy =>
        obtain ⟨w, hw, e⟩ := flat_back _ _ _ h
        exact ⟨w, hw, by rw [tr, ite_eq_right ht, e, coe_toC hy]⟩

/-- The sphere as an octahedron. -/
def octa : Triangulation (OnePoint ℂ) where
  T := (ℤˣ × ℤˣ) × Bool
  finite := inferInstance
  φ := tr
  cont t := by
    unfold tr
    split
    · exact J_cont.comp (flat_cont _)
    · exact OnePoint.continuous_coe.comp (flat_cont _)
  inj t x y h := by
    unfold tr at h
    split at h
    · exact flat_inj _ (by rw [← J'_J (flat t.1 x), h, J'_J])
    · exact flat_inj _ (OnePoint.coe_injective h)
  cover y := by
    -- a point of a flat triangle for each point of the square
    have cov (z : ℂ) (h : size z ≤ 1) : ∃ σ x, flat σ x = z := by
      have sg (a : ℝ) : ∃ u : ℤˣ, (u : ℤ) * |a| = a := by
        rcases le_total 0 a with h | h
        · exact ⟨1, by simp [abs_of_nonneg h]⟩
        · exact ⟨-1, by simp [abs_of_nonpos h]⟩
      obtain ⟨u, hu⟩ := sg z.re
      obtain ⟨v, hv⟩ := sg z.im
      refine ⟨(u, v), ⟨![1 - size z, |z.re|, |z.im|], fun i => ?_, ?_⟩, Complex.ext hu hv⟩
      · fin_cases i
        · exact sub_nonneg.mpr h
        · exact abs_nonneg z.re
        · exact abs_nonneg z.im
      · rw [Fin.sum_univ_three]
        change 1 - size z + |z.re| + |z.im| = 1
        unfold size; ring
    by_cases h : ∃ z : ℂ, y = z ∧ size z ≤ 1
    · obtain ⟨z, rfl, hz⟩ := h
      obtain ⟨σ, x, e⟩ := cov z hz
      exact ⟨(σ, false), x, by simp [tr, e]⟩
    · have e0 : y ≠ ((0 : ℂ) : OnePoint ℂ) := fun e => h ⟨0, e, by simp [size]⟩
      have : size (J' y) ≤ 1 := by
        rw [J']
        split
        · simp [size]
        · next hy =>
          rw [size_J]
          have : 1 < size (toC y) := by
            by_contra hn; exact h ⟨toC y, (coe_toC hy).symm, not_lt.mp hn⟩
          exact inv_le_one_of_one_le₀ this.le
      obtain ⟨σ, x, e⟩ := cov _ this
      exact ⟨(σ, true), x, by simp [tr, e, J_J' e0]⟩
  meet t t' x x' h := by
    rw [← dim_tr t, ← dim_tr t', face_label, face_label, h]
    exact ⟨rfl, rfl⟩
  distinct t t' x x' h hx := by
    have hx' : supp x' = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, ← dim_tr t', ← h, dim_tr, hx, Finset.card_univ]
    have ne (x : Tri) (hx : supp x = Finset.univ) (i) : x.1 i ≠ 0 := by
      have : i ∈ supp x := hx ▸ Finset.mem_univ i
      simpa [supp] using this
    have e := congrArg L h
    have inj (u v : ℤˣ) (h : SignType.sign (((u : ℤ) : ℝ)) = SignType.sign (((v : ℤ) : ℝ))) :
        u = v := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp_all
    rw [L_tr, L_tr, lab_flat, lab_flat] at e
    simp only [ne x hx, ne x' hx', ite_false, turn] at e
    obtain ⟨⟨a, b⟩, c⟩ := t
    obtain ⟨⟨a', b'⟩, c'⟩ := t'
    cases c <;> cases c' <;> simp only [ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq] at e
    · rw [inj _ _ e.1, inj _ _ e.2.1]
    · exact absurd e.2.2 (by decide)
    · exact absurd e.2.2 (by decide)
    · rw [inj _ _ e.1, inj _ _ e.2.1]

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzOctahedron
