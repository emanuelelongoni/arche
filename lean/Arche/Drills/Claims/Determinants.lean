import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/determinant.yaml` assert. -/

namespace Arche.Drills.Claims.Determinants

open MeasureTheory

/-! ### Areas on squared paper -/

/-- The triangle with the corners `(0,0)`, `(4,0)`, `(0,4)`. -/
def triangle : Set (ℝ × ℝ) := convexHull ℝ {(0, 0), (4, 0), (0, 4)}

/-- The triangle described by inequalities. -/
theorem mem_triangle (p : ℝ × ℝ) : p ∈ triangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4 := by
  constructor
  · intro h
    refine convexHull_min (t := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4}) ?_ ?_ h
    · rintro q (rfl | rfl | rfl) <;> norm_num
    · rintro x ⟨h1, h2, h3⟩ y ⟨k1, k2, k3⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      refine ⟨by positivity, by positivity, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left k3 hb]
  · rintro ⟨h1, h2, h3⟩
    have hc := convex_convexHull ℝ ({(0, 0), (4, 0), (0, 4)} : Set (ℝ × ℝ))
    have hs := subset_convexHull ℝ ({(0, 0), (4, 0), (0, 4)} : Set (ℝ × ℝ))
    have := hc.sum_mem (t := Finset.univ) (w := ![1 - p.1 / 4 - p.2 / 4, p.1 / 4, p.2 / 4])
      (z := ![(0, 0), (4, 0), (0, 4)])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_succ])
      (by intro i _; fin_cases i <;> exact hs (by simp))
    rw [Fin.sum_univ_three] at this
    simpa [triangle] using this

/-- The points inside the triangle. -/
theorem mem_interior_triangle (p : ℝ × ℝ) :
    p ∈ interior triangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 4 := by
  have h : triangle = Prod.fst ⁻¹' Set.Ici 0 ∩ (Prod.snd ⁻¹' Set.Ici 0 ∩
      (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 4) := by
    ext p
    exact mem_triangle p
  have ho : IsOpenMap (fun p : ℝ × ℝ => p.1 + p.2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).isOpenMap
      fun x => ⟨(x, 0), by simp⟩
  rw [h, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← ho.preimage_interior_eq_interior_preimage continuous_add, interior_Ici, interior_Iic]
  rfl

/-- The triangle is closed. -/
theorem isClosed_triangle : IsClosed triangle :=
  Set.Finite.isClosed_convexHull ℝ (by simp)

/-- Assignment `squared-paper`, its note, the area. The triangle with the corners `(0,0)`, `(4,0)`,
`(0,4)` has the area `8`, and this is half of the determinant of its two sides at `(0,0)`. -/
theorem triangle_area : volume triangle = 8 ∧ (!![4, 0; 0, 4] : Matrix _ _ ℝ).det / 2 = 8 := by
  refine ⟨?_, by norm_num [Matrix.det_fin_two]⟩
  rw [Measure.volume_eq_prod, Measure.prod_apply isClosed_triangle.measurableSet]
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' triangle) =
      (Set.Icc (0 : ℝ) 4).indicator (fun x => ENNReal.ofReal (4 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 4
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' triangle = Set.Icc 0 (4 - x) by
        ext y
        simp only [Set.mem_preimage, mem_triangle, Set.mem_Icc]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩,
        Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' triangle = ∅ by
        ext y
        simp only [Set.mem_preimage, mem_triangle, Set.mem_empty_iff_false, iff_false]
        exact fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩, measure_empty]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun x : ℝ => 4 - x).integrableOn_Icc)
    ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => sub_nonneg.2 hx.2)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id]
  norm_num

/-- Assignment `squared-paper`, its note, the whole points. The triangle has `3` whole points inside and
`12` on its border. -/
theorem triangle_points :
    {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ interior triangle}.ncard = 3 ∧
      {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ frontier triangle}.ncard = 12 := by
  have hi : ∀ p : ℤ × ℤ, ((p.1 : ℝ), (p.2 : ℝ)) ∈ interior triangle ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 4 := fun p => by
    rw [mem_interior_triangle]
    dsimp only
    norm_cast
  have ht : ∀ p : ℤ × ℤ, ((p.1 : ℝ), (p.2 : ℝ)) ∈ triangle ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4 := fun p => by
    rw [mem_triangle]
    dsimp only
    norm_cast
  let box : Finset (ℤ × ℤ) := Finset.Icc 0 4 ×ˢ Finset.Icc 0 4
  constructor
  · rw [show {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ interior triangle} =
      ↑(box.filter fun p => 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 4) by
        ext p
        simp only [Set.mem_ofPred_eq, hi, Finset.coe_filter, box, Finset.mem_product, Finset.mem_Icc]
        omega, Set.ncard_coe_finset]
    decide +kernel
  · rw [show {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ frontier triangle} =
      ↑(box.filter fun p => (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4) ∧
        ¬(0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 4)) by
        ext p
        simp only [Set.mem_ofPred_eq, isClosed_triangle.frontier_eq, Set.mem_sdiff, hi, ht,
          Finset.coe_filter, box, Finset.mem_product, Finset.mem_Icc]
        omega, Set.ncard_coe_finset]
    decide +kernel

/-- The solid with the corners `(0,0,0)`, `(1,0,0)`, `(0,1,0)`, `(1,1,r)`. -/
def solid (r : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, (r : ℝ))}

/-- Assignment `squared-paper`, its note, the solid. For every whole number `r ≥ 1` the whole points in the
solid are exactly its four corners. The determinant of its three edges at `(0,0,0)` is `r`, so it takes every
value although the number of whole points stays the same. -/
theorem solid_points (r : ℕ) (hr : 1 ≤ r) :
    {p : ℤ × ℤ × ℤ | ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ solid r} =
        {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, (r : ℤ))} ∧
      (!![1, 0, 0; 0, 1, 0; 1, 1, (r : ℤ)]).det = r := by
  refine ⟨?_, by simp [Matrix.det_fin_three]⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  ext ⟨x, y, z⟩
  constructor
  · intro h
    -- four inequalities that hold at the corners, hence in the solid
    have key := convexHull_min (t := {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2 ∧ p.2.2 ≤ r * p.1 ∧
        p.2.2 ≤ r * p.2.1 ∧ r * (p.1 + p.2.1 - 1) ≤ p.2.2}) ?_ ?_ h
    · obtain ⟨h1, h2, h3, h4⟩ := key
      simp only at h1 h2 h3 h4
      norm_cast at h1 h2 h3 h4
      have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
      have hx : 0 ≤ x := by
        by_contra hx
        nlinarith [Int.add_one_le_iff.2 (not_le.1 hx)]
      have hy : 0 ≤ y := by
        by_contra hy
        nlinarith [Int.add_one_le_iff.2 (not_le.1 hy)]
      have hy1 : y ≤ 1 := by
        by_contra hy
        nlinarith [Int.add_one_le_iff.2 (not_le.1 hy)]
      have hx1 : x ≤ 1 := by
        by_contra hx
        nlinarith [Int.add_one_le_iff.2 (not_le.1 hx)]
      have ex : x = 0 ∨ x = 1 := by omega
      have ey : y = 0 ∨ y = 1 := by omega
      rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;>
        simp at h1 h2 h3 h4 ⊢ <;> omega
    · rintro q (rfl | rfl | rfl | rfl) <;> simp
    · rintro p ⟨h1, h2, h3, h4⟩ q ⟨k1, k2, k3, k4⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      obtain rfl : b = 1 - a := by linarith
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left k2 hb]
      · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left k3 hb]
      · nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left k4 hb]
  · intro h
    apply subset_convexHull
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    exact_mod_cast h

/-! ### Tables with a rule -/

/-- Assignment `tables-with-a-rule`, its note, first check. The table of size `6` with the greatest common
divisor of `i` and `j` in row `i` and column `j`, counted from `1`, has the determinant `32`. -/
theorem gcd_table :
    (Matrix.of fun i j : Fin 6 => (Nat.gcd (i + 1) (j + 1) : ℤ)).det = 32 := by
  decide +kernel

/-- Assignment `tables-with-a-rule`, its note, second check. The table of size `6` with the distance
`|i - j|` in row `i` and column `j` has the determinant `-80`. -/
theorem distance_table :
    (Matrix.of fun i j : Fin 6 => |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|).det = -80 := by
  decide +kernel

/-! ### How large can a determinant be? -/

/-- Every entry of the table is `1` or `-1`. -/
def Signs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

instance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Decidable (Signs A) :=
  haveI (i j : Fin n) : Decidable (A i j = 1 ∨ A i j = -1) := inferInstance
  inferInstanceAs (Decidable (∀ i j, A i j = 1 ∨ A i j = -1))

/-- Any two different rows of the table are at right angles. -/
def RowsOrthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i k, i ≠ k → ∑ j, A i j * A k j = 0

/-- Assignment `how-large`, part 2. The determinant of a table of size `n` with the entries `1` and `-1` is
divisible by `2 ^ (n - 1)`. -/
theorem two_pow_dvd_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : Signs A) :
    (2 : ℤ) ^ (n - 1) ∣ A.det := by
  cases n with
  | zero => simp
  | succ m =>
    -- after row `0` is added to the other rows, these have even entries
    have hC : ∀ i j, ∃ c, A i j + A 0 j = 2 * c := fun i j => by
      rcases h i j with a | a <;> rcases h 0 j with b | b <;> rw [a, b]
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩]
    choose c hc using hC
    let v : Fin (m + 1) → ℤ := fun i => if i = 0 then 1 else 2
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun i j => if i = 0 then A 0 j else c i j
    have h1 : A.det = (Matrix.of fun i j => v i * C i j).det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun i => if i = 0 then 0 else -1) 0 (by simp) fun i j => ?_
      by_cases hi : i = 0
      · simp [hi, v, C]
      · simp [hi, v, C, ← hc]
    rw [h1, Matrix.det_mul_column, Fin.prod_univ_succ]
    simp [v]

/-- Real numbers `y ≥ 0` with the mean value `1` have a product of at most `1`, and the product is `1` only if
all of them are `1`. -/
theorem prod_le_one_of_sum {n : ℕ} (y : Fin n → ℝ) (h0 : ∀ i, 0 ≤ y i) (hs : ∑ i, y i = n) :
    ∏ i, y i ≤ 1 ∧ (∏ i, y i = 1 → ∀ i, y i = 1) := by
  have he : ∏ i, Real.exp (y i - 1) = 1 := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, hs]
    simp
  have hle : ∀ i, y i ≤ Real.exp (y i - 1) := fun i => by
    linarith [Real.add_one_le_exp (y i - 1)]
  refine ⟨he ▸ Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hle i, fun h1 => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨k, hk⟩ := hne
  have hpos : ∀ i, 0 < y i := fun i => (h0 i).lt_of_ne' fun h => by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h] at h1
    exact zero_ne_one h1
  have := Finset.prod_lt_prod₀ (s := Finset.univ) (fun i _ => hpos i) (fun i _ => hle i)
    ⟨k, Finset.mem_univ k, by linarith [Real.add_one_lt_exp (sub_ne_zero.2 hk)]⟩
  rw [h1, he] at this
  exact lt_irrefl _ this

/-- The table times its transpose is `n` times the identity matrix exactly if the rows are pairwise at right
angles. -/
theorem mul_transpose_eq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : Signs A) :
    A * A.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ↔ RowsOrthogonal A := by
  constructor
  · intro e i k hik
    simpa [Matrix.mul_apply, hik] using congrFun (congrFun e i) k
  · intro e
    ext i k
    by_cases hik : i = k
    · subst hik
      have : ∀ j, A i j * A i j = 1 := fun j => by rcases h i j with a | a <;> simp [a]
      simp [Matrix.mul_apply, this]
    · simpa [Matrix.mul_apply, hik] using e i k hik

/-- Assignment `how-large`, part 3. For a table of size `n` with the entries `1` and `-1` the determinant is
at most `√n ^ n` in absolute value, written here without roots: its square is at most `n ^ n`. The bound is
reached exactly if any two different rows are at right angles. -/
theorem det_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : Signs A) :
    A.det ^ 2 ≤ (n : ℤ) ^ n ∧ (A.det ^ 2 = (n : ℤ) ^ n ↔ RowsOrthogonal A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [RowsOrthogonal]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let B : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hdet : B.det = (A.det : ℝ) := (Int.cast_det A).symm
  have ps : (B * B.conjTranspose).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  let l := ps.isHermitian.eigenvalues
  have hprod : ∏ i, l i = (A.det : ℝ) ^ 2 := by
    have e := ps.isHermitian.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet] at e
    simpa [l, sq] using e.symm
  have hsum : ∑ i, l i = n * n := by
    have e := ps.isHermitian.trace_eq_sum_eigenvalues
    have h1 : ∀ i j, (A i j : ℝ) * A i j = 1 := fun i j => by
      rcases h i j with a | a <;> simp [a]
    simpa [l, Matrix.trace, Matrix.mul_apply, B, h1] using e.symm
  obtain ⟨p1, p2⟩ := prod_le_one_of_sum (fun i => l i / n)
    (fun i => div_nonneg (ps.eigenvalues_nonneg i) hn'.le)
    (by rw [← Finset.sum_div, hsum]; field_simp)
  have hq : ∏ i, l i / (n : ℝ) = (A.det : ℝ) ^ 2 / (n : ℝ) ^ n := by
    rw [Finset.prod_div_distrib, hprod]
    simp
  rw [hq] at p1 p2
  refine ⟨?_, fun he => ?_, fun ho => ?_⟩
  · rw [div_le_one (by positivity)] at p1
    exact_mod_cast p1
  · have he' : (A.det : ℝ) ^ 2 = (n : ℝ) ^ n := by exact_mod_cast he
    have hl : ∀ i, l i = n := fun i => by
      have := p2 (by rw [he', div_self (by positivity)]) i
      rwa [div_eq_one_iff_eq hn'.ne'] at this
    have hB : B * B.conjTranspose = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have e := ps.isHermitian.spectral_theorem
      rw [show (RCLike.ofReal ∘ ps.isHermitian.eigenvalues : Fin n → ℝ) = fun _ => (n : ℝ) from
        funext hl, ← Matrix.smul_one_eq_diagonal, map_smul, map_one] at e
      exact e
    intro i k hik
    have := congrFun (congrFun hB i) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.map_apply, star_trivial,
      Matrix.smul_apply, Matrix.one_apply_ne hik, smul_zero] at this
    exact_mod_cast this
  · have e := congrArg Matrix.det ((mul_transpose_eq_iff A h).2 ho)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at e
    simpa [sq] using e

/-- The determinants of the tables of size `n` with the entries `1` and `-1`. -/
def signDets (n : ℕ) : Set ℤ := {d | ∃ A : Matrix (Fin n) (Fin n) ℤ, Signs A ∧ A.det = d}

/-- Assignment `how-large`, part 1 and its note. The largest values for the sizes `1, 2, 3, 4` are
`1, 2, 4, 16`. -/
theorem largest_values : IsGreatest (signDets 1) 1 ∧ IsGreatest (signDets 2) 2 ∧
    IsGreatest (signDets 3) 4 ∧ IsGreatest (signDets 4) 16 := by
  refine ⟨⟨⟨!![1], by decide +kernel, by decide +kernel⟩, ?_⟩,
    ⟨⟨!![1, 1; -1, 1], by decide +kernel, by decide +kernel⟩, ?_⟩,
    ⟨⟨!![1, 1, 1; -1, 1, 1; -1, -1, 1], by decide +kernel, by decide +kernel⟩, ?_⟩,
    ⟨⟨!![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1], by decide +kernel,
      by decide +kernel⟩, ?_⟩⟩ <;>
  rintro _ ⟨A, hA, rfl⟩ <;>
  have hb := (det_bound A hA).1 <;>
  norm_num at hb
  · simpa using (abs_le.1 hb).2
  · nlinarith
  · obtain ⟨c, hc⟩ := two_pow_dvd_det A hA
    norm_num at hc
    rw [hc] at hb ⊢
    have : c ≤ 1 := by
      by_contra hc'
      nlinarith [Int.add_one_le_iff.2 (not_le.1 hc')]
    omega
  · nlinarith

/-- Tables with orthogonal rows are the Hadamard matrices of Mathlib. -/
theorem isHadamard_iff {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) :
    A.IsHadamard ↔ Signs A ∧ RowsOrthogonal A := by
  rw [Matrix.isHadamard_iff_mul_conjTranspose
    (IsRegular.of_ne_zero (by simpa using hn.ne'))]
  simp only [Unitary.mem_iff_eq_one_or_eq_neg_one, Matrix.conjTranspose_eq_transpose_of_trivial,
    Fintype.card_fin]
  exact and_congr_right fun h => mul_transpose_eq_iff A h

/-- Assignment `how-large`, part 5. If `n ≥ 3` and a table of size `n` with the entries `1` and `-1` reaches
the bound, then `n` is divisible by `4`. -/
theorem four_dvd_of_reaches {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (h : Signs A)
    (hb : A.det ^ 2 = (n : ℤ) ^ n) : 4 ∣ n := by
  have := ((isHadamard_iff (by omega) A).2 ⟨h, (det_bound A h).2.1 hb⟩).four_dvd_card (by simp; omega)
  simpa using this

/-- There is a table of size `n` with the entries `1` and `-1` that reaches the bound. -/
def Reached (n : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, Signs A ∧ A.det ^ 2 = (n : ℤ) ^ n

/-- Assignment `how-large`, part 4, the step. Two tables that reach the bound give one whose size is the
product of the two sizes. -/
theorem Reached.mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Reached m) (k : Reached n) :
    Reached (m * n) := by
  obtain ⟨A, hA, dA⟩ := h
  obtain ⟨B, hB, dB⟩ := k
  have a := (isHadamard_iff hm A).2 ⟨hA, (det_bound A hA).2.1 dA⟩
  have b := (isHadamard_iff hn B).2 ⟨hB, (det_bound B hB).2.1 dB⟩
  obtain ⟨s, o⟩ := (isHadamard_iff (Nat.mul_pos hm hn) _).1
    ((a.kronecker b).reindex finProdFinEquiv finProdFinEquiv)
  exact ⟨_, s, (det_bound _ s).2.2 o⟩

/-- Assignment `how-large`, part 4. The bound is reached for every power of two, so for `2, 4, 8, 16`. -/
theorem reached_two_pow (k : ℕ) : Reached (2 ^ k) := by
  induction k with
  | zero => exact ⟨!![1], by decide +kernel, by decide +kernel⟩
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (by positivity) (by norm_num)
      ⟨!![1, 1; -1, 1], by decide +kernel, by decide +kernel⟩

/-- A table of size `12`: a border of ones, and inside it the squares modulo `11`. -/
def twelve : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then 1 else if j = 0 then -1 else if i = j then 1 else
      if ((i : ℕ) + 11 - j) % 11 ∈ [1, 3, 4, 5, 9] then 1 else -1

/-- Assignment `how-large`, part 5, the last sentence. The bound is reached for `n = 12`. -/
theorem reached_twelve : Reached 12 := by
  have hs : Signs twelve := by decide +kernel
  exact ⟨twelve, hs, (det_bound _ hs).2.2 (by unfold RowsOrthogonal; decide +kernel)⟩

end Arche.Drills.Claims.Determinants
