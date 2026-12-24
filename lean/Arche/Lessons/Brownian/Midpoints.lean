import Arche.Lessons.Brownian.Gaussian

/-! Random midpoints: step 1 of `prob.brownian.construction.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Midpoints
open GaussianVectors Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent standard normal variables `Z_d`. The new point `d = (2j+1)/2ⁿ` of level `n ≥ 1` has
the index `(n, j)`, and `d = 1` has the index `(0, 0)`. -/
structure Normals (Z : ℕ × ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ d, Measurable (Z d)
  independent : iIndepFun Z P
  law : ∀ d, P.map (Z d) = gaussianReal 0 1

/-- `W Z n j` is the value at the time `j/2ⁿ`: `B_0 = 0`, `B_1 = Z_1`, and a new point gets the
average of its neighbours and the error `√(h/2) Z_d`, where `h = 2⁻⁽ⁿ⁺¹⁾` is the new distance. -/
noncomputable def W (Z : ℕ × ℕ → Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, j => (j : ℝ) • Z (0, 0)
  | n + 1, i => if i % 2 = 0 then W Z n (i / 2) else
      (1 / 2 : ℝ) • (W Z n (i / 2) + W Z n (i / 2 + 1)) + √((1 / 2) ^ (n + 1) / 2) • Z (n + 1, i / 2)

variable {Z : ℕ × ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem W_even (n j : ℕ) : W Z (n + 1) (2 * j) = W Z n j := by
  rw [W]; simp

omit [MeasurableSpace Ω] in
theorem W_odd (n j : ℕ) : W Z (n + 1) (2 * j + 1) =
    (1 / 2 : ℝ) • (W Z n j + W Z n (j + 1)) + √((1 / 2) ^ (n + 1) / 2) • Z (n + 1, j) := by
  rw [W, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

omit [MeasurableSpace Ω] in
theorem W_zero (n : ℕ) : W Z n 0 = 0 := by
  induction n with
  | zero => simp [W]
  | succ n ih => rw [← ih]; exact W_even n 0

omit [MeasurableSpace Ω] in
theorem W_refine (n k j : ℕ) : W Z (n + k) (2 ^ k * j) = W Z n j := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih, ← W_even (n + k), ← add_assoc, pow_succ', mul_assoc]

theorem measurable_W (h : Normals Z P) (n j : ℕ) : Measurable (W Z n j) := by
  induction n generalizing j with
  | zero => exact (h.measurable _).const_smul _
  | succ n ih =>
    rw [W]
    split_ifs
    · exact ih _
    · exact (((ih _).add (ih _)).const_smul _).add ((h.measurable _).const_smul _)

/-! ### All values are linear combinations of the `Z_d` -/

/-- The linear combinations of the `Z_d` up to the level `n`. -/
def upTo (Z : ℕ × ℕ → Ω → ℝ) (n : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Z '' {d | d.1 ≤ n})

omit [MeasurableSpace Ω] in
theorem upTo_mono {n m : ℕ} (h : n ≤ m) : upTo Z n ≤ upTo Z m :=
  Submodule.span_mono (Set.image_mono fun _ hd => le_trans hd h)

omit [MeasurableSpace Ω] in
theorem Z_mem {n : ℕ} {d : ℕ × ℕ} (h : d.1 ≤ n) : Z d ∈ upTo Z n :=
  Submodule.subset_span ⟨d, by simpa using h, rfl⟩

omit [MeasurableSpace Ω] in
theorem W_mem (n j : ℕ) : W Z n j ∈ upTo Z n := by
  induction n generalizing j with
  | zero => exact Submodule.smul_mem _ _ (Z_mem le_rfl)
  | succ n ih =>
    have up (i : ℕ) : W Z n i ∈ upTo Z (n + 1) := upTo_mono n.le_succ (ih i)
    rw [W]
    split_ifs
    · exact up _
    · exact add_mem (Submodule.smul_mem _ _ (add_mem (up _) (up _)))
        (Submodule.smul_mem _ _ (Z_mem le_rfl))

theorem Normals.vector (h : Normals Z P) {ι : Type*} [Finite ι] {f : ι → ℕ × ℕ}
    (hf : Function.Injective f) : IsGaussianVector (fun ω i => Z (f i) ω) P := by
  have := Fintype.ofFinite ι
  have := h.independent.isProbabilityMeasure
  exact isGaussianVector_of_iIndepFun (X := fun i => Z (f i))
    (fun i => (h.measurable _).aemeasurable) (h.independent.precomp hf) (fun _ => 1)
    fun i => h.law _

/-- Finitely many linear combinations of the `Z_d` form a Gaussian vector. -/
theorem gaussian_of_mem (h : Normals Z P) {ι : Type*} [Finite ι] {X : ι → Ω → ℝ} {n : ℕ}
    (hX : ∀ i, X i ∈ upTo Z n) : IsGaussianVector (fun ω i => X i ω) P := by
  classical
  have := Fintype.ofFinite ι
  have hX' (i : ι) : X i ∈ Submodule.span ℝ (Set.range Z) :=
    Submodule.span_mono (Set.image_subset_range _ _) (hX i)
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hX' i)
  let T : Finset (ℕ × ℕ) := Finset.univ.biUnion fun i => (c i).support
  refine ((h.vector (f := fun d : T => d.1) Subtype.val_injective).mulVec
    (of fun i (d : T) => c i d)).congr (ae_of_all _ fun ω => ?_)
  ext i
  have : X i ω = ∑ d ∈ T, c i d * Z d ω := by
    rw [← hc i, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun i => (c i).support) (Finset.mem_univ i)) _ (by simp)]
    simp [T]
  rw [← Finset.sum_coe_sort] at this
  exact this.symm

theorem normal_cov (h : Normals Z P) (d e : ℕ × ℕ) :
    ∫ ω, Z d ω * Z e ω ∂P = if d = e then 1 else 0 := by
  split_ifs with hde
  · subst hde
    have := second_moment 1
    rw [← h.law d, integral_map (f := fun x => x * x) (h.measurable d).aemeasurable
      (by fun_prop)] at this
    simpa using this
  · have e1 := (h.independent.indepFun hde).integral_fun_mul_eq_mul_integral
      (h.measurable d).aestronglyMeasurable (h.measurable e).aestronglyMeasurable
    have e2 : ∫ ω, Z d ω ∂P = 0 := by
      have := integral_id_gaussianReal (μ := 0) (v := 1)
      rwa [← h.law d, integral_map (f := fun x => x) (h.measurable d).aemeasurable
        (by fun_prop)] at this
    rw [e1, e2, zero_mul]

theorem memLp_of_mem (h : Normals Z P) {X : Ω → ℝ} {n : ℕ} (hX : X ∈ upTo Z n) : MemLp X 2 P :=
  (gaussian_of_mem h (X := fun _ : Unit => X) fun _ => hX).memLp ()

/-- The `Z_d` of a later level have covariance `0` with everything before. -/
theorem later (h : Normals Z P) {X : Ω → ℝ} {n : ℕ} (hX : X ∈ upTo Z n) {d : ℕ × ℕ}
    (hd : n < d.1) : ∫ ω, X ω * Z d ω ∂P = 0 := by
  have hz : MemLp (Z d) 2 P :=
    memLp_of_mem h (n := d.1) (Z_mem le_rfl)
  refine Submodule.span_induction (p := fun X _ => ∫ ω, X ω * Z d ω ∂P = 0) ?_ (by simp) ?_ ?_ hX
  · rintro _ ⟨e, he, rfl⟩
    rw [normal_cov h, ite_eq_right]
    rintro rfl
    exact absurd (show e.1 ≤ n from he) hd.not_ge
  · intro x y hx hy ex ey
    have i1 : Integrable (fun ω => x ω * Z d ω) P := (memLp_of_mem h hx).integrable_mul hz
    have i2 : Integrable (fun ω => y ω * Z d ω) P := (memLp_of_mem h hy).integrable_mul hz
    simp_rw [Pi.add_apply, add_mul]
    rw [integral_add i1 i2, ex, ey, add_zero]
  · intro a x _ ex
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [ex, mul_zero]

/-! ### The increments -/

/-- The increment from `j/2ⁿ` to `(j+1)/2ⁿ`. -/
noncomputable def D (Z : ℕ × ℕ → Ω → ℝ) (n j : ℕ) : Ω → ℝ := W Z n (j + 1) - W Z n j

omit [MeasurableSpace Ω] in
theorem D_mem (n j : ℕ) : D Z n j ∈ upTo Z n := sub_mem (W_mem _ _) (W_mem _ _)

/-- The sign of a half: `+` for the first and `-` for the second half. -/
def sign (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

omit [MeasurableSpace Ω] in
/-- The halves of an increment `D` are `D/2 ± √(h/2) Z_d`. -/
theorem D_half (n i : ℕ) (ω : Ω) : D Z (n + 1) i ω = 1 / 2 * D Z n (i / 2) ω +
    sign i * √((1 / 2) ^ (n + 1) / 2) * Z (n + 1, i / 2) ω := by
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [D, W_odd, W_even, show 2 * j / 2 = j by omega, sign, ite_eq_left (by omega), D]
    simp
    ring
  · rw [D, W_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, W_even,
      show (2 * j + 1) / 2 = j by omega, sign, ite_eq_right (by omega), D]
    simp
    ring

theorem integral_add_four {a b c d : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (hd : Integrable d P) : ∫ ω, (a ω + b ω + c ω + d ω) ∂P =
      ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P + ∫ ω, d ω ∂P := by
  have h1 : Integrable (fun ω => a ω + b ω) P := ha.add hb
  have h2 : Integrable (fun ω => a ω + b ω + c ω) P := h1.add hc
  rw [integral_add h2 hd, integral_add h1 hc, integral_add ha hb]

/-- The increments of level `n` have variance `2⁻ⁿ` and are uncorrelated. -/
theorem D_cov (h : Normals Z P) (n : ℕ) {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    ∫ ω, D Z n i ω * D Z n j ω ∂P = if i = j then (1 / 2) ^ n else 0 := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : j = 0 := by simpa using hj
    simpa [D, W] using normal_cov h (0, 0) (0, 0)
  | succ n ih =>
    have hi' : i / 2 < 2 ^ n := by rw [pow_succ] at hi; omega
    have hj' : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
    set s := √((1 / 2 : ℝ) ^ (n + 1) / 2) with hs
    have s2 : s * s = (1 / 2) ^ (n + 1) / 2 := Real.mul_self_sqrt (by positivity)
    have lD (i : ℕ) : MemLp (D Z n i) 2 P := memLp_of_mem h (D_mem n i)
    have lZ (i : ℕ) : MemLp (Z (n + 1, i)) 2 P :=
      memLp_of_mem h (n := n + 1) (Z_mem le_rfl)
    have i1 : Integrable (fun ω => 1 / 4 * (D Z n (i / 2) ω * D Z n (j / 2) ω)) P :=
      ((lD _).integrable_mul (lD _)).const_mul _
    have i2 : Integrable (fun ω => 1 / 2 * (sign j * s) *
        (D Z n (i / 2) ω * Z (n + 1, j / 2) ω)) P := ((lD _).integrable_mul (lZ _)).const_mul _
    have i3 : Integrable (fun ω => 1 / 2 * (sign i * s) *
        (D Z n (j / 2) ω * Z (n + 1, i / 2) ω)) P := ((lD _).integrable_mul (lZ _)).const_mul _
    have i4 : Integrable (fun ω => sign i * sign j * (s * s) *
        (Z (n + 1, i / 2) ω * Z (n + 1, j / 2) ω)) P := ((lZ _).integrable_mul (lZ _)).const_mul _
    have e : ∫ ω, D Z (n + 1) i ω * D Z (n + 1) j ω ∂P =
        ∫ ω, (1 / 4 * (D Z n (i / 2) ω * D Z n (j / 2) ω) + 1 / 2 * (sign j * s) *
          (D Z n (i / 2) ω * Z (n + 1, j / 2) ω) + 1 / 2 * (sign i * s) *
          (D Z n (j / 2) ω * Z (n + 1, i / 2) ω) + sign i * sign j * (s * s) *
          (Z (n + 1, i / 2) ω * Z (n + 1, j / 2) ω)) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by simp only [D_half, ← hs]; ring)
    rw [e, integral_add_four i1 i2 i3 i4]
    simp_rw [integral_const_mul]
    rw [later h (D_mem n (i / 2)) (d := (n + 1, j / 2)) n.lt_succ_self,
      later h (D_mem n (j / 2)) (d := (n + 1, i / 2)) n.lt_succ_self, normal_cov h, ih hi' hj', s2]
    by_cases hij : i / 2 = j / 2
    · rw [ite_eq_left hij, ite_eq_left (by rw [hij])]
      by_cases hij' : i = j
      · subst hij'
        have : sign i * sign i = 1 := by unfold sign; split_ifs <;> norm_num
        rw [ite_eq_left rfl, this]
        ring
      · have : sign i * sign j = -1 := by
          unfold sign; split_ifs <;> first | omega | norm_num
        rw [ite_eq_right hij', this]
        ring
    · rw [ite_eq_right hij, ite_eq_right fun h => hij (congrArg Prod.snd h), ite_eq_right fun h => hij (by rw [h])]
      simp

/-- Step 1: the `2ⁿ` increments between neighbouring multiples of `2⁻ⁿ` are independent and normal
with variance `2⁻ⁿ`. -/
theorem independent_increments (h : Normals Z P) (n : ℕ) :
    iIndepFun (fun j : Fin (2 ^ n) => D Z n j) P ∧
      ∀ j : Fin (2 ^ n), P.map (D Z n j) = gaussianReal 0 ((1 / 2) ^ n) := by
  refine law_of_uncorrelated (gaussian_of_mem h fun j : Fin (2 ^ n) => D_mem n j)
    (fun _ => (1 / 2) ^ n) (fun i => ?_) fun i j hij => ?_
  · rw [D_cov h n i.2 i.2, ite_eq_left rfl]; push_cast; rfl
  · rw [D_cov h n i.2 j.2, ite_eq_right fun h => hij (Fin.ext h)]

/-- `E(B_s B_t) = min(s, t)` for the times `s = i/2ⁿ` and `t = j/2ⁿ`. -/
theorem W_cov (h : Normals Z P) (n : ℕ) {i j : ℕ} (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    ∫ ω, W Z n i ω * W Z n j ω ∂P = (min i j : ℕ) * (1 / 2) ^ n := by
  have sum (i : ℕ) (ω : Ω) : W Z n i ω = ∑ k ∈ Finset.range i, D Z n k ω := by
    have := Finset.sum_range_sub (fun k => W Z n k ω) i
    rw [W_zero] at this
    simpa [D] using this.symm
  have lD (i : ℕ) : MemLp (D Z n i) 2 P := memLp_of_mem h (D_mem n i)
  have hint (a b : ℕ) : Integrable (fun ω => D Z n a ω * D Z n b ω) P :=
    (lD a).integrable_mul (lD b)
  simp_rw [sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  have inner (a : ℕ) (ha : a ∈ Finset.range i) :
      ∫ ω, ∑ b ∈ Finset.range j, D Z n a ω * D Z n b ω ∂P = if a < j then (1 / 2) ^ n else 0 := by
    rw [integral_finsetSum _ fun b _ => hint a b, Finset.sum_congr rfl fun b hb =>
      D_cov h n ((Finset.mem_range.1 ha).trans_le hi) ((Finset.mem_range.1 hb).trans_le hj)]
    simp
  rw [Finset.sum_congr rfl inner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [show (Finset.range i).filter (· < j) = Finset.range (min i j) by ext; simp, Finset.card_range]

end Arche.Lessons.Brownian.Midpoints
