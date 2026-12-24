import Arche.Lessons.HardySpaces.PickMatrix
import Arche.Lessons.HardySpaces.HTwo
import Mathlib.Analysis.Matrix.Order

open MeasureTheory Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder ENNReal
noncomputable section
namespace Arche.Lessons.HardySpaces.PickOperators

open Arche.Lessons.HardySpaces.PickMatrix Arche.Lessons.HardySpaces.HTwo

variable {n : ℕ}

/-! Step 1: multiplication by a bounded function -/

section Multiplication
variable {f : ℂ → ℂ} (df : DifferentiableOn ℂ f D) (b : ∀ x ∈ D, ‖f x‖ ≤ 1)

include df b in
lemma mul_norm (x : L) : hnorm 2 (fun z => f z * fn x z) ≤ hnorm 2 (fn x) :=
  iSup₂_mono fun r hr => eLpNorm_mono (cont_dil (df.mul (memH_fn x).1).continuousOn hr).aestronglyMeasurable fun ζ => by
    simpa [dil, norm_mul] using mul_le_of_le_one_left (norm_nonneg _) (b _ (rcirc hr ζ))

include df b in
lemma mul_mem (x : L) : MemH 2 fun z => f z * fn x z :=
  ⟨df.mul (memH_fn x).1, (mul_norm df b x).trans_lt (memH_fn x).2⟩

/-- The operator `T h = f h` on `H²`. -/
def T : L →L[ℂ] L := LinearMap.mkContinuous
  { toFun := fun x => toL _ (mul_mem df b x)
    map_add' := fun x y => ext_fn fun z hz => by
      rw [fn_toL _ hz, fn_add _ _ hz, fn_add _ _ hz, fn_toL _ hz, fn_toL _ hz, mul_add]
    map_smul' := fun c x => ext_fn fun z hz => by
      rw [fn_toL _ hz, RingHom.id_apply, fn_smul _ _ hz, fn_smul _ _ hz, fn_toL _ hz]
      ring } 1 fun x => by
    have h := mul_norm df b x
    rw [hnorm_fn, ← norm_toL (mul_mem df b x)] at h
    rw [one_mul]
    exact eNorm_le_iff_norm_le.mp h

lemma fn_T (x : L) {z : ℂ} (hz : z ∈ D) : fn (T df b x) z = f z * fn x z :=
  fn_toL (mul_mem df b x) hz

lemma T_le : ‖T df b‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `T^* k_a` is `k_a` times the conjugate of `f(a)`. -/
lemma adjoint_ker {a : ℂ} (ha : a ∈ D) :
    ContinuousLinearMap.adjoint (T df b) (ker a ha) = conj (f a) • ker a ha := by
  refine ext_inner_right ℂ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_ker, fn_T _ _ _ ha, inner_smul_left, inner_ker,
    conj_conj]

end Multiplication

lemma necessary {z w : Fin n → ℂ} (hz : ∀ i, z i ∈ D) (h : Solvable z w) : Psd (Q z w) := by
  obtain ⟨f,df,b,v⟩ := h
  intro c
  let k i := ker (z i) (hz i)
  let A := ContinuousLinearMap.adjoint (T df b)
  let x := ∑ i, conj (c i) • k i
  have Ax : A x = ∑ i, conj (c i) • conj (w i) • k i := by
    simp only [A, x, map_sum, map_smul, k, adjoint_ker, v]
  have le : ‖A x‖ ≤ ‖x‖ := by
    have : ‖A‖ ≤ 1 := by simpa [A] using T_le df b
    simpa using A.le_of_opNorm_le this x
  have kk (i j) : inner ℂ (k i) (k j) = 1 / (1 - z i * conj (z j)) := by
    rw [inner_ker, fn_ker _ (hz i), mul_comm (conj _)]
  have e : ∑ i, ∑ j, Q z w i j * c i * conj (c j) = inner ℂ x x - inner ℂ (A x) (A x) := by
    rw [Ax, sum_comm]
    simp only [x, sum_inner, inner_sum, inner_smul_left, inner_smul_right, kk, conj_conj,
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Q]
    ring
  rw [e, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have : ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) le 2
  have h2 : (0 : ℝ) ≤ ‖x‖ ^ 2 - ‖A x‖ ^ 2 := sub_nonneg.mpr this
  have h3 := zero_le_real.mpr h2
  push_cast at h3
  exact h3

/-! Step 2: the unitary map -/

abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev E (n : ℕ) := WithLp 2 (ℂ × V n)

/-- The rows of the square root have the given inner products. -/
lemma vectors {M : Fin n → Fin n → ℂ} (h : Psd M) :
    ∃ g : Fin n → V n, ∀ i j, inner ℂ (g j) (g i) = M i j := by
  have p := (psd_iff M).mp h
  let A := CFC.sqrt (Matrix.of M)
  have AA : A * A = Matrix.of M := CFC.sqrt_mul_sqrt_self _ p.nonneg
  have hA : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Matrix.of M))).isHermitian
  refine ⟨fun i => WithLp.toLp 2 (A i), fun i j => ?_⟩
  have : M i j = ∑ k, A i k * A k j := by rw [← Matrix.mul_apply, AA]; rfl
  rw [this, PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  simp [← hA.apply k j]

/-- Two families with the same inner products are related by a linear isometry. -/
lemma isometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {u v : Fin n → W} (h : ∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j)) :
    ∃ U : W →ₗᵢ[ℂ] W, ∀ i, U (u i) = v i := by
  let Lu := Fintype.linearCombination ℂ u
  let Lv := Fintype.linearCombination ℂ v
  have eq (c) : ‖Lv c‖ = ‖Lu c‖ := by
    have : inner ℂ (Lv c) (Lv c) = inner ℂ (Lu c) (Lu c) := by
      simp only [Lu, Lv, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖Lv c‖ ^ 2 = ‖Lu c‖ ^ 2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  obtain ⟨s,hs⟩ := Lu.rangeRestrict.exists_rightInverse_of_surjective Lu.range_rangeRestrict
  have hs' (x : LinearMap.range Lu) : Lu (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  let iso : LinearMap.range Lu →ₗᵢ[ℂ] W := ⟨Lv ∘ₗ s, fun x => by
    rw [LinearMap.comp_apply, eq, hs']; rfl⟩
  refine ⟨iso.extend, fun i => ?_⟩
  have ui : Lu (Pi.single i 1) = u i := by simp [Lu, Fintype.linearCombination_apply_single]
  have vi : Lv (Pi.single i 1) = v i := by simp [Lv, Fintype.linearCombination_apply_single]
  let x : LinearMap.range Lu := ⟨u i, ⟨_, ui⟩⟩
  have := iso.extend_apply x
  change iso.extend (u i) = Lv (s x) at this
  rw [this, ← vi, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, eq, map_sub, hs', ui, sub_self, norm_zero]

/-- The unitary map of the second step. -/
lemma colligation {z w : Fin n → ℂ} (hz : ∀ i, z i ∈ D) (h : Psd (Q z w)) :
    ∃ (g : Fin n → V n) (U : E n →ₗᵢ[ℂ] E n),
      ∀ i, U (WithLp.toLp 2 (1, z i • g i)) = WithLp.toLp 2 (w i, g i) := by
  obtain ⟨g,hg⟩ := vectors h
  refine ⟨g, isometry fun j i => ?_⟩
  have ne : 1 - z i * conj (z j) ≠ 0 := by
    intro e
    have : ‖z i * conj (z j)‖ = 1 := by rw [← sub_eq_zero.mp e, norm_one]
    rw [norm_mul, norm_conj] at this
    nlinarith [mem_D.mp (hz i), mem_D.mp (hz j), norm_nonneg (z i), norm_nonneg (z j)]
  have q : Q z w i j * (1 - z i * conj (z j)) = 1 - w i * conj (w j) := div_mul_cancel₀ _ ne
  simp only [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, hg]
  simp
  linear_combination -q

/-! Step 3: the function -/

set_option synthInstance.maxHeartbeats 100000 in
lemma sufficient {z w : Fin n → ℂ} (hz : ∀ i, z i ∈ D) (h : Psd (Q z w)) : Solvable z w := by
  obtain ⟨g,U,hU⟩ := colligation hz h
  let ι : V n →L[ℂ] E n := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (V n)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ ℂ (V n)
  let p1 : E n →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (V n) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (V n)).toContinuousLinearMap
  let p2 : E n →L[ℂ] V n := ContinuousLinearMap.snd ℂ ℂ (V n) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (V n)).toContinuousLinearMap
  let e : E n := WithLp.toLp 2 (1, 0)
  let U' : E n →L[ℂ] E n := U.toContinuousLinearMap
  let α : ℂ := p1 (U e)
  let β : V n := p2 (U e)
  let l : V n →L[ℂ] ℂ := p1 ∘L U' ∘L ι
  let A : V n →L[ℂ] V n := p2 ∘L U' ∘L ι
  have sq (x : E n) : ‖x‖ ^ 2 = ‖p1 x‖ ^ 2 + ‖p2 x‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
  have split (y : V n) : U (WithLp.toLp 2 (1, y)) = WithLp.toLp 2 (α + l y, β + A y) := by
    have : (WithLp.toLp 2 (1, y) : E n) = e + ι y := by
      apply (WithLp.equiv 2 (ℂ × V n)).injective
      ext <;> simp [e, ι]
    rw [this, map_add]
    rfl
  have A1 : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun y => ?_
    have h1 := sq (U (ι y))
    have h2 : ‖ι y‖ ^ 2 = ‖y‖ ^ 2 := by rw [sq]; simp [p1, p2, ι]
    rw [U.norm_map, h2] at h1
    have h3 : ‖A y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [h1]; exact le_add_of_nonneg_left (sq_nonneg _)
    simpa using (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  have unit {x : ℂ} (hx : x ∈ D) : IsUnit (1 - x • A) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg x) A1).trans_lt (mem_D.mp hx)
  let G (x : ℂ) : V n := Ring.inverse (1 - x • A) β
  have G1 {x : ℂ} (hx : x ∈ D) : G x = β + x • A (G x) := by
    have := congrArg (fun B : V n →L[ℂ] V n => B β) (Ring.mul_inverse_cancel _ (unit hx))
    change G x - x • A (G x) = β at this
    exact sub_eq_iff_eq_add.mp this
  have G2 {x : ℂ} (hx : x ∈ D) {y : V n} (hy : y = β + x • A y) : y = G x := by
    have e1 : (1 - x • A) y = β := by
      change y - x • A y = β
      exact sub_eq_iff_eq_add.mpr hy
    have := congrArg (fun B : V n →L[ℂ] V n => B y) (Ring.inverse_mul_cancel _ (unit hx))
    change Ring.inverse (1 - x • A) ((1 - x • A) y) = y at this
    rw [e1] at this
    exact this.symm
  have dG : DifferentiableOn ℂ G D := fun x hx => by
    have d1 : DifferentiableAt ℂ (fun x : ℂ => 1 - x • A) x := by fun_prop
    have d2 := (differentiableAt_inverse (𝕜 := ℂ) (unit hx)).comp x d1
    exact (d2.clm_apply (differentiableAt_const β)).differentiableWithinAt
  let f (x : ℂ) : ℂ := α + x * l (G x)
  have key {x : ℂ} (hx : x ∈ D) : U (WithLp.toLp 2 (1, x • G x)) = WithLp.toLp 2 (f x, G x) := by
    rw [split, map_smul, map_smul, ← G1 hx]; rfl
  refine ⟨f, (differentiableOn_const _).add (differentiableOn_id.mul
    (l.differentiable.comp_differentiableOn dG)), fun x hx => ?_, fun i => ?_⟩
  · have e1 : ‖(1 : ℂ)‖ ^ 2 + ‖x • G x‖ ^ 2 = ‖f x‖ ^ 2 + ‖G x‖ ^ 2 := by
      have := congrArg (fun y => ‖y‖ ^ 2) (key hx)
      simp only [U.norm_map, sq] at this
      exact this
    rw [norm_smul, norm_one, mul_pow] at e1
    have hx' := mem_D.mp hx
    have : 0 ≤ (1 - ‖x‖ ^ 2) * ‖G x‖ ^ 2 :=
      mul_nonneg (by nlinarith [norm_nonneg x]) (sq_nonneg _)
    nlinarith [norm_nonneg (f x)]
  · have hi := hU i
    rw [split, map_smul, map_smul] at hi
    have h1 : α + z i • l (g i) = w i := congrArg p1 hi
    have h2 : β + z i • A (g i) = g i := congrArg p2 hi
    change α + z i * l (G (z i)) = w i
    rw [← G2 (hz i) h2.symm]
    exact h1

/-- ana.hardy.pick.proof-by-operators: the theorem of Pick and Nevanlinna by the adjoint of a
multiplication operator and by a unitary matrix. -/
theorem pick {n : ℕ} (_hn : 1 ≤ n) (z w : Fin n → ℂ) (hz : ∀ i, z i ∈ D)
    (_inj : Function.Injective z) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧ ∀ i, f (z i) = w i) ↔
    ∀ c : Fin n → ℂ, 0 ≤ ∑ i, ∑ j,
      (1 - w i * conj (w j)) / (1 - z i * conj (z j)) * c i * conj (c j) :=
  ⟨necessary hz, sufficient hz⟩

end Arche.Lessons.HardySpaces.PickOperators
