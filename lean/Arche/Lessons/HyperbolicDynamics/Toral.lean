import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import Arche.Lessons.HyperbolicDynamics.Shared

namespace Arche.Lessons.HyperbolicDynamics.Toral
open Function Filter Topology MeasureTheory Set UnitAddTorus Matrix
noncomputable section

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → ℝ
/-- The torus `ℝⁿ/ℤⁿ`, as a product of circles. -/
abbrev T (n : ℕ) := UnitAddTorus (Fin n)

/-- The projection of `ℝⁿ` to the torus. -/
def pr (v : V n) : T n := fun i => (v i : UnitAddCircle)

/-- The map `x ↦ Bx` of the torus for an integral matrix `B`. -/
def tor (B : Matrix (Fin n) (Fin n) ℤ) : T n →+ T n where
  toFun x i := ∑ j, B i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

/-- The real matrix with the same entries. -/
abbrev R (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := B.map (Int.castRingHom ℝ)

lemma R_mul (B C : Matrix (Fin n) (Fin n) ℤ) : R (B*C) = R B * R C := Matrix.map_mul
lemma R_one : R (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by simp [R]
lemma R_det (B : Matrix (Fin n) (Fin n) ℤ) : (R B).det = B.det :=
  ((Int.castRingHom ℝ).map_det B).symm

lemma tor_mul (B C : Matrix (Fin n) (Fin n) ℤ) (x : T n) : tor (B*C) x = tor B (tor C x) := by
  ext i
  simp only [tor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

lemma tor_one (x : T n) : tor 1 x = x := by
  ext i
  simp [tor, Matrix.one_apply, ite_smul]

lemma tor_iter (B : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (x : T n) : (tor B)^[k] x = tor (B^k) x := by
  induction k generalizing x with
  | zero => simp [tor_one]
  | succ k ih => rw [iterate_succ_apply', ih, pow_succ', tor_mul]

lemma tor_sub (B C : Matrix (Fin n) (Fin n) ℤ) (x : T n) : tor (B-C) x = tor B x - tor C x := by
  ext i
  simp [tor, sub_smul]

lemma tor_continuous (B : Matrix (Fin n) (Fin n) ℤ) : Continuous (tor B) := by
  apply continuous_pi
  intro i
  have h (j : Fin n) : Continuous fun x : T n => B i j • x j := (continuous_apply j).zsmul _
  exact continuous_finsetSum Finset.univ fun j _ => h j

lemma pr_continuous : Continuous (pr : V n → T n) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

lemma pr_add (v w : V n) : pr (v+w) = pr v + pr w := rfl

lemma tor_pr (B : Matrix (Fin n) (Fin n) ℤ) (v : V n) : tor B (pr v) = pr (R B *ᵥ v) := by
  ext i
  have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ)))
    (fun j => (B i j : ℝ) * v j) Finset.univ
  simp only [QuotientAddGroup.mk'_apply] at h
  change ∑ j, B i j • ((v j : ℝ) : UnitAddCircle) = ((∑ j, (B i j:ℝ) * v j : ℝ) : UnitAddCircle)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h.symm
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- Integral vectors as real vectors. -/
def ι (m : Fin n → ℤ) : V n := fun i => m i

lemma R_ι (B : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℤ) : R B *ᵥ ι m = ι (B *ᵥ m) := by
  ext i; simp [ι, Matrix.mulVec, dotProduct]

lemma pr_eq_iff {v w : V n} : pr v = pr w ↔ ∃ m : Fin n → ℤ, v = w + ι m := by
  have one (i : Fin n) : pr v i = pr w i ↔ ∃ k : ℤ, v i = w i + k := by
    change ((v i : ℝ) : UnitAddCircle) = (w i : ℝ) ↔ _
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
    exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [funext_iff]
  simp_rw [one]
  constructor
  · intro h; choose m hm using h; exact ⟨m, funext hm⟩
  · rintro ⟨m,hm⟩ i; exact ⟨m i, congrFun hm i⟩

/-- The half open unit cube. -/
def Q : Set (V n) := Set.pi univ fun _ => Ico 0 1

lemma Q_rep (x : T n) : ∃ q ∈ (Q : Set (V n)), pr q = x := by
  choose q hq e using fun i => AddCircle.eq_coe_Ico (x i)
  exact ⟨q, fun i _ => hq i, funext e⟩

lemma Q_inj {v w : V n} (hv : v ∈ Q) (hw : w ∈ Q) (h : pr v = pr w) : v = w := by
  obtain ⟨m,rfl⟩ := pr_eq_iff.mp h
  ext i
  have a := hv i (mem_univ _)
  have b := hw i (mem_univ _)
  simp only [ι, Pi.add_apply, mem_Ico] at a b ⊢
  have h1 : (m i : ℝ) < 1 := by linarith
  have h2 : (-1:ℝ) < m i := by linarith
  have h1' : m i < 1 := by exact_mod_cast h1
  have h2' : -1 < m i := by exact_mod_cast h2
  have : m i = 0 := by omega
  simp [this]

lemma pr_surjective : Surjective (pr : V n → T n) := fun x => (Q_rep x).imp fun _ h => h.2

lemma Q_meas : MeasurableSet (Q : Set (V n)) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma Q_vol : volume (Q : Set (V n)) = 1 := by
  rw [Q, volume_pi_pi]; simp

/-- Step 2: cut a set into pieces by the cubes `m + [0,1)ⁿ` and move them to `[0,1)ⁿ`. -/
lemma volume_cut (S : Set (V n)) (hS : MeasurableSet S) :
    volume S = ∫⁻ y in Q, ({m : Fin n → ℤ | y + ι m ∈ S}.encard : ENNReal) := by
  let P (m : Fin n → ℤ) : Set (V n) := {v | v ∈ S ∧ v - ι m ∈ Q}
  have hP (m) : MeasurableSet (P m) := hS.inter (Q_meas.preimage (measurable_id.sub_const _))
  have un : S = ⋃ m, P m := by
    ext v
    simp only [mem_iUnion]
    constructor
    · intro hv
      obtain ⟨q,hq,e⟩ := Q_rep (pr v)
      obtain ⟨m,hm⟩ := pr_eq_iff.mp e.symm
      exact ⟨m, hv, by rwa [hm, add_sub_cancel_right]⟩
    · rintro ⟨m,h⟩; exact h.1
  have dis : Pairwise (Disjoint on P) := by
    intro m l h
    rw [Function.onFun, Set.disjoint_left]
    intro v hv hv'
    apply h
    have := Q_inj hv.2 hv'.2 (pr_eq_iff.mpr ⟨l - m, by ext i; simp [ι]⟩)
    ext i
    have := congrFun this i
    simp only [ι, Pi.sub_apply, sub_right_inj] at this
    exact_mod_cast this
  have move (m) : volume (P m) =
      ∫⁻ y in Q, indicator {y : V n | y + ι m ∈ S} (fun _ => (1:ENNReal)) y := by
    have mm : MeasurableSet {y : V n | y + ι m ∈ S} := hS.preimage (measurable_id.add_const _)
    rw [lintegral_indicator mm, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Measure.restrict_apply mm, ← measure_preimage_add_right volume (ι m) (P m)]
    congr 1
    ext y
    simp [P]
  calc volume S = ∑' m, volume (P m) := by conv_lhs => rw [un]; exact measure_iUnion dis hP
    _ = ∑' m, ∫⁻ y in Q, indicator {y : V n | y + ι m ∈ S} (fun _ => (1:ENNReal)) y := by
      simp_rw [move]
    _ = ∫⁻ y in Q, ∑' m, indicator {y : V n | y + ι m ∈ S} (fun _ => (1:ENNReal)) y := by
      rw [lintegral_tsum]
      intro m
      exact (measurable_const.indicator (hS.preimage (measurable_id.add_const _))).aemeasurable
    _ = _ := by
      congr 1
      funext y
      rw [← ENNReal.tsum_set_one]
      exact (tsum_subtype {m : Fin n → ℤ | y + ι m ∈ S} fun _ => (1:ENNReal)).symm

section
variable {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
include hB

lemma unitR : IsUnit (R B).det := by rw [R_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hB)

lemma R_surj (v : V n) : R B *ᵥ ((R B)⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (unitR hB), one_mulVec]
lemma R_inj : Injective fun v : V n => R B *ᵥ v :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (unitR hB))

/-- Step 2: the map is surjective. -/
lemma tor_surjective : Surjective (tor B) := by
  intro y
  obtain ⟨v,rfl⟩ := pr_surjective y
  exact ⟨pr ((R B)⁻¹ *ᵥ v), by rw [tor_pr, R_surj hB]⟩

/-- Step 2: the set `B([0,1)ⁿ)` contains one representative for each point of a fibre. -/
lemma fibre (y : V n) :
    {m : Fin n → ℤ | y + ι m ∈ (fun v => R B *ᵥ v) '' Q}.encard = {x : T n | tor B x = pr y}.encard := by
  let g (m : Fin n → ℤ) : T n := pr ((R B)⁻¹ *ᵥ (y + ι m))
  have inv (v : V n) : (R B)⁻¹ *ᵥ (R B *ᵥ v) = v := R_inj hB (R_surj hB _)
  have im : g '' {m | y + ι m ∈ (fun v => R B *ᵥ v) '' Q} = {x : T n | tor B x = pr y} := by
    ext x
    constructor
    · rintro ⟨m,_,rfl⟩
      change tor B (pr _) = _
      rw [tor_pr, R_surj hB]
      exact pr_eq_iff.mpr ⟨m,rfl⟩
    · intro hx
      obtain ⟨q,hq,rfl⟩ := Q_rep x
      rw [mem_ofPred_eq, tor_pr] at hx
      obtain ⟨m,hm⟩ := pr_eq_iff.mp hx
      exact ⟨m, ⟨q,hq,hm⟩, by change pr _ = _; rw [← hm, inv]⟩
  rw [← im]
  refine (InjOn.encard_image ?_).symm
  rintro m ⟨q,hq,hm⟩ l ⟨p,hp,hl⟩ h
  simp only at hm hl
  change pr _ = pr _ at h
  rw [← hm, ← hl, inv, inv] at h
  have e := Q_inj hq hp h
  rw [e, hl] at hm
  have := add_left_cancel hm
  ext i
  have := congrFun this i
  simp only [ι] at this
  exact_mod_cast this.symm

/-- Step 2: every point has the same number of preimages. -/
lemma same (y : T n) : {x : T n | tor B x = y}.encard = {x : T n | tor B x = 0}.encard := by
  obtain ⟨z,rfl⟩ := tor_surjective hB y
  rw [← (add_left_injective z).encard_image {x : T n | tor B x = 0}]
  congr 1
  ext x
  constructor
  · intro h
    exact ⟨x - z, by simpa [sub_eq_zero] using h, by simp⟩
  · rintro ⟨w,hw,rfl⟩
    simpa using hw

/-- Step 2: every point has exactly `|det B|` preimages. -/
theorem preimages (y : T n) : {x : T n | tor B x = y}.encard = (B.det.natAbs : ℕ∞) := by
  rw [same hB]
  have hm : MeasurableSet ((fun v : V n => R B *ᵥ v) '' Q) :=
    Q_meas.image_of_continuousOn_injOn (by fun_prop) (R_inj hB).injOn
  have h := volume_cut _ hm
  have v : volume ((fun v : V n => R B *ᵥ v) '' Q) = ENNReal.ofReal |(B.det:ℝ)| := by
    have := Measure.addHaar_image_linearMap (volume : Measure (V n)) (R B).mulVecLin Q
    rw [Matrix.det_mulVecLin, R_det, Q_vol, mul_one] at this
    exact this
  rw [v] at h
  simp_rw [fibre hB, same hB, setLIntegral_const, Q_vol, mul_one] at h
  rw [← ENat.toENNReal_inj, ← h, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    ENNReal.ofReal_natCast, ENat.toENNReal_coe]
end

variable {A : Matrix (Fin n) (Fin n) ℤ}

/-- The matrix as an invertible linear map of `ℝⁿ`. -/
def lin (A : Matrix (Fin n) (Fin n) ℤ) (hd : A.det = 1 ∨ A.det = -1) : V n ≃L[ℝ] V n :=
  (LinearEquiv.ofLinearMap (R A).mulVecLin (R A⁻¹).mulVecLin
    (by rw [← Matrix.mulVecLin_mul, ← R_mul, Matrix.mul_nonsing_inv _ (Int.isUnit_iff.mpr hd), R_one,
      Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, ← R_mul, Matrix.nonsing_inv_mul _ (Int.isUnit_iff.mpr hd), R_one,
      Matrix.mulVecLin_one])).toContinuousLinearEquiv

lemma lin_apply (hd : A.det = 1 ∨ A.det = -1) (v : V n) : lin A hd v = R A *ᵥ v := rfl
lemma lin_symm_apply (hd : A.det = 1 ∨ A.det = -1) (v : V n) :
    (lin A hd).symm v = R A⁻¹ *ᵥ v := rfl

/-- A hyperbolic integral matrix has no eigenvalue that is a root of unity. -/
lemma det_ne (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) {k : ℕ} (hk : 1 ≤ k) :
    (A^k - 1).det ≠ 0 := by
  intro h
  let C : Matrix (Fin n) (Fin n) ℂ := A.map (Int.castRingHom ℂ)
  have e : (Polynomial.aeval C (Polynomial.X^k - 1 : Polynomial ℂ)).det = 0 := by
    have : Polynomial.aeval C (Polynomial.X^k - 1 : Polynomial ℂ) =
        (A^k-1).map (Int.castRingHom ℂ) := by
      rw [map_sub, map_pow, Polynomial.aeval_X, map_one, Matrix.map_sub _ (map_sub _),
        Matrix.map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  rw [Matrix.det_aeval_eq_prod_roots_charpoly, Multiset.prod_eq_zero_iff, Multiset.mem_map] at e
  obtain ⟨μ,hμ,h1⟩ := e
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    sub_eq_zero] at h1
  refine hy μ ?_ ?_
  · have c : ((lin A hd : V n ≃L[ℝ] V n) : V n →L[ℝ] V n).toLinearMap = (R A).mulVecLin := rfl
    have r := Polynomial.isRoot_of_mem_roots hμ
    rw [c, Matrix.charpoly_mulVecLin, Matrix.charpoly_map, Polynomial.aeval_def,
      Polynomial.eval₂_map]
    rw [Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map] at r
    convert r using 2
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : k ≠ 0)).mp
      (by rw [← norm_pow, h1, norm_one])

lemma tor_bijective (hd : A.det = 1 ∨ A.det = -1) : LeftInverse (tor A⁻¹) (tor A) ∧
    RightInverse (tor A⁻¹) (tor A) := by
  constructor <;> intro x <;> rw [← tor_mul]
  · rw [Matrix.nonsing_inv_mul _ (Int.isUnit_iff.mpr hd), tor_one]
  · rw [Matrix.mul_nonsing_inv _ (Int.isUnit_iff.mpr hd), tor_one]

/-- The map `f_A` as a homeomorphism of the torus. -/
def hom (A : Matrix (Fin n) (Fin n) ℤ) (hd : A.det = 1 ∨ A.det = -1) : T n ≃ₜ T n where
  toFun := tor A
  invFun := tor A⁻¹
  left_inv := (tor_bijective hd).1
  right_inv := (tor_bijective hd).2
  continuous_toFun := tor_continuous _
  continuous_invFun := tor_continuous _

/-- The points with rational coordinates. -/
def Rational (x : T n) : Prop := ∃ q : Fin n → ℚ, x = pr fun i => (q i : ℝ)

/-- Step 1: a point with rational coordinates is periodic. -/
lemma rational_periodic (hd : A.det = 1 ∨ A.det = -1) {x : T n} (hx : Rational x) :
    ∃ k, 1 ≤ k ∧ (tor A)^[k] x = x := by
  obtain ⟨q,rfl⟩ := hx
  let N := ∏ i, (q i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  let S : Set (T n) := {y | N • y = 0}
  have fin : S.Finite := by
    refine (Set.Finite.pi' fun _ : Fin n => AddCircle.finite_torsion (1:ℝ) hN).subset ?_
    exact fun y hy i => congrFun hy i
  have start : pr (fun i => (q i : ℝ)) ∈ S := by
    ext i
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    change N • ((q i : ℝ) : UnitAddCircle) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨c * (q i).num, ?_⟩
    have hq : ((q i).den : ℝ) * (q i : ℝ) = (q i).num := by
      exact_mod_cast Rat.den_mul_eq_num (q i)
    have hc' : (N:ℝ) = (q i).den * c := by exact_mod_cast hc
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [hc', ← hq]; ring
  have inv (k : ℕ) : (tor A)^[k] (pr fun i => (q i : ℝ)) ∈ S := by
    rw [tor_iter]
    change N • tor (A^k) _ = 0
    rw [← map_nsmul, show N • pr (fun i => (q i : ℝ)) = 0 from start, map_zero]
  obtain ⟨a,b,hab,e⟩ : ∃ a b : ℕ, a < b ∧
      (tor A)^[a] (pr fun i => (q i : ℝ)) = (tor A)^[b] (pr fun i => (q i : ℝ)) := by
    have := fin.to_subtype
    obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨_, inv k⟩ : S))
    have e := congrArg Subtype.val e
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨a,b,h,e⟩
    · exact ⟨b,a,h,e.symm⟩
  refine ⟨b-a, by omega, ?_⟩
  apply ((tor_bijective hd).1.injective.iterate a)
  rw [← iterate_add_apply, show a + (b-a) = b by omega, e]

/-- Step 1: a periodic point has rational coordinates. -/
lemma periodic_rational (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) {x : T n}
    {k : ℕ} (hk : 1 ≤ k) (h : (tor A)^[k] x = x) : Rational x := by
  obtain ⟨z,rfl⟩ := pr_surjective x
  let B := A^k-1
  have hB : B.det ≠ 0 := det_ne hd hy hk
  have : tor B (pr z) = pr 0 := by
    rw [tor_sub, ← tor_iter, h, tor_one, sub_self]; rfl
  rw [tor_pr] at this
  obtain ⟨m,hm⟩ := pr_eq_iff.mp this
  rw [zero_add] at hm
  refine ⟨fun i => ((B.adjugate *ᵥ m) i : ℚ) / B.det, ?_⟩
  congr 1
  ext i
  have a : R B.adjugate *ᵥ (R B *ᵥ z) = (B.det:ℝ) • z := by
    rw [mulVec_mulVec, ← R_mul, Matrix.adjugate_mul]
    have : R (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) = (B.det:ℝ) • 1 := by
      ext a b
      simp only [R, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [this, smul_mulVec, one_mulVec]
  rw [hm, R_ι] at a
  have := congrFun a i
  simp only [ι, Pi.smul_apply, smul_eq_mul] at this
  simp only [Rat.cast_div, Rat.cast_intCast]
  rw [this]
  have : (B.det:ℝ) ≠ 0 := by exact_mod_cast hB
  field_simp

lemma rational_dense : Dense {x : T n | Rational x} := by
  have d : DenseRange (Pi.map fun (_ : Fin n) (q : ℚ) => (q:ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have := pr_surjective.denseRange.comp d pr_continuous
  refine this.mono ?_
  rintro _ ⟨q,rfl⟩
  exact ⟨q,rfl⟩

/-- Step 2 for `B = A^k - 1`. -/
lemma count (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) {k : ℕ} (hk : 1 ≤ k) :
    {x : T n | (tor A)^[k] x = x}.encard = ((A^k-1).det.natAbs : ℕ∞) := by
  rw [← preimages (det_ne hd hy hk) 0]
  congr 1
  ext x
  simp only [mem_ofPred_eq, tor_iter, tor_sub, tor_one, sub_eq_zero]

/-! ### Step 3: waves -/

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma preserves (hd : A.det = 1 ∨ A.det = -1) : MeasurePreserving (tor A) volume volume :=
  AddMonoidHom.measurePreserving (tor_continuous A) (tor_bijective hd).2.surjective rfl

lemma wave_eq (m : Fin n → ℤ) (x : T n) :
    mFourier m x = (AddCircle.toCircle (∑ i, m i • x i) : ℂ) := by
  have (s : Finset (Fin n)) : (AddCircle.toCircle (∑ i ∈ s, m i • x i) : ℂ) =
      ∏ i ∈ s, AddCircle.fourier (m i) (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add, Circle.coe_mul, ih]
      rfl
  exact (this Finset.univ).symm

/-- Step 3: `e_m ∘ f_A` is the wave with the number `Aᵀ m`. -/
lemma waves (B : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℤ) (x : T n) :
    mFourier m (tor B x) = mFourier (Bᵀ *ᵥ m) x := by
  rw [wave_eq, wave_eq]
  congr 2
  simp only [tor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct, transpose_apply,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

/-- Step 3: the numbers `(Aᵀ)^k m` are all different. -/
lemma distinct (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) {m : Fin n → ℤ}
    (hm : m ≠ 0) : Injective fun k : ℕ => (A^k)ᵀ *ᵥ m := by
  have lt (i j : ℕ) (h : i < j) : (A^i)ᵀ *ᵥ m ≠ (A^j)ᵀ *ᵥ m := by
    intro e
    apply hm
    have hi : ((A^i)ᵀ).det ≠ 0 := by
      rw [det_transpose, det_pow]
      exact pow_ne_zero _ (by rcases hd with h|h <;> rw [h] <;> norm_num)
    have hk : ((A^(j-i)-1)ᵀ).det ≠ 0 := by
      rw [det_transpose]; exact det_ne hd hy (by omega)
    apply Matrix.eq_zero_of_mulVec_eq_zero hk
    apply Matrix.eq_zero_of_mulVec_eq_zero hi
    rw [mulVec_mulVec, ← transpose_mul, sub_mul, one_mul, ← pow_add, show j-i+i = j by omega,
      transpose_sub, sub_mulVec, e, sub_self]
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (lt i j h e).elim
  · exact h
  · exact (lt j i h e.symm).elim

abbrev L2 (n : ℕ) := Lp ℂ 2 (volume : Measure (T n))
abbrev wave (m : Fin n → ℤ) : L2 n := mFourierLp 2 m

/-- Composition with `f_A^k` on the square integrable functions. -/
def U (hd : A.det = 1 ∨ A.det = -1) (k : ℕ) : L2 n →ₗᵢ[ℂ] L2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ ((preserves hd).iterate k)

lemma U_wave (hd : A.det = 1 ∨ A.det = -1) (m : Fin n → ℤ) (k : ℕ) :
    U hd k (wave m) = wave ((A^k)ᵀ *ᵥ m) := by
  apply Lp.ext
  have h := (preserves hd).iterate k
  refine (Lp.coeFn_compMeasurePreserving (wave m) h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (coeFn_mFourierLp 2 m)).trans
      (EventuallyEq.trans (Eventually.of_forall fun x => ?_) (coeFn_mFourierLp 2 _).symm))
  simp only [Function.comp_apply, tor_iter, waves]

/-- Bounded functionals that tend to zero on all waves tend to zero everywhere. -/
lemma vanish (L : ℕ → L2 n →L[ℂ] ℂ) (C : ℝ) (hC : ∀ k, ‖L k‖ ≤ C)
    (h : ∀ m, Tendsto (fun k => L k (wave m)) atTop (𝓝 0)) (f : L2 n) :
    Tendsto (fun k => L k f) atTop (𝓝 0) := by
  let S : Submodule ℂ (L2 n) :=
    { carrier := {f | Tendsto (fun k => L k f) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by simpa using Tendsto.add hf hg
      smul_mem' := fun z f hf => by simpa using Tendsto.const_mul z hf }
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have cl : f ∈ S.topologicalClosure := by
    have : (Submodule.span ℂ (range (wave (n := n)))).topologicalClosure ≤ S.topologicalClosure :=
      Submodule.topologicalClosure_mono (Submodule.span_le.mpr (by rintro _ ⟨m,rfl⟩; exact h m))
    rw [span_mFourierLp_closure_eq_top (by simp)] at this
    exact this trivial
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp cl (ε/(2*(C+1))) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun k => L k g) atTop (𝓝 0) from hg)
    (ε/2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have a := hN k hk
  rw [dist_zero_right] at a ⊢
  rw [dist_eq_norm] at hfg
  have b : ‖L k (f-g)‖ ≤ C * ‖f-g‖ := ((L k).le_opNorm _).trans (by gcongr; exact hC k)
  have c : C * ‖f-g‖ ≤ ε/2 := by
    calc C * ‖f-g‖ ≤ (C+1) * (ε/(2*(C+1))) := by gcongr; linarith
      _ = _ := by field_simp
  calc ‖L k f‖ = ‖L k (f-g) + L k g‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- Step 3: the integrals `∫ e_m(f_A^k x) \overline{e_l(x)} dx` are 0 for large `k`,
unless `m = l = 0`. -/
lemma wave_corr (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) (m l : Fin n → ℤ) :
    Tendsto (fun k => inner ℂ (wave l) (U hd k (wave m))) atTop
      (𝓝 (inner ℂ (wave l) (wave 0) * inner ℂ (wave 0) (wave m))) := by
  have ort (i j : Fin n → ℤ) : inner ℂ (wave i) (wave j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp orthonormal_mFourier i j
  simp_rw [U_wave, ort]
  by_cases hm : m = 0
  · subst m; simp
  have h : ∀ᶠ k : ℕ in atTop, l ≠ (A^k)ᵀ *ᵥ m := by
    by_cases h : ∃ k : ℕ, l = (A^k)ᵀ *ᵥ m
    · obtain ⟨k,rfl⟩ := h
      filter_upwards [eventually_gt_atTop k] with j hj
      exact fun e => hj.ne (distinct hd hy hm e)
    · exact Eventually.of_forall (not_exists.mp h)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with k hk
  rw [ite_eq_right hk]
  simp [Ne.symm hm]

/-- Step 3: the correlations of any two square integrable functions. -/
lemma corr (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) (f g : L2 n) :
    Tendsto (fun k => inner ℂ g (U hd k f)) atTop
      (𝓝 (inner ℂ g (wave 0) * inner ℂ (wave 0) f)) := by
  have one (l : Fin n → ℤ) (f : L2 n) : Tendsto (fun k => inner ℂ (wave l) (U hd k f)) atTop
      (𝓝 (inner ℂ (wave l) (wave 0) * inner ℂ (wave 0) f)) := by
    let L (k : ℕ) : L2 n →L[ℂ] ℂ := (innerSL ℂ (wave l)).comp (U hd k).toContinuousLinearMap -
      (inner ℂ (wave l) (wave 0)) • innerSL ℂ (wave 0)
    have := vanish L (‖wave l‖ + ‖inner ℂ (wave l) (wave (n := n) 0)‖ * ‖wave (n := n) 0‖)
      (fun k => ?_) (fun m => ?_) f
    · exact tendsto_sub_nhds_zero_iff.mp this
    · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [innerSL_apply_norm]
        exact mul_le_of_le_one_right (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)
      · rw [norm_smul, innerSL_apply_norm]
    · exact tendsto_sub_nhds_zero_iff.mpr (wave_corr hd hy m l)
  let L (k : ℕ) : L2 n →L[ℂ] ℂ := innerSL ℂ (U hd k f) - (inner ℂ f (wave 0)) • innerSL ℂ (wave 0)
  have := vanish L (‖f‖ + ‖inner ℂ f (wave (n := n) 0)‖ * ‖wave (n := n) 0‖)
    (fun k => ?_) (fun l => ?_) g
  · have c := (Complex.continuous_conj.tendsto _).comp (tendsto_sub_nhds_zero_iff.mp this)
    change Tendsto (fun k => starRingEnd ℂ (inner ℂ (U hd k f) g)) atTop
      (𝓝 (starRingEnd ℂ (inner ℂ f (wave 0) * inner ℂ (wave 0) g))) at c
    simp only [map_mul, inner_conj_symm] at c
    rw [mul_comm]; exact c
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [innerSL_apply_norm, LinearIsometry.norm_map]
    · rw [norm_smul, innerSL_apply_norm]
  · have c := (Complex.continuous_conj.tendsto _).comp (one l f)
    refine tendsto_sub_nhds_zero_iff.mpr ?_
    simp only [comp_def, map_mul, inner_conj_symm] at c
    change Tendsto _ _ (𝓝 (inner ℂ f (wave 0) * inner ℂ (wave 0) (wave l)))
    rw [mul_comm]; exact c

def ind (s : Set (T n)) (h : MeasurableSet s) : L2 n :=
  indicatorConstLp 2 h (measure_ne_top volume s) (1 : ℂ)

lemma constant : wave 0 = ind (n := n) Set.univ MeasurableSet.univ := by
  apply Lp.ext
  apply (coeFn_mFourierLp 2 (0 : Fin n → ℤ)).trans
  apply EventuallyEq.trans _ indicatorConstLp_coeFn.symm
  simp [mFourier_zero]
  exact EventuallyEq.rfl

lemma pair {s t : Set (T n)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    inner ℂ (ind s hs) (ind t ht) = (volume.real (s ∩ t) : ℂ) :=
  L2.inner_indicatorConstLp_one_indicatorConstLp_one hs ht

/-- Step 3: `f_A` is mixing. -/
theorem mixing (hd : A.det = 1 ∨ A.det = -1) (hy : Hyperbolic (lin A hd)) (S S' : Set (T n))
    (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    Tendsto (fun k => volume.real ((tor A)^[k] ⁻¹' S ∩ S')) atTop
      (𝓝 (volume.real S * volume.real S')) := by
  have h := corr hd hy (ind S hS) (ind S' hS')
  have it (k : ℕ) : U hd k (ind S hS) = ind ((tor A)^[k] ⁻¹' S)
      (hS.preimage ((preserves hd).iterate k).measurable) := rfl
  simp_rw [it, constant, pair, Set.univ_inter, Set.inter_univ] at h
  simpa [Function.comp_def, Set.inter_comm S', mul_comm] using
    (Complex.continuous_re.tendsto _).comp h

/-- top.hyperbolic-dynamics.toral.proof. For a hyperbolic integral matrix with determinant 1 or -1:
the map of the torus is a homeomorphism that preserves the Haar measure; (a) the periodic points are
the points with rational coordinates, and they are dense; (b) the number of points with period `k` is
`|det (A^k - 1)|`; (c) the map is mixing, so images of open sets meet every open set. -/
theorem toral (A : Matrix (Fin n) (Fin n) ℤ) (hd : A.det = 1 ∨ A.det = -1)
    (hy : Hyperbolic (lin A hd)) :
    IsHomeomorph (tor A) ∧ MeasurePreserving (tor A) volume volume ∧
    ((∀ x : T n, (∃ k, 1 ≤ k ∧ (tor A)^[k] x = x) ↔ Rational x) ∧
      Dense {x : T n | ∃ k, 1 ≤ k ∧ (tor A)^[k] x = x}) ∧
    (∀ k, 1 ≤ k → {x : T n | (tor A)^[k] x = x}.encard = ((A^k-1).det.natAbs : ℕ∞)) ∧
    (∀ S S' : Set (T n), MeasurableSet S → MeasurableSet S' →
      Tendsto (fun k => volume.real ((tor A)^[k] ⁻¹' S ∩ S')) atTop
        (𝓝 (volume.real S * volume.real S'))) ∧
    ∀ O W : Set (T n), IsOpen O → IsOpen W → O.Nonempty → W.Nonempty →
      ∀ᶠ k : ℕ in atTop, ((tor A)^[k] '' O ∩ W).Nonempty := by
  have per (x : T n) : (∃ k, 1 ≤ k ∧ (tor A)^[k] x = x) ↔ Rational x :=
    ⟨fun ⟨_,hk,h⟩ => periodic_rational hd hy hk h, rational_periodic hd⟩
  refine ⟨(hom A hd).isHomeomorph, preserves hd, ⟨per, ?_⟩, fun k => count hd hy, mixing hd hy, ?_⟩
  · simp_rw [per]; exact rational_dense
  · intro O W hO hW hO' hW'
    have h := mixing hd hy W O hW.measurableSet hO.measurableSet
    have pos : 0 < volume.real W * volume.real O :=
      mul_pos (ENNReal.toReal_pos (hW.measure_pos _ hW').ne' (measure_ne_top _ _))
        (ENNReal.toReal_pos (hO.measure_pos _ hO').ne' (measure_ne_top _ _))
    filter_upwards [h.eventually (lt_mem_nhds pos)] with k hk
    have : ((tor A)^[k] ⁻¹' W ∩ O).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro e
      rw [e] at hk
      simp at hk
    obtain ⟨x,hx,hx'⟩ := this
    exact ⟨_, ⟨x,hx',rfl⟩, hx⟩

end
end Arche.Lessons.HyperbolicDynamics.Toral
