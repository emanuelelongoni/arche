import Mathlib

open Polynomial Matrix
namespace Arche.Lessons.Exterior.Endomorphisms
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- lin.exterior.surjective-injective.proof-by-the-determinant -/
theorem byDet (A : Matrix ι ι R) (h : Function.Surjective A.mulVec) :
    Function.Injective A.mulVec := by
  choose b hb using fun j => h (Pi.single j 1)
  let B : Matrix ι ι R := of fun i j => b j i
  have inv : A * B = 1 := by
    ext i j
    simpa [B, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun (hb j) i
  have unit : A.det * B.det = 1 := by rw [← det_mul, inv, det_one]
  cases isEmpty_or_nonempty ι with
  | inl he => exact Function.injective_of_subsingleton _
  | inr hn =>
    intro x y he
    have hz : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
    have hd := congrArg A.adjugate.mulVec hz
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at hd
    have ht := congrArg (B.det • ·) hd
    rw [smul_smul, mul_comm, unit, one_smul, smul_zero] at ht
    exact sub_eq_zero.mp ht

private lemma combine {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    (D : Matrix ι ι S) (e : ι → N) (h : ∀ i, ∑ j, D i j • e j = 0) (i : ι) :
    D.det • e i = 0 := by
  have step : ∑ j, (D.adjugate * D) i j • e j = 0 := by
    simp_rw [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, h, smul_zero, Finset.sum_const_zero]
  rw [adjugate_mul] at step
  simpa [Matrix.one_apply, ite_smul] using step

/-- The generator argument also covers nonfree finitely generated modules. -/
theorem generators {M : Type*} [AddCommGroup M] [Module R M] (T : M →ₗ[R] M)
    (e : ι → M) (gen : ∀ x, ∃ c : ι → R, ∑ j, c j • e j = x)
    (h : Function.Surjective T) : Function.Injective T := by
  choose y hy using fun i => h (e i)
  choose b hb using fun i => gen (y i)
  have rel (i : ι) : ∑ j, b i j • T (e j) = e i := by
    simpa using (congrArg T (hb i)).trans (hy i)
  let F := Module.AEval'.of T
  let D : Matrix ι ι R[X] := 1 - (X : R[X]) • (Matrix.of b).map (C : R →+* R[X])
  have sys (i : ι) : ∑ j, D i j • F (e j) = 0 := by
    simp only [D, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.smul_apply,
      Matrix.map_apply, of_apply, smul_eq_mul, mul_smul, Module.AEval.C_smul,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    simp_rw [smul_comm (X : R[X]), F, Module.AEval'.X_smul_of, ← map_smul,
      ← map_sum]
    simp [rel]
  have kill (x : M) : D.det • F x = 0 := by
    obtain ⟨c, rfl⟩ := gen x
    rw [map_sum, Finset.smul_sum]
    simp_rw [map_smul, smul_comm D.det, combine D _ sys, smul_zero, Finset.sum_const_zero]
  have atZero : D.map (constantCoeff : R[X] →+* R) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [D, Matrix.one_apply, h]
  have hd : constantCoeff D.det = 1 := by
    rw [RingHom.map_det]
    exact (congrArg Matrix.det atZero).trans det_one
  obtain ⟨p, hp⟩ : X ∣ (1 - D.det : R[X]) := by
    rw [X_dvd_iff]
    change constantCoeff (1 - D.det) = 0
    rw [map_sub, map_one, hd, sub_self]
  have recover (x : M) : F x = p • F (T x) := by
    have q := congrArg (fun a : R[X] => a • F x) hp
    change (1 - D.det) • F x = (X * p) • F x at q
    rw [sub_smul, one_smul, kill, sub_zero, mul_comm, mul_smul] at q
    exact q.trans (congrArg (p • ·) (Module.AEval'.X_smul_of T x))
  intro x y he
  exact F.injective (by rw [recover x, recover y, he])

/-- lin.exterior.surjective-injective.proof-by-an-annihilating-polynomial -/
theorem byPolynomial (A : Matrix ι ι R) (h : Function.Surjective A.mulVec) :
    Function.Injective A.mulVec := by
  apply generators A.mulVecLin (fun i => Pi.single i 1) _ h
  intro x
  refine ⟨x, ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- lin.exterior.false-injective-surjective.witness -/
theorem twice :
    let A : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    Function.Injective A.mulVec ∧ ¬ Function.Surjective A.mulVec ∧
      A.det ≠ 0 ∧ ¬ IsUnit A.det := by
  intro A
  refine ⟨?_, ?_, by simp [A], by norm_num [A, Int.isUnit_iff]⟩
  · intro x y h
    ext i
    fin_cases i
    simpa [A, mulVec, dotProduct] using congrFun h 0
  · intro h
    obtain ⟨x, hx⟩ := h (fun _ => 1)
    have ht := congrFun hx 0
    simp [A, mulVec, dotProduct] at ht
    omega

theorem criterion (A : Matrix ι ι R) : Function.Surjective A.mulVec ↔ IsUnit A.det :=
  mulVec_surjective_iff_isUnit.trans A.isUnit_iff_isUnit_det

theorem fieldCriterion {K : Type*} [Field K] (A : Matrix ι ι K) :
    Function.Surjective A.mulVec ↔ A.det ≠ 0 :=
  (criterion A).trans isUnit_iff_ne_zero

end Arche.Lessons.Exterior.Endomorphisms
