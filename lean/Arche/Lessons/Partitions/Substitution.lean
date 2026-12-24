import Mathlib

namespace Arche.Lessons.Partitions.Substitution
open PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable section
variable {R : Type*} [CommRing R] {G F : R⟦X⟧}

section Limits
variable [UniformSpace R] [DiscreteUniformity R]
attribute [local instance] DiscreteTopology.instContinuousSMul

open Filter Finset
open scoped Topology

omit [UniformSpace R] [DiscreteUniformity R] in
lemma finiteCoeff (h : constantCoeff G = 0) (A : R⟦X⟧) (n : ℕ) :
    coeff n (A.subst G) = ∑ i ∈ range (n+1), coeff i A * coeff n (G^i) := by
  rw [coeff_subst' (.of_constantCoeff_zero' h),
    finsum_eq_sum_of_support_subset (s := range (n+1))]
  · rfl
  intro i hi
  by_contra hn
  simp only [mem_coe,mem_range] at hn
  exact hi (by simp [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd
    (X_dvd_iff.mpr h) i) n (by omega)])

omit [DiscreteUniformity R] in
lemma expansion (h : constantCoeff G = 0) (A : R⟦X⟧) :
    HasSum (fun i => C (coeff i A) * G ^ i) (A.subst G) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [finiteCoeff h]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (range (n+1))] with t ht
  simp only [coeff_C_mul]
  apply sum_subset ht
  intro i _ hi
  rw [mem_range] at hi
  rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) i) n (by omega),mul_zero]

lemma throughLimit (h : constantCoeff G = 0) {ι : Type*} {l : Filter ι}
    {a : ι → R⟦X⟧} {A : R⟦X⟧} (ha : Tendsto a l (𝓝 A)) :
    Tendsto (fun i => (a i).subst G) l (𝓝 (A.subst G)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto] at ha ⊢
  intro n
  simp only [finiteCoeff h]
  exact tendsto_finsetSum _ (fun i _ => (ha i).mul_const _)

lemma polynomialRules (h : constantCoeff G = 0) (A B : R⟦X⟧) :
    (A+B).subst G = A.subst G + B.subst G ∧ (A*B).subst G = A.subst G * B.subst G := by
  have ha := WithPiTopology.tendsto_trunc_atTop R A
  have hb := WithPiTopology.tendsto_trunc_atTop R B
  have hg := HasSubst.of_constantCoeff_zero' h
  constructor
  · apply tendsto_nhds_unique (throughLimit h (ha.add hb))
    apply ((throughLimit h ha).add (throughLimit h hb)).congr
    intro n
    simp only [← Polynomial.coe_add,subst_coe hg,map_add]
  apply tendsto_nhds_unique (throughLimit h (ha.mul hb))
  apply ((throughLimit h ha).mul (throughLimit h hb)).congr
  intro n
  simp only [← Polynomial.coe_mul,subst_coe hg,map_mul]

lemma transport (h : constantCoeff G = 0) {a : ℕ → R⟦X⟧} {A : R⟦X⟧}
    (ha : HasSum a A) : HasSum (fun i => (a i).subst G) (A.subst G) := by
  apply (throughLimit h (a := fun t : Finset ℕ => ∑ i ∈ t, a i) ha).congr
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; ext n; simp [finiteCoeff h]
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi,(polynomialRules h _ _).1,ih]

/-- comb.partitions.substitution.proof (a). Extend polynomial identities by
coefficientwise convergence, checking composition on individual monomials. -/
theorem rules (h : constantCoeff G = 0) (A B H : R⟦X⟧) (hh : constantCoeff H = 0) :
    HasSum (fun i => C (coeff i A) * G ^ i) (A.subst G) ∧
    (A+B).subst G = A.subst G + B.subst G ∧
    (A*B).subst G = A.subst G * B.subst G ∧
    (∀ a : ℕ → R⟦X⟧, HasSum a A → HasSum (fun i => (a i).subst G) (A.subst G)) ∧
    PowerSeries.subst H (A.subst G) = A.subst (G.subst H) := by
  have ht := HasSubst.of_constantCoeff_zero' hh
  refine ⟨expansion h A, (polynomialRules h A B).1, (polynomialRules h A B).2,
    fun _ => transport h, ?_⟩
  have hz : constantCoeff (G.subst H) = 0 := constantCoeff_subst_eq_zero hh G h
  have s := transport hh (expansion h A)
  have power (n : ℕ) : PowerSeries.subst H (G^n) = (G.subst H)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,← coe_substAlgHom ht,map_one]
    | succ n ih => rw [pow_succ,pow_succ,(polynomialRules hh _ _).2,ih]
  simp only [(polynomialRules hh _ _).2, power, subst_C] at s
  exact s.unique (expansion hz A)
end Limits

lemma linear (hf : constantCoeff F = 0) (G : R⟦X⟧) :
    coeff 1 (G.subst F) = coeff 1 G * coeff 1 F := by
  rw [coeff_subst' (.of_constantCoeff_zero' hf), finsum_eq_single _ 1]
  · simp
  rintro (_|_|i) hi
  · simp [coeff_one]
  · contradiction
  · simp [coeff_one_pow, hf]

-- A change first visible in degree n cannot affect degree n of higher powers.
lemma triangular {B : R⟦X⟧} (hf : constantCoeff F = 0) (hb : constantCoeff B = 0)
    (n : ℕ) (e : ∀ i < n, coeff i F = coeff i B) (G : R⟦X⟧) :
    coeff n (G.subst F) - coeff n (G.subst B) =
      coeff 1 G * (coeff n F - coeff n B) := by
  have d : X ^ n ∣ F - B := X_pow_dvd_iff.mpr (by simp +contextual [e])
  have higher (i : ℕ) : coeff n (F^(i+2)) = coeff n (B^(i+2)) := by
    have dv : X^(n+1) ∣ F^(i+2) - B^(i+2) := by
      rw [pow_succ X, show F^(i+2) - B^(i+2) =
        (F^(i+1)-B^(i+1))*F + (F-B)*B^(i+1) by ring]
      exact dvd_add (mul_dvd_mul (d.trans (sub_dvd_pow_sub_pow _ _ _)) (X_dvd_iff.mpr hf))
        (mul_dvd_mul d ((X_dvd_iff.mpr hb).trans (dvd_pow_self _ (by omega))))
    simpa [sub_eq_zero] using X_pow_dvd_iff.mp dv n (by omega)
  have f := HasSubst.of_constantCoeff_zero' hf
  have b := HasSubst.of_constantCoeff_zero' hb
  rw [coeff_subst' f, coeff_subst' b, ← finsum_sub_distrib
    (coeff_subst_finite' f G n) (coeff_subst_finite' b G n), finsum_eq_single _ 1]
  · simp [mul_sub]
  rintro (_|_|i) hi <;> simp [higher] at *

def solve (G : R⟦X⟧) (u : IsUnit (coeff 1 G)) : ℕ → R
  | 0 => 0
  | n+1 => ↑u.unit⁻¹ * (coeff (n+1) (X : R⟦X⟧) -
      coeff (n+1) (G.subst (∑ i : Fin (n+1), C (solve G u i.val) * X^i.val)))

lemma rightInverse (h : constantCoeff G = 0) (u : IsUnit (coeff 1 G)) :
    ∃! F : R⟦X⟧, constantCoeff F = 0 ∧ G.subst F = X := by
  let A := mk (solve G u)
  have ha : constantCoeff A = 0 := by simp [A,solve]
  have sol : G.subst A = X := by
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_X]
      exact constantCoeff_subst_eq_zero ha G h
    | succ n =>
      let B := ∑ i : Fin (n+1), C (solve G u i.val) * X ^ i.val
      have agree (j : ℕ) (hj : j < n+1) : coeff j A = coeff j B := by
        simp +contextual [A, B, coeff_X_pow,
          Finset.sum_eq_single (⟨j,hj⟩ : Fin (n+1)), Fin.ext_iff, @eq_comm _ j]
      have hb : constantCoeff B = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, ← agree 0 (by omega),
          coeff_zero_eq_constantCoeff_apply, ha]
      have z : coeff (n+1) B = 0 := by
        unfold B
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      have t := triangular ha hb (n+1) agree G
      rw [z,sub_zero,show coeff (n+1) A = ↑u.unit⁻¹ *
        (coeff (n+1) X - coeff (n+1) (G.subst B)) by rw [show A = mk (solve G u) from rfl,coeff_mk,solve],
        ← mul_assoc, u.mul_val_inv, one_mul] at t
      exact sub_left_inj.mp t
  refine ⟨A, ⟨ha, sol⟩, ?_⟩
  rintro B ⟨hb, eq⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have t := triangular hb ha n ih G
    rw [eq, sol, sub_self, mul_sub] at t
    exact u.mul_left_cancel (sub_eq_zero.mp t.symm)

/-- comb.partitions.substitution.proof (b). Solve triangular equations,
then invert the inverse and associate the three substitutions. -/
theorem inverse (h : constantCoeff G = 0) :
    ((∃ F : R⟦X⟧, constantCoeff F = 0 ∧ G.subst F = X) ↔ IsUnit (coeff 1 G)) ∧
    (∀ F : R⟦X⟧, constantCoeff F = 0 → G.subst F = X →
      F.subst G = X ∧ ∀ B : R⟦X⟧, constantCoeff B = 0 → G.subst B = X → B = F) := by
  have lin (F : R⟦X⟧) (hf : constantCoeff F = 0) (e : G.subst F = X) :
      coeff 1 G * coeff 1 F = 1 := by rw [← linear hf G, e, coeff_one_X]
  refine ⟨⟨fun ⟨F,hf,e⟩ => IsUnit.of_mul_eq_one _ (lin F hf e),
    fun u => (rightInverse h u).exists⟩, ?_⟩
  intro F hf e
  have u := IsUnit.of_mul_eq_one _ (lin F hf e)
  have v := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (lin F hf e))
  obtain ⟨H, hh, he⟩ := (rightInverse hf v).exists
  have hs := HasSubst.of_constantCoeff_zero' hh
  let : UniformSpace R := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  have t := (rules hf G G H hh).2.2.2.2
  rw [e, subst_X hs, he, X_subst] at t
  exact ⟨t ▸ he, fun B hb eb => (rightInverse h u).unique ⟨hb,eb⟩ ⟨hf,e⟩⟩

/-- comb.partitions.substitution.proof. Both the continuous substitution
laws and the criterion for a unique two-sided inverse. -/
theorem certificate [UniformSpace R] [DiscreteUniformity R] (h : constantCoeff G = 0) :
    (∀ A B H : R⟦X⟧, constantCoeff H = 0 →
      HasSum (fun i => C (coeff i A) * G ^ i) (A.subst G) ∧
      (A+B).subst G = A.subst G + B.subst G ∧
      (A*B).subst G = A.subst G * B.subst G ∧
      (∀ a : ℕ → R⟦X⟧, HasSum a A → HasSum (fun i => (a i).subst G) (A.subst G)) ∧
      PowerSeries.subst H (A.subst G) = A.subst (G.subst H)) ∧
    ((∃ F : R⟦X⟧, constantCoeff F = 0 ∧ G.subst F = X) ↔ IsUnit (coeff 1 G)) ∧
    (∀ F : R⟦X⟧, constantCoeff F = 0 → G.subst F = X →
      F.subst G = X ∧ ∀ B : R⟦X⟧, constantCoeff B = 0 → G.subst B = X → B = F) :=
  ⟨rules h, inverse h⟩

end
end Arche.Lessons.Partitions.Substitution
