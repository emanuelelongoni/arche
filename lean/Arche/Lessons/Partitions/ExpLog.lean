import Mathlib

namespace Arche.Lessons.Partitions.ExpLog
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology Topology
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R] {A B D : R⟦X⟧}
local notation "δ" => PowerSeries.derivative
def E (A : R⟦X⟧) : R⟦X⟧ := (exp R).subst A
def L (D : R⟦X⟧) : R⟦X⟧ := (log R).subst (D-1)

lemma ec (h : constantCoeff A = 0) : constantCoeff (E A) = 1 := by
  change MvPowerSeries.constantCoeff _ = _
  rw [E, constantCoeff_subst_of_constantCoeff_zero h, constantCoeff_exp, map_one]

lemma lc (h : constantCoeff D = 1) : constantCoeff (L D) = 0 :=
  constantCoeff_subst_eq_zero (show constantCoeff (D-1) = 0 by simp [h]) _ constantCoeff_log

-- Step 1. Differentiate the two substituted sums.
lemma de (h : constantCoeff A = 0) : δ (E A) = E A * δ A := by
  have shift : δ (exp R) = exp R := by
    ext j
    rw [coeff_derivative,coeff_exp,coeff_exp,show (j:R)+1 = algebraMap ℚ R ((j:ℚ)+1) by simp,
      ← map_mul]
    apply congrArg (algebraMap ℚ R)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    field_simp
  unfold E
  rw [derivative_subst (.of_constantCoeff_zero' h), shift]

lemma dl (h : constantCoeff D = 1) : δ (L D) * D = δ D := by
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (D-1) = 0 by simp [h])
  have alternating (j : ℕ) : coeff j (δ (log R)) = (-1:R)^j := by
    rw [coeff_derivative,coeff_log,ite_eq_right (by omega),
      show (j:R)+1 = algebraMap ℚ R ((j:ℚ)+1) by simp,← map_mul,Nat.cast_add_one,
      div_mul_cancel₀ _ (by positivity),pow_add (-1:ℚ) (j+1) 1,pow_succ]
    simp
  have geometric : δ (log R) * (1+X) = 1 := by
    ext j
    rw [mul_add,mul_one,map_add]
    cases j with
    | zero => simp [alternating]
    | succ j => rw [coeff_succ_mul_X,alternating,alternating,pow_succ]; simp [coeff_one]
  have geo := congrArg (PowerSeries.subst (D-1)) geometric
  rw [subst_mul hs, subst_add hs, subst_X hs, ← coe_substAlgHom hs, map_one, coe_substAlgHom] at geo
  change (δ (log R)).subst (D-1) * (1 + (D-1)) = (1 : R⟦X⟧) at geo
  rw [add_comm 1, sub_add_cancel] at geo
  unfold L
  rw [derivative_subst hs, map_sub, derivative_one, sub_zero, mul_right_comm, geo, one_mul]

lemma determined (e : δ A = δ B) (h : constantCoeff A = constantCoeff B) : A = B := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h
  | succ n =>
    have t := congrArg (coeff n) e
    rw [coeff_derivative, coeff_derivative] at t
    have u : IsUnit ((n:R)+1) := by
      simpa using (isUnit_iff_ne_zero.mpr (by positivity : (n:ℚ)+1 ≠ 0)).map (algebraMap ℚ R)
    exact u.mul_right_cancel t

/-- comb.partitions.exp-log.proof (a). The logarithmic derivative recovers A;
the derivative of exp(log D) times the inverse of D vanishes. -/
theorem inverse (ha : constantCoeff A = 0) (hd : constantCoeff D = 1) :
    constantCoeff (E A) = 1 ∧ constantCoeff (L D) = 0 ∧ L (E A) = A ∧ E (L D) = D := by
  refine ⟨ec ha, lc hd, determined ?_ ((lc (ec ha)).trans ha.symm), ?_⟩
  · have u := isUnit_iff_constantCoeff.mpr ((ec ha).symm ▸ isUnit_one : IsUnit (constantCoeff (E A)))
    exact u.mul_right_cancel ((dl (ec ha)).trans ((de ha).trans (mul_comm _ _)))
  · obtain ⟨U, rfl⟩ := isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff D) by simp [hd])
    let V : R⟦X⟧ := ↑U⁻¹
    have uv : (U : R⟦X⟧) * V = 1 := U.val_inv
    have cv := congrArg constantCoeff uv
    rw [map_mul, hd, one_mul, map_one] at cv
    have ratio : E (L ↑U) * V = 1 := by
      apply determined
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, de (lc hd), derivative_one,
          show δ V = -V^2 * δ ↑U from derivative_inv U, ← dl hd]
        linear_combination -(E (L ↑U) * V * δ (L ↑U)) * uv
      · rw [map_mul, ec (lc hd), cv, one_mul, map_one]
    exact (U⁻¹).isUnit.mul_right_cancel (ratio.trans uv.symm)

section
variable [UniformSpace R] [DiscreteUniformity R]
attribute [local instance] DiscreteTopology.instContinuousSMul
def term (A : R⟦X⟧) (n : ℕ) := C (algebraMap ℚ R (1 / n.factorial)) * A^n

lemma series (h : constantCoeff A = 0) : HasSum (term A) (E A) := by
  have hs := HasSubst.of_constantCoeff_zero' h
  have t := (PowerSeries.hasSum_of_monomials_self (exp R)).map
    (substAlgHom (R := R) hs) (by rw [substAlgHom_eq_aeval hs]; exact continuous_aeval _)
  convert t using 1
  funext n
  have e : monomial n (coeff n (exp R)) = C (coeff n (exp R)) * X^n := by
    ext j
    rw [coeff_monomial, coeff_C_mul_X_pow]
  rw [Function.comp_apply, e, coe_substAlgHom, subst_mul hs, subst_pow hs, subst_X hs, subst_C, coeff_exp]
  rfl
  rw [coe_substAlgHom]; rfl

omit [UniformSpace R] [DiscreteUniformity R] in
lemma binomial (A B : R⟦X⟧) (n : ℕ) :
    term (A+B) n = ∑ p ∈ antidiagonal n, term A p.1 * term B p.2 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [term, add_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have fact : (n.choose i : ℚ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
  have q : (1 / (n.factorial:ℚ)) * n.choose i =
      (1 / (i.factorial:ℚ)) * (1 / (n-i).factorial) := by
    field_simp
    linear_combination fact
  have m := congrArg (C.comp (algebraMap ℚ R)) q
  simp only [RingHom.comp_apply, map_mul, map_natCast] at m
  linear_combination A^i * B^(n-i) * m

lemma addition (ha : constantCoeff A = 0) (hb : constantCoeff B = 0) :
    E (A+B) = E A * E B := by
  have both : Summable (fun p : ℕ × ℕ => term A p.1 * term B p.2) := by
    rw [WithPiTopology.summable_iff_summable_coeff]
    intro n
    refine summable_of_hasFiniteSupport ((Set.finite_Iic (n,n)).subset ?_)
    rintro ⟨i,j⟩ hp
    by_contra hn
    have lt : n < i+j := by simp [Prod.le_def] at hn; omega
    have dvd : X^(i+j) ∣ term A i * term B j := by
      rw [pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha) _) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hb) _) _)
    exact hp (X_pow_dvd_iff.mp dvd n lt)
  rw [← (series ha).tsum_eq, ← (series hb).tsum_eq,
    (series ha).summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (series hb).summable both]
  simp_rw [← binomial]
  exact (series (by simp [ha,hb] : constantCoeff (A+B) = 0)).tsum_eq.symm

omit [UniformSpace R] [DiscreteUniformity R] in
/-- comb.partitions.exp-log.proof (b), finite identities. -/
theorem laws (ha : constantCoeff A = 0) (hb : constantCoeff B = 0)
    {F : R⟦X⟧} (hd : constantCoeff D = 1) (hf : constantCoeff F = 1) :
    E (A+B) = E A * E B ∧ L (D*F) = L D + L F := by
  let : UniformSpace R := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  refine ⟨addition ha hb, ?_⟩
  have t := addition (lc hd) (lc hf)
  rw [(inverse ha hd).2.2.2, (inverse hb hf).2.2.2] at t
  rw [← t]
  exact (inverse (by simp [lc hd,lc hf]) hd).2.2.1

/-- comb.partitions.exp-log.proof (b), coefficientwise limit of finite products. -/
theorem infinite {ι : Type*} (a : ι → R⟦X⟧) (h : ∀ i, constantCoeff (a i) = 0)
    (s : HasSum a A) : HasProd (fun i => E (a i)) (E A) := by
  have fin (t : Finset ι) : ∏ i ∈ t, E (a i) = E (∑ i ∈ t, a i) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [prod_empty, sum_empty]
      symm
      apply HasSum.unique (series (map_zero constantCoeff))
      simpa [term] using (hasSum_single (f := term (0 : R⟦X⟧)) 0 (by intro i hi; simp [term, zero_pow hi]))
    | @insert i t hi ih =>
      rw [prod_insert hi, sum_insert hi, ih, addition (h i) (by simp [h])]
  change Tendsto (fun t : Finset ι => ∏ i ∈ t, E (a i)) atTop _
  simp_rw [fin]
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  have ev (j : ℕ) : ∀ᶠ t : Finset ι in atTop, coeff j (∑ i ∈ t, a i) = coeff j A :=
    ((WithPiTopology.tendsto_iff_coeff_tendsto R (fun t : Finset ι => ∑ i ∈ t, a i) atTop A).mp s j).eventually
        (show ∀ᶠ x in 𝓝 (coeff j A), x = coeff j A by simp [nhds_discrete])
  have ha : constantCoeff A = 0 := by
    obtain ⟨t, ht⟩ := (ev 0).exists
    simpa [coeff_zero_eq_constantCoeff_apply, h] using ht.symm
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all_finite (Set.finite_Iic n) |>.mpr (fun j _ => ev j)] with t ht
  have d : X^(n+1) ∣ A - ∑ i ∈ t, a i := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, ht j (Nat.le_of_lt_succ hj), sub_self]
  unfold E
  rw [coeff_subst' (.of_constantCoeff_zero' ha), coeff_subst' (.of_constantCoeff_zero' (by simp [h]))]
  apply finsum_congr
  intro i
  have q := X_pow_dvd_iff.mp (d.trans (sub_dvd_pow_sub_pow _ _ i)) n (by omega)
  rw [map_sub, sub_eq_zero] at q
  rw [q]

/-- comb.partitions.exp-log.proof. Both inverse identities, the finite
sum and product laws and the convergent exponential product. -/
theorem certificate :
    (∀ A D : R⟦X⟧, constantCoeff A = 0 → constantCoeff D = 1 →
      constantCoeff (E A) = 1 ∧ constantCoeff (L D) = 0 ∧ L (E A) = A ∧ E (L D) = D) ∧
    (∀ A B D F : R⟦X⟧, constantCoeff A = 0 → constantCoeff B = 0 →
      constantCoeff D = 1 → constantCoeff F = 1 →
      E (A+B) = E A * E B ∧ L (D*F) = L D + L F) ∧
    (∀ (a : ℕ → R⟦X⟧) (A : R⟦X⟧), (∀ i, constantCoeff (a i) = 0) →
      HasSum a A → HasProd (fun i => E (a i)) (E A)) :=
  ⟨fun _ _ => inverse, fun _ _ _ _ h g => laws h g,fun a _ => infinite a⟩
end
end
end Arche.Lessons.Partitions.ExpLog
