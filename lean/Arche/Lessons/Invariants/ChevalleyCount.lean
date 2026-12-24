import Arche.Lessons.Invariants.ChevalleyGenerators
import Arche.Lessons.Invariants.Molien
namespace Arche.Lessons.Invariants.ChevalleyCount
noncomputable section
open Finset Module Arche.Lessons.Invariants.Invariant Arche.Lessons.Invariants.Molien
open Arche.Lessons.Invariants.ChevalleyFree (component_aeval aeval_homogeneous aeval_fixed)
open Arche.Lessons.Invariants.ChevalleyGenerators (IsReflection isReflection_iff)
open scoped DualNumber

/-! ### Value and derivative at `t = 1` of an identity between rational power series -/
section Transfer

/-- If power series `s k` with a linear relation are the fractions `N k / D k` of polynomials, then
the values of the fractions under a substitution `L` satisfy the same relation, as soon as all
`L (D k)` are units. -/
lemma transfer {κ R : Type*} [CommRing R] [Algebra ℂ R] (S : Finset κ) (c : κ → ℂ)
    (D N : κ → Polynomial ℂ) (s : κ → PowerSeries ℂ)
    (h : ∀ k ∈ S, (D k : PowerSeries ℂ) * s k = N k) (hs : ∑ k ∈ S, PowerSeries.C (c k) * s k = 0)
    (L : Polynomial ℂ →ₐ[ℂ] R) (t : κ → R) (ht : ∀ k ∈ S, L (D k) * t k = L (N k))
    (hu : ∀ k ∈ S, IsUnit (L (D k))) : ∑ k ∈ S, algebraMap ℂ R (c k) * t k = 0 := by
  classical
  have poly : ∑ k ∈ S, Polynomial.C (c k) * N k * ∏ j ∈ S.erase k, D j = 0 := by
    apply Polynomial.coe_injective ℂ
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp only [map_mul, map_prod, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_zero]
    calc _ = ∑ k ∈ S, (∏ j ∈ S, (D j : PowerSeries ℂ)) * (PowerSeries.C (c k) * s k) := by
          refine sum_congr rfl fun k hk => ?_
          rw [← h k hk, ← mul_prod_erase S _ hk]; ring
      _ = 0 := by rw [← mul_sum, hs, mul_zero]
  have img := congrArg L poly
  rw [map_sum, map_zero] at img
  have u : IsUnit (∏ j ∈ S, L (D j)) := by
    rw [IsUnit.prod_iff]; exact hu
  apply u.mul_left_cancel
  rw [mul_zero, ← img, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_mul, map_mul, map_prod, ← ht k hk, ← mul_prod_erase S _ hk, Polynomial.C_eq_algebraMap,
    AlgHom.commutes]
  ring

/-- Substitution of `1 + ε` with `ε ^ 2 = 0`: it records the value and the derivative at `1`. -/
def near : Polynomial ℂ →ₐ[ℂ] ℂ[ε] := Polynomial.aeval (1 + DualNumber.eps)

lemma isUnit_of_fst {a : ℂ[ε]} (h : a.fst ≠ 0) : IsUnit a :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h.isUnit

end Transfer

section Factors

/-- The polynomial `1 + t + ⋯ + t ^ (d - 1)`. -/
def cyclo (d : ℕ) : Polynomial ℂ := ∑ j ∈ range d, Polynomial.X ^ j

lemma cyclo_mul {d : ℕ} (hd : 0 < d) :
    (cyclo d : PowerSeries ℂ) * ((1 - PowerSeries.X) * geometric d 1) = 1 := by
  have g := geometric_mul hd 1
  rw [map_one, one_mul, mul_comm] at g
  have e : (cyclo d : PowerSeries ℂ) * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ d := by
    rw [cyclo, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact geom_sum_mul_neg _ _
  rw [← mul_assoc, e, g]

lemma near_cyclo (d : ℕ) :
    near (cyclo d) = algebraMap ℂ ℂ[ε] d + algebraMap ℂ ℂ[ε] (d * (d - 1) / 2) * DualNumber.eps := by
  induction d with
  | zero => simp [cyclo]
  | succ d ih =>
    have pw : (1 + DualNumber.eps : ℂ[ε]) ^ d = 1 + algebraMap ℂ ℂ[ε] d * DualNumber.eps := by
      clear ih
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ih, Nat.cast_succ, map_add, map_one]
        linear_combination (algebraMap ℂ ℂ[ε] d) * DualNumber.eps_mul_eps (R := ℂ)
    rw [cyclo, sum_range_succ, map_add, ← cyclo, ih, map_pow]
    have : near Polynomial.X = 1 + DualNumber.eps := Polynomial.aeval_X _
    rw [this, pw, Nat.cast_succ]
    have e : ((d : ℂ) + 1) * (d + 1 - 1) / 2 = d * (d - 1) / 2 + d := by ring
    rw [e, map_add, map_add, map_one]
    ring

lemma near_cyclo_mul {d : ℕ} (hd : 0 < d) :
    near (cyclo d) * (algebraMap ℂ ℂ[ε] (d : ℂ)⁻¹ *
      (1 - algebraMap ℂ ℂ[ε] ((d - 1) / 2) * DualNumber.eps)) = 1 := by
  have h : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [near_cyclo]
  have e1 : algebraMap ℂ ℂ[ε] d * algebraMap ℂ ℂ[ε] (d : ℂ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h, map_one]
  have e2 : algebraMap ℂ ℂ[ε] ((d : ℂ) * (d - 1) / 2) =
      algebraMap ℂ ℂ[ε] d * algebraMap ℂ ℂ[ε] ((d - 1) / 2) := by rw [← map_mul]; congr 1; ring
  rw [e2]
  linear_combination (1 - (algebraMap ℂ ℂ[ε] ((d - 1) / 2)) ^ 2 * (DualNumber.eps * DualNumber.eps)) * e1
    - (algebraMap ℂ ℂ[ε] ((d - 1) / 2)) ^ 2 * DualNumber.eps_mul_eps (R := ℂ)

/-- The factor `(1 - t) / (1 - z t)`, which is `1` for `z = 1`, near `t = 1`. -/
def factor (z : ℂ) : ℂ[ε] :=
  if z = 1 then 1 else - (algebraMap ℂ ℂ[ε] (1 - z)⁻¹ * DualNumber.eps)

def den (z : ℂ) : Polynomial ℂ := if z = 1 then 1 else 1 - Polynomial.C z * Polynomial.X
def num (z : ℂ) : Polynomial ℂ := if z = 1 then 1 else 1 - Polynomial.X

lemma den_mul (z : ℂ) :
    (den z : PowerSeries ℂ) * ((1 - PowerSeries.X) * geometric 1 z) = ((num z : Polynomial ℂ) : PowerSeries ℂ) := by
  have g := geometric_mul one_pos z
  rw [pow_one] at g
  unfold den num
  split
  · rename_i h
    rw [h, map_one, one_mul] at g
    rw [h, Polynomial.coe_one]
    linear_combination g
  · simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
    linear_combination (1 - (PowerSeries.X : PowerSeries ℂ)) * g

lemma near_den (z : ℂ) : near (den z) * factor z = near (num z) ∧ IsUnit (near (den z)) := by
  have hX : near Polynomial.X = 1 + DualNumber.eps := Polynomial.aeval_X _
  unfold den num factor
  split
  · simp
  · rename_i h
    have h : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have e : near (1 - Polynomial.C z * Polynomial.X) =
        algebraMap ℂ ℂ[ε] (1 - z) - algebraMap ℂ ℂ[ε] z * DualNumber.eps := by
      rw [map_sub, map_mul, hX, map_one, Polynomial.C_eq_algebraMap, AlgHom.commutes, map_sub, map_one]
      ring
    have e1 : algebraMap ℂ ℂ[ε] (1 - z) * algebraMap ℂ ℂ[ε] (1 - z)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h, map_one]
    constructor
    · have e' : near (1 - Polynomial.X) = - DualNumber.eps := by rw [map_sub, map_one, hX]; ring
      rw [e, e']
      linear_combination - DualNumber.eps * e1 + algebraMap ℂ ℂ[ε] z * algebraMap ℂ ℂ[ε] (1 - z)⁻¹ *
        DualNumber.eps_mul_eps (R := ℂ)
    · rw [e]
      apply isUnit_of_fst
      simpa [TrivSqZeroExt.algebraMap_eq_inl] using h

end Factors

/-! ### The contribution of one group element -/
section Element
variable {n : ℕ} {M Q Q' : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ}

lemma rank_eq (h : Q * Q' = 1) (hM : M = Q * Matrix.diagonal μ * Q') :
    (M - 1).rank = #{i | μ i ≠ 1} := by
  classical
  have e : M - 1 = Q * (Matrix.diagonal fun i => μ i - 1) * Q' := by
    have : (Matrix.diagonal fun i => μ i - 1) = Matrix.diagonal μ - 1 := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [this, mul_sub, sub_mul, mul_one, h, hM]
  have hd : Q.det * Q'.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (IsUnit.of_mul_eq_one_right _ hd),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (IsUnit.of_mul_eq_one _ hd), Matrix.rank_diagonal,
    Fintype.card_subtype]
  simp [sub_eq_zero]

/-- Only `1` and the reflections contribute to the value and the derivative at `1`. -/
lemma prod_factor (h : Q * Q' = 1) (hM : M = Q * Matrix.diagonal μ * Q') :
    (M = 1 → ∏ i, factor (μ i) = 1) ∧
    ((M - 1).rank = 1 → M.det ≠ 1 ∧
      ∏ i, factor (μ i) = - (algebraMap ℂ ℂ[ε] (1 - M.det)⁻¹ * DualNumber.eps)) ∧
    (M ≠ 1 → (M - 1).rank ≠ 1 → ∏ i, factor (μ i) = 0) := by
  classical
  have r := rank_eq h hM
  have red : ∏ i, factor (μ i) = ∏ i with μ i ≠ 1, factor (μ i) := by
    symm
    apply prod_filter_of_ne
    intro i _ hi e
    exact hi (by simp [factor, e])
  have hd : M.det = ∏ i with μ i ≠ 1, μ i := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul, h,
      Matrix.det_one, one_mul]
    symm
    exact prod_filter_of_ne fun i _ hi => hi
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · rw [h1, sub_self, Matrix.rank_zero, eq_comm, card_eq_zero] at r
    rw [red, r, prod_empty]
  · rw [h1, eq_comm, card_eq_one] at r
    obtain ⟨i, hi⟩ := r
    have hn : μ i ≠ 1 := (mem_filter.mp (show i ∈ ({i | μ i ≠ 1} : Finset _) by
      rw [hi]; exact mem_singleton_self i)).2
    rw [hd, red, hi, prod_singleton, prod_singleton]
    exact ⟨hn, by simp [factor, hn]⟩
  · have h0 : #{i | μ i ≠ 1} ≠ 0 := by
      intro h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      apply h1
      have : Matrix.diagonal μ = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; ext i; simpa using h0 (mem_univ i)
      rw [hM, this, mul_one, h]
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < #{i | μ i ≠ 1} by omega)
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      ← mul_assoc]
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    have : factor (μ i) * factor (μ j) = 0 := by
      simp only [factor, hi, hj, ite_false]
      linear_combination algebraMap ℂ ℂ[ε] (1 - μ i)⁻¹ * algebraMap ℂ ℂ[ε] (1 - μ j)⁻¹ *
        DualNumber.eps_mul_eps (R := ℂ)
    rw [this, zero_mul]

end Element

/-! ### The two expressions of Molien's series -/
section Count
variable {n : ℕ} {G : Type*} [Group G] [Fintype G]
  (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)
  {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}

lemma degree_pos {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hom : ∀ i, (f i).IsHomogeneous (d i)) (ind : AlgebraicIndependent ℂ f) (i : Fin n) :
    0 < d i := by
  by_contra h
  have h0 : (f i).IsHomogeneous 0 := by have := hom i; rwa [show d i = 0 by omega] at this
  have c : f i = MvPolynomial.C ((f i).coeff 0) := by
    rw [← MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_eq_self h0]
  have e := ind (a₁ := MvPolynomial.X i) (a₂ := MvPolynomial.C ((f i).coeff 0)) (by
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C]; exact c)
  have := congrArg (fun p => MvPolynomial.pderiv i p) e
  simp at this

omit [Fintype G] in
/-- The monomials in the `f i` are a basis of the ring of invariants. -/
lemma dimension_free (hom : ∀ i, (f i).IsHomogeneous (d i)) (ind : AlgebraicIndependent ℂ f)
    (all : Algebra.adjoin ℂ (Set.range f) = fixed (ofMatrices ρ)) (e : ℕ)
    [Fintype (Exponents d e)] : dimension ρ e = Fintype.card (Exponents d e) := by
  let φ := (MvPolynomial.aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toLinearMap
  have img : (MvPolynomial.weightedHomogeneousSubmodule ℂ d e).map φ =
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ e ⊓
        Subalgebra.toSubmodule (fixed (ofMatrices ρ)) := by
    ext p
    constructor
    · rintro ⟨H, hH, rfl⟩
      refine ⟨aeval_homogeneous hom hH, ?_⟩
      exact aeval_fixed _ (fun i => by
        rw [← all]; exact Algebra.subset_adjoin ⟨i, rfl⟩) H
    · rintro ⟨hp, hf⟩
      have hf : p ∈ fixed (ofMatrices ρ) := hf
      rw [← all, ← MvPolynomial.aeval_range] at hf
      obtain ⟨H, rfl⟩ := hf
      refine ⟨MvPolynomial.weightedHomogeneousComponent d e H,
        MvPolynomial.weightedHomogeneousComponent_mem _ _ _, ?_⟩
      change MvPolynomial.aeval f _ = _
      rw [← component_aeval hom]
      exact MvPolynomial.homogeneousComponent_eq_self hp
  rw [dimension, ← img, ← (Submodule.equivMapOfInjective φ ind _).finrank_eq,
    (coordinates d e).finrank_eq, finrank_fintype_fun_eq_card]

/-- The reflections and their inverses contribute together `1`. -/
lemma pairing [DecidablePred fun s : G => IsReflection (ρ s)] :
    ∑ s with IsReflection (ρ s), (1 - (ρ s).val.det)⁻¹ = (#{s | IsReflection (ρ s)} : ℂ) / 2 := by
  have det_inv (s : G) : (ρ s⁻¹).val.det = ((ρ s).val.det)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Matrix.det_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]; simp
  have refl_inv (s : G) (h : IsReflection (ρ s)) : IsReflection (ρ s⁻¹) := by
    obtain ⟨h1, h2, W, hW, fix⟩ := h
    refine ⟨by rw [map_inv]; exact h1.inv, by rw [map_inv]; exact inv_ne_one.mpr h2, W, hW, ?_⟩
    intro w hw
    conv_lhs => rw [← fix w hw]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
    simp
  have ne (s : G) (h : IsReflection (ρ s)) : (ρ s).val.det ≠ 1 := by
    obtain ⟨Q, Q', μ, h1, -, hM⟩ := exists_diagonal (ρ s).val Fintype.card_pos (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
    exact ((prod_factor h1 hM).2.1 ((isReflection_iff h.1).mp h)).1
  have swap : ∑ s with IsReflection (ρ s), (1 - (ρ s).val.det)⁻¹ =
      ∑ s with IsReflection (ρ s), (1 - ((ρ s).val.det)⁻¹)⁻¹ := by
    refine sum_nbij' (fun s => s⁻¹) (fun s => s⁻¹) ?_ ?_ (by simp) (by simp) ?_
    · intro s hs; simpa using refl_inv s (by simpa using hs)
    · intro s hs; simpa using refl_inv s (by simpa using hs)
    · intro s _; rw [det_inv, inv_inv]
  rw [eq_div_iff two_ne_zero, mul_two]
  nth_rw 2 [swap]
  rw [← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun s hs => ?_
  have h1 := ne s (mem_filter.mp hs).2
  have h0 : (ρ s).val.det ≠ 0 := by
    intro h0
    have : (ρ s⁻¹).val.det * (ρ s).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]; simp
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have h2 : 1 - (ρ s).val.det ≠ 0 := sub_ne_zero.mpr h1.symm
  have h3 : (ρ s).val.det - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [Nat.cast_one]
  field_simp
  ring

/-- Step 4 of the proof of Chevalley's theorem: part (b). -/
theorem count (inj : Function.Injective ρ) (hom : ∀ i, (f i).IsHomogeneous (d i))
    (ind : AlgebraicIndependent ℂ f)
    (all : Algebra.adjoin ℂ (Set.range f) = fixed (ofMatrices ρ)) :
    ∏ i, d i = Fintype.card G ∧ ∑ i, (d i - 1) = Nat.card {s : G // IsReflection (ρ s)} := by
  classical
  have hd := degree_pos hom ind
  have diag (g : G) := exists_diagonal (ρ g).val Fintype.card_pos (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
  choose Q Q' μ h1 h2 hM using diag
  have c0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- the two expressions of the series
  have series : ∏ i, geometric (d i) 1 =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ∏ i, geometric 1 (μ g i) := by
    have left : PowerSeries.mk (fun e => (dimension ρ e : ℂ)) = ∏ i, geometric (d i) 1 := by
      ext e
      have := finite_exponents hd e
      let : Fintype (Exponents d e) := Fintype.ofFinite _
      rw [PowerSeries.coeff_mk, dimension_free ρ hom ind all, prod_geometric hd (fun _ => 1)]
      simp
    rw [← left, molien_representation]
    congr 1
    refine sum_congr rfl fun g _ => ?_
    rw [← trace_eq_inv Fintype.card_pos (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]),
      trace_series (h2 g) (hM g)]
  -- multiply by `(1 - t) ^ n` and compare near `t = 1`
  let S : Option G → PowerSeries ℂ := fun k => k.elim
    (∏ i, ((1 - PowerSeries.X) * geometric (d i) 1))
    fun g => ∏ i, ((1 - PowerSeries.X) * geometric 1 (μ g i))
  have compare := transfer univ
    (fun k : Option G => k.elim (-1) fun _ => (Fintype.card G : ℂ)⁻¹)
    (fun k => k.elim (∏ i, cyclo (d i)) fun g => ∏ i, den (μ g i))
    (fun k => k.elim 1 fun g => ∏ i, num (μ g i)) S
    (by
      rintro (_ | g) -
      · change ((∏ i, cyclo (d i) : Polynomial ℂ) : PowerSeries ℂ) * ∏ i, _ = ((1 : Polynomial ℂ) : _)
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← prod_mul_distrib,
          Polynomial.coe_one]
        exact prod_eq_one fun i _ => cyclo_mul (hd i)
      · change ((∏ i, den (μ g i) : Polynomial ℂ) : PowerSeries ℂ) * ∏ i, _ =
          ((∏ i, num (μ g i) : Polynomial ℂ) : _)
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← prod_mul_distrib,
          ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
        exact prod_congr rfl fun i _ => den_mul (μ g i))
    (by
      rw [Fintype.sum_option]
      change PowerSeries.C (-1) * (∏ i, _) + ∑ g : G, PowerSeries.C (Fintype.card G : ℂ)⁻¹ * ∏ i, _ = 0
      simp only [prod_mul_distrib, series, prod_const]
      rw [← mul_sum, ← mul_sum, PowerSeries.smul_eq_C_mul, map_neg, map_one]
      ring)
    near
    (fun k => k.elim
      (∏ i, (algebraMap ℂ ℂ[ε] (d i : ℂ)⁻¹ *
        (1 - algebraMap ℂ ℂ[ε] ((d i - 1) / 2) * DualNumber.eps)))
      fun g => ∏ i, factor (μ g i))
    (by
      rintro (_ | g) -
      · change near (∏ i, cyclo (d i)) * ∏ i, _ = near 1
        rw [map_prod, ← prod_mul_distrib, map_one]
        exact prod_eq_one fun i _ => near_cyclo_mul (hd i)
      · change near (∏ i, den (μ g i)) * ∏ i, _ = near (∏ i, num (μ g i))
        rw [map_prod, map_prod, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (near_den (μ g i)).1)
    (by
      rintro (_ | g) -
      · change IsUnit (near (∏ i, cyclo (d i)))
        rw [map_prod, IsUnit.prod_iff]
        exact fun i _ => IsUnit.of_mul_eq_one _ (near_cyclo_mul (hd i))
      · change IsUnit (near (∏ i, den (μ g i)))
        rw [map_prod, IsUnit.prod_iff]
        exact fun i _ => (near_den (μ g i)).2)
  rw [Fintype.sum_option] at compare
  simp only [Option.elim] at compare
  -- the left side
  have left : ∏ i, (algebraMap ℂ ℂ[ε] (d i : ℂ)⁻¹ *
      (1 - algebraMap ℂ ℂ[ε] ((d i - 1) / 2) * DualNumber.eps)) =
      algebraMap ℂ ℂ[ε] (∏ i, (d i : ℂ))⁻¹ *
        (1 - algebraMap ℂ ℂ[ε] (∑ i, ((d i : ℂ) - 1) / 2) * DualNumber.eps) := by
    rw [prod_mul_distrib, ← map_prod, prod_inv_distrib]
    congr 1
    generalize (univ : Finset (Fin n)) = T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, map_add]
      linear_combination algebraMap ℂ ℂ[ε] (((d a : ℂ) - 1) / 2) *
        algebraMap ℂ ℂ[ε] (∑ i ∈ T, ((d i : ℂ) - 1) / 2) * DualNumber.eps_mul_eps (R := ℂ)
  -- the right side
  have refl (g : G) : IsReflection (ρ g) ↔ ((ρ g).val - 1).rank = 1 :=
    isReflection_iff (MonoidHom.isOfFinOrder ρ (isOfFinOrder_of_finite g))
  have one (g : G) : (ρ g).val = 1 ↔ g = 1 := by
    rw [← map_eq_one_iff ρ inj, Units.ext_iff, Units.val_one]
  have right : ∑ g : G, ∏ i, factor (μ g i) =
      1 - algebraMap ℂ ℂ[ε] ((#{s | IsReflection (ρ s)} : ℂ) / 2) * DualNumber.eps := by
    have each (g : G) : ∏ i, factor (μ g i) = (if g = 1 then 1 else 0) +
        if IsReflection (ρ g) then
          - (algebraMap ℂ ℂ[ε] (1 - (ρ g).val.det)⁻¹ * DualNumber.eps) else 0 := by
      obtain ⟨p1, p2, p3⟩ := prod_factor (h1 g) (hM g)
      by_cases hg : g = 1
      · have : ¬ IsReflection (ρ g) := fun h => h.2.1 (by rw [hg, map_one])
        rw [p1 ((one g).mpr hg), ite_eq_left hg, ite_eq_right this, add_zero]
      · by_cases hr : IsReflection (ρ g)
        · rw [(p2 ((refl g).mp hr)).2, ite_eq_right hg, ite_eq_left hr, zero_add]
        · rw [p3 (fun h => hg ((one g).mp h)) (fun h => hr ((refl g).mpr h)), ite_eq_right hg,
            ite_eq_right hr, add_zero]
    simp_rw [each]
    rw [sum_add_distrib, sum_ite_eq' univ (1 : G), ite_eq_left (mem_univ _), ← sum_filter,
      sum_neg_distrib, ← sum_mul, ← map_sum, pairing, sub_eq_add_neg]
  rw [left, ← mul_sum, right] at compare
  generalize hB : ∑ i, ((d i : ℂ) - 1) / 2 = B at compare
  have v := congrArg TrivSqZeroExt.fst compare
  have w := congrArg TrivSqZeroExt.snd compare
  simp [TrivSqZeroExt.algebraMap_eq_inl] at v w
  have order : ∏ i, (d i : ℂ) = Fintype.card G := by
    apply inv_injective
    linear_combination -v
  constructor
  · exact_mod_cast order
  · rw [order] at w
    have e : ∑ i, ((d i : ℂ) - 1) / 2 = (#{s | IsReflection (ρ s)} : ℂ) / 2 := by
      rw [hB]
      apply mul_left_cancel₀ (inv_ne_zero c0)
      linear_combination w
    rw [← sum_div, div_left_inj₀ two_ne_zero] at e
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : ((∑ i, (d i - 1) : ℕ) : ℂ) = (#{s | IsReflection (ρ s)} : ℂ) := by
      rw [← e, Nat.cast_sum]
      exact sum_congr rfl fun i _ => by rw [Nat.cast_sub (hd i), Nat.cast_one]
    exact_mod_cast this

end Count
end
end Arche.Lessons.Invariants.ChevalleyCount
