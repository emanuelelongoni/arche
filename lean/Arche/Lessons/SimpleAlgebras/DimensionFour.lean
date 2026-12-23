import Arche.Lessons.SimpleAlgebras.Conic
import Arche.Lessons.SimpleAlgebras.Shared2

/-! Central simple algebras of dimension four (`x.ring.simple-algebras.dimension-four`). -/

namespace Arche.Lessons.SimpleAlgebras.DimensionFour
open Module Polynomial
open Arche.Lessons.NoncommutativeRings Shared Shared2 DivisionPart
open scoped Quaternion

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Step 1. If `A` is not a division algebra, then `A ≅ M₂(K) ≅ (1,1)_K`. -/
theorem matrixCase [IsSimpleRing A] (h : (2:K) ≠ 0) (d : finrank K A = 4) (hA : ¬ IsDivision A) :
    Nonempty (A ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ∧ Nonempty (A ≃ₐ[K] ℍ[K,1,1]) := by
  obtain ⟨n,hn,D,_,_,_,_,⟨e⟩⟩ := exists_division (K := K) (A := A)
  have n1 : n ≠ 1 := by
    rintro rfl
    exact hA ((IsDivision.ofDivisionRing D).equiv
      (e.trans (Matrix.uniqueAlgEquiv (m := Fin 1))).symm.toRingEquiv)
  rw [e.toLinearEquiv.finrank_eq, finrank_matrix, Fintype.card_fin] at d
  have dp : 0 < finrank K D := finrank_pos
  have n4 : n*n ≤ 4 := d ▸ Nat.le_mul_of_pos_right _ dp
  obtain rfl : n = 2 := by
    have := Nat.pos_of_ne_zero hn.out
    have : n ≤ 2 := by nlinarith
    omega
  have d1 : finrank K D = 1 := by omega
  let k : K ≃ₐ[K] D := .ofBijective (Algebra.ofId K D) (bijective _ (by rw [finrank_self, d1]))
  let m := e.trans k.symm.mapMatrix
  obtain ⟨q⟩ := (Conic.conic h one_ne_zero one_ne_zero).mpr ⟨(1:K), 0, 1, by simp, by ring⟩
  exact ⟨⟨m⟩, ⟨m.trans q.symm⟩⟩

/-- Step 2. A division algebra `A` of dimension `4` contains a field `K(i)` of degree `2` with
`i² = a ∈ Kˣ`; an element `j` that induces its symmetry has `j² = b ∈ Kˣ`, and `A ≅ (a,b)_K`. -/
theorem divisionCase [Algebra.IsCentral K A] (h : (2:K) ≠ 0) (d : finrank K A = 4) (hA : IsDivision A) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (A ≃ₐ[K] ℍ[K,a,b]) := by
  have := hA.1
  have := hA.simple
  have : IsDomain A := by
    classical
    let _ : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a => or_iff_not_imp_right.mpr (hA.2 a)
    infer_instance
  -- `x ∈ A ∖ K`
  obtain ⟨x,hx⟩ : ∃ x : A, x ∉ (algebraMap K A).range := by
    by_contra e
    push Not at e
    let k : K ≃ₐ[K] A := .ofBijective (Algebra.ofId K A) ⟨(algebraMap K A).injective, e⟩
    have := k.toLinearEquiv.finrank_eq
    rw [finrank_self, d] at this
    omega
  -- The field `L = K(x)`, as `K[X]` modulo the minimal polynomial of `x`.
  have int : IsIntegral K x := .of_finite K x
  have : Fact (Irreducible (minpoly K x)) := ⟨minpoly.irreducible int⟩
  let L := AdjoinRoot (minpoly K x)
  let r : L := AdjoinRoot.root _
  let f : L →ₐ[K] A := Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, minpoly.aeval, mul_zero]
  have fr : f r = x := by
    change aeval x X = x
    simp
  let pb := AdjoinRoot.powerBasis (minpoly.ne_zero int)
  have : FiniteDimensional K L := pb.finite
  have deg : finrank K L = (minpoly K x).natDegree := pb.finrank
  -- Its degree is `2`: it divides `4`, it is not `1`, and not `4` as `A` is not commutative.
  have two : finrank K L = 2 := by
    let e := AlgEquiv.ofInjective f f.toRingHom.injective
    have : IsSimpleRing f.range := .of_ringEquiv e.toRingEquiv inferInstance
    have dvd : finrank K L ∣ 4 :=
      ⟨_, by rw [← d, ← (Centraliser.partA f.range).2, e.toLinearEquiv.finrank_eq]⟩
    have n1 : finrank K L ≠ 1 := fun q => hx (minpoly.natDegree_eq_one_iff.mp (deg ▸ q))
    have n4 : finrank K L ≠ 4 := fun q => by
      have sur := (bijective f (q.trans d.symm)).2
      have : x ∈ Subalgebra.center K A := Subalgebra.mem_center_iff.mpr fun y => by
        obtain ⟨l,rfl⟩ := sur y
        have c := ((Commute.all l r).map f).eq
        generalize f l = y, f r = z at c fr
        subst fr
        exact c
      exact hx (Algebra.mem_bot.mp (Algebra.IsCentral.out this))
    have le := Nat.le_of_dvd (by norm_num) dvd
    have pos : 0 < finrank K L := finrank_pos
    interval_cases finrank K L <;> omega
  -- Completing the square, as `2 ≠ 0`.
  obtain ⟨p,q,hr⟩ : ∃ p q : K, r^2 + algebraMap K L p * r + algebraMap K L q = 0 := by
    have root : aeval r (minpoly K x) = 0 :=
      (AdjoinRoot.aeval_eq (minpoly K x)).trans AdjoinRoot.mk_self
    have mon := minpoly.monic int
    have c2 : (minpoly K x).coeff 2 = 1 := by rw [← two, deg]; exact mon
    have sum := (minpoly K x).as_sum_range_C_mul_X_pow
    rw [← deg, two] at sum
    replace root := (congrArg (aeval r) sum).symm.trans root
    refine ⟨(minpoly K x).coeff 1, (minpoly K x).coeff 0, ?_⟩
    simp [Finset.sum_range_succ, c2] at root
    linear_combination root
  let i := r + algebraMap K L (p/2)
  let a := p^2/4 - q
  have h4 : (4:K) ≠ 0 := by
    have : (4:K) = 2*2 := by norm_num
    rw [this]; exact mul_ne_zero h h
  have ia : i^2 = algebraMap K L a := by
    have e1 : algebraMap K L p = algebraMap K L 2 * algebraMap K L (p/2) := by
      rw [← map_mul]; congr 1; field_simp
    have e2 : algebraMap K L a = algebraMap K L (p/2)^2 - algebraMap K L q := by
      rw [← map_pow, ← map_sub]; congr 1; simp only [a]; field_simp; ring
    rw [e1, map_ofNat] at hr
    rw [e2]
    simp only [i]
    linear_combination hr
  have iK (k : K) : i ≠ algebraMap K L k := fun e => hx ⟨k - p/2, by
    rw [← f.commutes, map_sub, ← e]; exact (congrArg f (by simp [i])).trans fr⟩
  have ha : a ≠ 0 := by
    intro e
    rw [e, map_zero] at ia
    exact iK 0 (by rw [map_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp ia)
  -- `K(i)` is a cyclic extension with `σ(i) = -i`.
  have : Algebra.IsQuadraticExtension K L := ⟨two⟩
  have : Algebra.IsSeparable K L := ⟨fun y => .of_algebraIsIntegral_of_natCast_natDegree_ne_zero K <| by
    have le := (Nat.dvd_prime Nat.prime_two).mp (two ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := K) y))
    rcases le with e | e <;> rw [e]
    · simp
    · simpa using h⟩
  have card : Nat.card (L ≃ₐ[K] L) = 2 := (IsGalois.card_aut_eq_finrank K L).trans two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ,hσ⟩ : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 := by
    have : Nontrivial (L ≃ₐ[K] L) := (Finite.one_lt_card_iff_nontrivial (α := L ≃ₐ[K] L)).mp (by omega)
    exact exists_ne 1
  have σi : σ i = -i := by
    have : (σ i)^2 = i^2 := by rw [← map_pow, ia, σ.commutes]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp this).resolve_left fun e => hσ ?_
    have hr : σ r = r := by simpa [i] using e
    exact AlgEquiv.ext fun l => DFunLike.congr_fun
      (AdjoinRoot.algHom_ext (g₁ := (σ : L →ₐ[K] L)) (g₂ := AlgHom.id K L) hr) l
  -- The element `j` with `ji = -ij` and `j² = b`.
  have sq : finrank K A = finrank K L ^ 2 := by rw [d, two]; rfl
  obtain ⟨j,hj⟩ := symbol f σ
  obtain ⟨b,hb⟩ := symbolPower f sq σ (fun τ => mem_zpowers_of_prime_card card hσ) j hj
  rw [two] at hb
  let B : QuaternionAlgebra.Basis A a 0 b :=
    { i := f i
      j := j
      k := f i * j
      i_mul_i := by rw [← map_mul, ← pow_two, ia, f.commutes, Algebra.algebraMap_eq_smul_one]; simp
      j_mul_j := by rw [← pow_two, hb, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [hj, σi, map_neg]; simp }
  have inj := Quaternions.General.faithful h ha b.ne_zero B.liftHom
  have := quaternionSimple h ha b.ne_zero
  exact ⟨a, b, ha, b.ne_zero, ⟨(AlgEquiv.ofBijective B.liftHom
    (bijective _ (by rw [d, QuaternionAlgebra.finrank_eq_four]))).symm⟩⟩

/-- `x.ring.simple-algebras.dimension-four.solution`: if `2 ≠ 0` in `K`, every central simple `K`-algebra
of dimension `4` is a quaternion algebra `(a,b)_K`. -/
theorem dimensionFour [IsSimpleRing A] [Algebra.IsCentral K A] (h : (2:K) ≠ 0) (d : finrank K A = 4) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (A ≃ₐ[K] ℍ[K,a,b]) := by
  by_cases hA : IsDivision A
  · exact divisionCase h d hA
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, (matrixCase h d hA).2⟩

end Arche.Lessons.SimpleAlgebras.DimensionFour
