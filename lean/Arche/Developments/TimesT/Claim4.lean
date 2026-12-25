import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option autoImplicit false

namespace Arche.Developments.TimesT.Claim4

open Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.annihilate.module.times-t`, stated in the problem
"Counting the invariant subspaces".
-/

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The vector `v` is cyclic for `T`: every vector is `p(T) v` for some polynomial `p`. -/
def Cyclic (T : Module.End K V) (v : V) : Prop := ∀ w : V, ∃ p : K[X], aeval T p v = w

/-- `f` is the smallest equation of `v`: a monic polynomial of least degree with `f(T) v = 0`. -/
def IsSmallest (T : Module.End K V) (v : V) (f : K[X]) : Prop :=
  f.Monic ∧ aeval T f v = 0 ∧ ∀ q : K[X], q.Monic → aeval T q v = 0 → f.natDegree ≤ q.natDegree

/-- The set of the invariant subspaces of `T`. -/
def Inv (T : Module.End K V) : Set (Submodule K V) := {U | ∀ u ∈ U, T u ∈ U}

/-- `U_g`: the subspace of all `p(T) (g(T) v)`, where `p` runs through all polynomials. -/
def multiples (T : Module.End K V) (v : V) (g : K[X]) : Submodule K V where
  carrier := {w | ∃ p : K[X], aeval T p (aeval T g v) = w}
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    exact ⟨c • p, by simp⟩

theorem aeval_mul_apply (T : Module.End K V) (p q : K[X]) (v : V) :
    aeval T (p * q) v = aeval T p (aeval T q v) := by
  rw [map_mul]; rfl

/-- An invariant subspace is closed under every polynomial in `T`. -/
theorem aeval_mem {T : Module.End K V} {U : Submodule K V} (hU : U ∈ Inv T) (p : K[X]) {u : V}
    (hu : u ∈ U) : aeval T p u ∈ U := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact U.add_mem hp hq
  | monomial n a =>
    have h : ∀ n : ℕ, (T ^ n) u ∈ U := fun n => by
      induction n with
      | zero => exact hu
      | succ n ih => rw [pow_succ']; exact hU _ ih
    rw [aeval_monomial]
    exact U.smul_mem a (h n)

/-- For an invariant subspace `U` there is a monic `g` with: `p(T) v` lies in `U` exactly if `g`
divides `p`. Here it is only needed that some `f ≠ 0` has `f(T) v` in `U`. -/
theorem exists_generator {T : Module.End K V} {v : V} {U : Submodule K V} (hU : U ∈ Inv T)
    {f : K[X]} (hf : f ≠ 0) (hfv : aeval T f v ∈ U) :
    ∃ g : K[X], g.Monic ∧ ∀ p : K[X], aeval T p v ∈ U ↔ g ∣ p := by
  let I : Ideal K[X] :=
    { carrier := {p | aeval T p v ∈ U}
      add_mem' := fun {p q} hp hq => by
        change aeval T (p + q) v ∈ U
        rw [map_add]; exact U.add_mem hp hq
      zero_mem' := by
        change aeval T 0 v ∈ U
        rw [map_zero]; exact U.zero_mem
      smul_mem' := fun c p hp => by
        change aeval T (c * p) v ∈ U
        rw [aeval_mul_apply]; exact aeval_mem hU c hp }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have key : ∀ p : K[X], aeval T p v ∈ U ↔ g ∣ p := fun p => by
    change p ∈ I ↔ _
    rw [hg]
    exact Ideal.mem_span_singleton
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf (zero_dvd_iff.1 ((key f).1 hfv))
  classical
  exact ⟨normalize g, monic_normalize hg0, fun p => by rw [key, normalize_dvd_iff]⟩

/-- `h(T) v = 0` exactly if the smallest equation divides `h`. -/
theorem IsSmallest.aeval_eq_zero_iff {T : Module.End K V} {v : V} {f : K[X]}
    (hf : IsSmallest T v f) (p : K[X]) : aeval T p v = 0 ↔ f ∣ p := by
  obtain ⟨g, hg, h⟩ := exists_generator (T := T) (v := v) (U := ⊥)
    (fun u hu => by rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero]) hf.1.ne_zero
    (by rw [hf.2.1]; exact Submodule.zero_mem _)
  simp only [Submodule.mem_bot] at h
  have hgf : g = f := (eq_of_dvd_of_natDegree_le_of_leadingCoeff ((h f).1 hf.2.1)
    (hf.2.2 g hg ((h g).2 dvd_rfl)) (by rw [hg.leadingCoeff, hf.1.leadingCoeff]))
  rw [h, hgf]

/-- For a divisor `g` of the smallest equation, `p(T) v` lies in `U_g` exactly if `g` divides
`p`. -/
theorem mem_multiples_iff {T : Module.End K V} {v : V} {f g : K[X]} (hf : IsSmallest T v f)
    (hg : g ∣ f) (p : K[X]) : aeval T p v ∈ multiples T v g ↔ g ∣ p := by
  constructor
  · rintro ⟨q, hq⟩
    rw [← aeval_mul_apply] at hq
    have h : f ∣ q * g - p := by
      rw [← hf.aeval_eq_zero_iff, map_sub, LinearMap.sub_apply, hq, sub_self]
    exact (dvd_sub_right (dvd_mul_left g q)).1 (hg.trans h)
  · rintro ⟨q, rfl⟩
    exact ⟨q, by rw [mul_comm g q, aeval_mul_apply]⟩

theorem multiples_mem_inv (T : Module.End K V) (v : V) (g : K[X]) : multiples T v g ∈ Inv T := by
  rintro _ ⟨p, rfl⟩
  exact ⟨X * p, by rw [aeval_mul_apply, aeval_X]⟩

/-- Different monic divisors give different subspaces. -/
theorem multiples_injOn {T : Module.End K V} {v : V} {f : K[X]} (hf : IsSmallest T v f) :
    Set.InjOn (multiples T v) {g | g.Monic ∧ g ∣ f} := by
  rintro g ⟨hg, hgf⟩ g' ⟨hg', hgf'⟩ h
  have key : ∀ p, g ∣ p ↔ g' ∣ p := fun p => by
    rw [← mem_multiples_iff hf hgf, ← mem_multiples_iff hf hgf', h]
  exact eq_of_monic_of_associated hg hg'
    (associated_of_dvd_dvd ((key g').2 dvd_rfl) ((key g).1 dvd_rfl))

/-- The invariant subspaces are exactly the `U_g` for the monic divisors `g`. -/
theorem image_multiples {T : Module.End K V} {v : V} (hv : Cyclic T v) {f : K[X]}
    (hf : IsSmallest T v f) : multiples T v '' {g | g.Monic ∧ g ∣ f} = Inv T := by
  refine Set.Subset.antisymm ?_ fun U hU => ?_
  · rintro _ ⟨g, -, rfl⟩
    exact multiples_mem_inv T v g
  · obtain ⟨g, hg, h⟩ := exists_generator (v := v) hU hf.1.ne_zero
      (by rw [hf.2.1]; exact U.zero_mem)
    have hgf : g ∣ f := (h f).1 (by rw [hf.2.1]; exact U.zero_mem)
    refine ⟨g, ⟨hg, hgf⟩, Submodule.ext fun w => ?_⟩
    obtain ⟨p, rfl⟩ := hv w
    rw [mem_multiples_iff hf hgf, h]

/-- In finite dimension every vector has exactly one smallest equation. -/
theorem existsUnique_isSmallest [FiniteDimensional K V] (T : Module.End K V) (v : V) :
    ∃! f : K[X], IsSmallest T v f := by
  have hint := Algebra.IsIntegral.isIntegral (R := K) T
  obtain ⟨g, hg, h⟩ := exists_generator (T := T) (v := v) (U := ⊥)
    (fun u hu => by rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero]) (minpoly.ne_zero hint)
    (by rw [minpoly.aeval]; exact Submodule.zero_mem _)
  simp only [Submodule.mem_bot] at h
  have hgs : IsSmallest T v g := ⟨hg, (h g).2 dvd_rfl, fun q hq hqv =>
    natDegree_le_of_dvd ((h q).1 hqv) hq.ne_zero⟩
  refine ⟨g, hgs, fun f hf => ?_⟩
  exact (eq_of_dvd_of_natDegree_le_of_leadingCoeff ((h f).1 hf.2.1) (hf.2.2 g hg hgs.2.1)
    (by rw [hg.leadingCoeff, hf.1.leadingCoeff])).symm

/-- If `v` is cyclic, a monic `f` with `f(T) v = 0` whose degree is the dimension is smallest. -/
theorem isSmallest_of_natDegree {T : Module.End K V} {v : V} (hv : Cyclic T v) {f : K[X]}
    (hf : f.Monic) (hfv : aeval T f v = 0) (hdeg : f.natDegree = Module.finrank K V) :
    IsSmallest T v f := by
  refine ⟨hf, hfv, fun q hq hqv => ?_⟩
  let φ : degreeLT K q.natDegree →ₗ[K] V :=
    ((LinearMap.applyₗ v).comp (aeval T).toLinearMap).comp (degreeLT K q.natDegree).subtype
  have hφ : Function.Surjective φ := fun w => by
    obtain ⟨p, rfl⟩ := hv w
    refine ⟨⟨p %ₘ q, mem_degreeLT.2 ?_⟩, ?_⟩
    · rw [← degree_eq_natDegree hq.ne_zero]
      exact degree_modByMonic_lt p hq
    · change aeval T (p %ₘ q) v = aeval T p v
      conv_rhs => rw [← modByMonic_add_div p q, mul_comm, map_add, LinearMap.add_apply,
        aeval_mul_apply, hqv, map_zero, add_zero]
  have : Module.Finite K (degreeLT K q.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K q.natDegree).symm
  have h := LinearMap.finrank_le_finrank_of_surjective hφ
  rwa [(degreeLTEquiv K q.natDegree).finrank_eq, Module.finrank_fin_fun, ← hdeg] at h

/-- So the number of the invariant subspaces is the number of the monic divisors. -/
theorem ncard_inv {T : Module.End K V} {v : V} (hv : Cyclic T v) {f : K[X]}
    (hf : IsSmallest T v f) : (Inv T).ncard = {g : K[X] | g.Monic ∧ g ∣ f}.ncard := by
  rw [← image_multiples hv hf, (multiples_injOn hf).ncard_image]

end General

/-! ### The derivative -/

/-- The derivative, as an operator on the real polynomials of degree at most 3. -/
noncomputable def D : Module.End ℝ (degreeLE ℝ 3) :=
  (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]).restrict fun f hf => by
    rw [mem_degreeLE] at hf ⊢
    exact degree_derivative_le.trans hf

/-- The polynomial `x ^ 3`, as an element of the space. -/
noncomputable def cube : degreeLE ℝ 3 := ⟨X ^ 3, mem_degreeLE.2 (degree_X_pow_le 3)⟩

theorem coe_D (f : degreeLE ℝ 3) : ((D f : degreeLE ℝ 3) : ℝ[X]) = derivative (f : ℝ[X]) := rfl

theorem coe_D_cube : ((D cube : degreeLE ℝ 3) : ℝ[X]) = C 3 * X ^ 2 := by
  have h : ((cube : degreeLE ℝ 3) : ℝ[X]) = X ^ 3 := rfl
  rw [coe_D, h, derivative_X_pow]
  norm_num

theorem coe_D2_cube : ((D (D cube) : degreeLE ℝ 3) : ℝ[X]) = C 6 * X := by
  have h : (C 6 : ℝ[X]) = C 3 * C 2 := by rw [← C_mul]; norm_num
  rw [coe_D, coe_D_cube, derivative_C_mul, derivative_X_pow, h]
  simp [mul_assoc]

theorem coe_D3_cube : ((D (D (D cube)) : degreeLE ℝ 3) : ℝ[X]) = C 6 := by
  rw [coe_D, coe_D2_cube]; simp

theorem cyclic_cube : Cyclic D cube := by
  intro w
  have hw : (w : ℝ[X]).natDegree < 4 :=
    Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 w.2))
  refine ⟨C ((w : ℝ[X]).coeff 3) + C ((w : ℝ[X]).coeff 2 / 3) * X +
    C ((w : ℝ[X]).coeff 1 / 6) * X ^ 2 + C ((w : ℝ[X]).coeff 0 / 6) * X ^ 3, Subtype.ext ?_⟩
  have h : aeval D (C ((w : ℝ[X]).coeff 3) + C ((w : ℝ[X]).coeff 2 / 3) * X +
    C ((w : ℝ[X]).coeff 1 / 6) * X ^ 2 + C ((w : ℝ[X]).coeff 0 / 6) * X ^ 3) cube =
      (w : ℝ[X]).coeff 3 • cube + ((w : ℝ[X]).coeff 2 / 3) • D cube +
      ((w : ℝ[X]).coeff 1 / 6) • D (D cube) + ((w : ℝ[X]).coeff 0 / 6) • D (D (D cube)) := by
    simp [pow_succ, Algebra.algebraMap_eq_smul_one]
  rw [h]
  simp only [Submodule.coe_add, Submodule.coe_smul, coe_D_cube, coe_D2_cube, coe_D3_cube]
  conv_rhs => rw [(w : ℝ[X]).as_sum_range' 4 hw]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul,
    cube, ← mul_assoc, ← C_mul]
  norm_num
  ring

theorem isSmallest_D : IsSmallest D cube (X ^ 4) := by
  refine isSmallest_of_natDegree cyclic_cube (monic_X_pow 4) (Subtype.ext ?_) ?_
  · have h : aeval D (X ^ 4 : ℝ[X]) cube = D (D (D (D cube))) := by simp [pow_succ]
    rw [h, coe_D, coe_D3_cube, derivative_C]
    rfl
  · have h : degreeLE ℝ 3 = degreeLT ℝ 4 := (degreeLT_succ_eq_degreeLE (R := ℝ) (n := 3)).symm
    rw [natDegree_X_pow, h, (degreeLTEquiv ℝ 4).finrank_eq, Module.finrank_fin_fun]

/-- The monic divisors of `X ^ 4` are `1, X, X ^ 2, X ^ 3, X ^ 4`. -/
theorem ncard_divisors_X_pow : {g : ℝ[X] | g.Monic ∧ g ∣ X ^ 4}.ncard = 5 := by
  have h : {g : ℝ[X] | g.Monic ∧ g ∣ X ^ 4} =
      (fun i : ℕ => (X : ℝ[X]) ^ i) '' (Finset.range 5 : Set ℕ) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨hg, hd⟩
      obtain ⟨i, hi, ha⟩ := (dvd_prime_pow prime_X 4).1 hd
      exact ⟨i, by omega, (eq_of_monic_of_associated hg (monic_X_pow i) ha).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨monic_X_pow i, pow_dvd_pow X (by omega)⟩
  rw [h, Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_range]
  intro i j hij
  simpa using congrArg natDegree hij

/-! ### The diagonal matrix -/

/-- The diagonal matrix with the entries 1, 2, 3, as an operator on the real triples. -/
noncomputable def diag : Module.End ℝ (Fin 3 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal ![(1 : ℝ), 2, 3])

theorem diag_apply (w : Fin 3 → ℝ) (i : Fin 3) : diag w i = ![(1 : ℝ), 2, 3] i * w i := by
  rw [diag, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]

theorem aeval_diag (p : ℝ[X]) (w : Fin 3 → ℝ) (i : Fin 3) :
    aeval diag p w i = p.eval (![(1 : ℝ), 2, 3] i) * w i := by
  induction p using Polynomial.induction_on generalizing w with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, eval_add, add_mul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, aeval_mul_apply, aeval_X, h, diag_apply, eval_mul (q := X), eval_X]
    ring

theorem cyclic_diag : Cyclic diag 1 := by
  intro w
  refine ⟨C (w 0 / 2) * ((X - C 2) * (X - C 3)) - C (w 1) * ((X - C 1) * (X - C 3)) +
    C (w 2 / 2) * ((X - C 1) * (X - C 2)), funext fun i => ?_⟩
  rw [aeval_diag]
  fin_cases i <;> simp <;> ring

theorem isSmallest_diag :
    IsSmallest diag 1 ((X - C 1) * ((X - C 2) * ((X - C 3) * 1))) := by
  refine isSmallest_of_natDegree cyclic_diag ?_ (funext fun i => ?_) ?_
  · exact (monic_X_sub_C _).mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).mul monic_one))
  · rw [aeval_diag]
    fin_cases i <;> simp
  · rw [Module.finrank_fin_fun, mul_one, (monic_X_sub_C _).natDegree_mul
      ((monic_X_sub_C _).mul (monic_X_sub_C _)), (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]

/-- A factor `X - a`, where `a` is not a root of `h`, may be taken or left: it doubles the number of
the monic divisors. -/
theorem divisors_double {h : ℝ[X]} {a : ℝ} {n : ℕ} (ha : h.eval a ≠ 0)
    (hfin : {g : ℝ[X] | g.Monic ∧ g ∣ h}.Finite) (hn : {g : ℝ[X] | g.Monic ∧ g ∣ h}.ncard = n) :
    {g : ℝ[X] | g.Monic ∧ g ∣ (X - C a) * h}.Finite ∧
      {g : ℝ[X] | g.Monic ∧ g ∣ (X - C a) * h}.ncard = 2 * n := by
  have h0 : (X - C a) ≠ 0 := X_sub_C_ne_zero a
  have hset : {g : ℝ[X] | g.Monic ∧ g ∣ (X - C a) * h} =
      {g : ℝ[X] | g.Monic ∧ g ∣ h} ∪ ((X - C a) * ·) '' {g : ℝ[X] | g.Monic ∧ g ∣ h} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hg, hd⟩
      by_cases hag : (X - C a) ∣ g
      · obtain ⟨k, rfl⟩ := hag
        exact Or.inr ⟨k, ⟨(monic_X_sub_C a).of_mul_monic_left hg,
          (mul_dvd_mul_iff_left h0).1 hd⟩, rfl⟩
      · exact Or.inl ⟨hg, (((irreducible_X_sub_C a).coprime_iff_not_dvd.2 hag).symm).dvd_of_dvd_mul_left
          hd⟩
    · rintro (⟨hg, hd⟩ | ⟨k, ⟨hk, hd⟩, rfl⟩)
      · exact ⟨hg, hd.mul_left _⟩
      · exact ⟨(monic_X_sub_C a).mul hk, mul_dvd_mul_left _ hd⟩
  have hdisj : Disjoint {g : ℝ[X] | g.Monic ∧ g ∣ h}
      (((X - C a) * ·) '' {g : ℝ[X] | g.Monic ∧ g ∣ h}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨-, hd⟩ ⟨k, -, rfl⟩
    exact ha (dvd_iff_isRoot.1 ((dvd_mul_right _ k).trans hd))
  rw [hset]
  refine ⟨hfin.union (hfin.image _), ?_⟩
  rw [Set.ncard_union_eq hdisj hfin (hfin.image _),
    Set.ncard_image_of_injective _ (mul_right_injective₀ h0), hn, two_mul]

/-- The polynomial `(X - 1)(X - 2)(X - 3)` has 8 monic divisors. -/
theorem ncard_divisors_diag :
    {g : ℝ[X] | g.Monic ∧ g ∣ (X - C 1) * ((X - C 2) * ((X - C 3) * 1))}.ncard = 8 := by
  have h1 : {g : ℝ[X] | g.Monic ∧ g ∣ 1} = {1} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h => h.1.eq_one_of_isUnit (isUnit_of_dvd_one h.2), ?_⟩
    rintro rfl
    exact ⟨monic_one, dvd_rfl⟩
  have s1 := divisors_double (h := 1) (a := 3) (n := 1) (by simp) (by rw [h1]; simp)
    (by rw [h1]; simp)
  have s2 := divisors_double (a := 2) (by norm_num) s1.1 s1.2
  exact (divisors_double (a := 1) (by norm_num) s2.1 s2.2).2

/-! ### The identity -/

/-- The lines through `(1, a)` are infinitely many invariant subspaces of the identity. -/
theorem infinite_inv_id : (Inv (LinearMap.id : Module.End ℝ (Fin 2 → ℝ))).Infinite := by
  have hinj : Function.Injective fun a : ℝ => Submodule.span ℝ {![(1 : ℝ), a]} := by
    intro a b h
    have hm : ![(1 : ℝ), a] ∈ Submodule.span ℝ {![(1 : ℝ), b]} := by
      rw [← show Submodule.span ℝ {![(1 : ℝ), a]} = Submodule.span ℝ {![(1 : ℝ), b]} from h]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    have h0 : c = 1 := by simpa using congrFun hc 0
    have h1 : c * b = a := by simpa using congrFun hc 1
    rw [← h1, h0, one_mul]
  exact (Set.infinite_range_of_injective hinj).mono fun U _ u hu => hu

/-- The claim `m4`. -/
theorem certificate :
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : Module.End K V) (v : V), Cyclic T v →
      -- the smallest equation of `v` exists, and there is only one
      (∃! f : K[X], IsSmallest T v f) ∧
      ∀ f : K[X], IsSmallest T v f →
        -- the invariant subspaces are exactly the `U_g` for the monic divisors `g` of `f`
        multiples T v '' {g | g.Monic ∧ g ∣ f} = Inv T ∧
        -- different `g` give different subspaces
        Set.InjOn (multiples T v) {g | g.Monic ∧ g ∣ f}) ∧
    -- the derivative on the real polynomials of degree at most 3
    (Inv D).ncard = 5 ∧
    -- the diagonal matrix with 1, 2, 3
    (Inv diag).ncard = 8 ∧
    -- the identity on the real plane
    (Inv (LinearMap.id : Module.End ℝ (Fin 2 → ℝ))).Infinite :=
  ⟨fun T v hv => ⟨existsUnique_isSmallest T v, fun _ hf =>
      ⟨image_multiples hv hf, multiples_injOn hf⟩⟩,
    by rw [ncard_inv cyclic_cube isSmallest_D, ncard_divisors_X_pow],
    by rw [ncard_inv cyclic_diag isSmallest_diag, ncard_divisors_diag],
    infinite_inv_id⟩

end Arche.Developments.TimesT.Claim4
