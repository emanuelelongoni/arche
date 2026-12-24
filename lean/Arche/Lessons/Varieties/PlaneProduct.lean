import Arche.Lessons.Varieties.ProjectiveNull
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The plane and the product of two lines are different. -/

namespace Arche.Lessons.Varieties.PlaneProduct

open MvPolynomial LinearAlgebra.Projectivization
open Arche.Lessons.Varieties.Shared Arche.Lessons.Varieties.SharedA

variable {K : Type*} [Field K]

/-! ### A factor of a form is a form -/

section Factor

variable {σ : Type*}

/-- Substitute `x_i T` for `x_i`. -/
noncomputable def spread : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

theorem spread_form {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    spread f = Polynomial.C f * Polynomial.X ^ d := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [spread, aeval_monomial, monomial_eq, map_mul]
  have hd : ∑ i ∈ e.support, e i = d := (hf.degree_eq_sum_deg_support he).symm
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  rw [Finset.prod_pow_eq_pow_sum, hd, mul_assoc]
  rfl

theorem coeff_spread (f : MvPolynomial σ K) (n : ℕ) :
    (spread f).coeff n = homogeneousComponent n f := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [fun i => spread_form (homogeneousComponent_isHomogeneous i f),
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (homogeneousComponent_eq_zero n f (by omega)).symm

theorem form_of_mul {f g : MvPolynomial σ K} {n : ℕ} (h : (f * g).IsHomogeneous n)
    (h0 : f * g ≠ 0) : ∃ d, f.IsHomogeneous d := by
  have e : spread f * spread g = Polynomial.C (f * g) * Polynomial.X ^ n := by
    rw [← map_mul, spread_form h]
  have ne : spread f * spread g ≠ 0 := by
    rw [e]; exact mul_ne_zero (Polynomial.C_ne_zero.2 h0) (pow_ne_zero _ Polynomial.X_ne_zero)
  have hf := left_ne_zero_of_mul ne
  have hg := right_ne_zero_of_mul ne
  have d1 : (spread f).natDegree + (spread g).natDegree = n := by
    rw [← Polynomial.natDegree_mul hf hg, e, Polynomial.natDegree_C_mul_X_pow _ _ h0]
  have d2 : (spread f).natTrailingDegree + (spread g).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul hf hg, e, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.natTrailingDegree_monomial h0]
  have l1 := Polynomial.natTrailingDegree_le_natDegree (spread f)
  have l2 := Polynomial.natTrailingDegree_le_natDegree (spread g)
  have eq : (spread f).natTrailingDegree = (spread f).natDegree := by omega
  refine ⟨(spread f).natDegree, ?_⟩
  have : f = homogeneousComponent (spread f).natDegree f := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    refine Finset.sum_eq_single_of_mem _ ?_ fun i _ hi => ?_
    · by_contra hn
      have := coeff_spread f (spread f).natDegree
      rw [homogeneousComponent_eq_zero _ _ (by simpa using hn)] at this
      exact hf (Polynomial.leadingCoeff_eq_zero.1 this)
    · rw [← coeff_spread]
      rcases lt_or_gt_of_ne hi with h | h
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
  have hc := homogeneousComponent_isHomogeneous (spread f).natDegree f
  rwa [← this] at hc

end Factor

/-! ### The copy of the plane where `x_j ≠ 0` -/

/-- The polynomial at the points with `x_j = 1`. -/
noncomputable def chart (j : Fin 3) : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (j.insertNth (α := fun _ => MvPolynomial (Fin 2) K) 1 X)

/-- The point with `x_j = 1`. -/
def pt (j : Fin 3) (a : Fin 2 → K) : Fin 3 → K := j.insertNth (α := fun _ => K) 1 a

theorem eval_chart (j : Fin 3) (a : Fin 2 → K) (p : MvPolynomial (Fin 3) K) :
    eval a (chart j p) = eval (pt j a) p := by
  have : (aeval a : _ →ₐ[K] K).comp (chart j) = aeval (pt j a) := by
    ext1 i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp [chart, pt]
  exact DFunLike.congr_fun this p

/-- Make a polynomial homogeneous of degree `N` with `x_j`. -/
noncomputable def homog (j : Fin 3) (N : ℕ) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 3) K :=
  ∑ i ∈ Finset.range (N + 1), X j ^ (N - i) * rename j.succAbove (homogeneousComponent i p)

theorem homog_form (j : Fin 3) (N : ℕ) (p : MvPolynomial (Fin 2) K) :
    (homog j N p).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have h1 : (X j ^ (N - i) : MvPolynomial (Fin 3) K).IsHomogeneous (N - i) := by
    simpa using (isHomogeneous_X K j).pow (N - i)
  have := h1.mul ((homogeneousComponent_isHomogeneous i p).rename_isHomogeneous (f := j.succAbove))
  rwa [Nat.sub_add_cancel (by simpa [Nat.lt_succ_iff] using hi)] at this

theorem chart_homog (j : Fin 3) {N : ℕ} {p : MvPolynomial (Fin 2) K} (h : p.totalDegree ≤ N) :
    chart j (homog j N p) = p := by
  have back : ∀ q : MvPolynomial (Fin 2) K, chart j (rename j.succAbove q) = q := by
    intro q
    have : (chart j).comp (rename j.succAbove) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      ext1 k; simp [chart]
    exact DFunLike.congr_fun this q
  have x1 : chart j (X j : MvPolynomial (Fin 3) K) = 1 := by simp [chart]
  rw [homog, map_sum]
  simp only [map_mul, map_pow, x1, one_pow, one_mul, back]
  conv_rhs => rw [← sum_homogeneousComponent p]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  exact homogeneousComponent_eq_zero i p (by simpa using hi)

theorem chart_injective [Infinite K] (j : Fin 3) {n : ℕ} {g : MvPolynomial (Fin 3) K}
    (hg : g.IsHomogeneous n) (h : chart j g = 0) : g = 0 := by
  have z : X j * g = 0 := MvPolynomial.funext fun x => by
    rw [map_mul, eval_X, map_zero]
    by_cases h0 : x j = 0
    · rw [h0, zero_mul]
    · have e : x = x j • pt j fun k => x (j.succAbove k) / x j := by
        funext i
        refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp [pt, mul_div_cancel₀ _ h0]
      have : eval x g = 0 := by
        rw [e, eval_smul_form hg, ← eval_chart, h, map_zero, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 z).resolve_left (X_ne_zero j)

theorem chart_degree (j : Fin 3) {n : ℕ} {g : MvPolynomial (Fin 3) K} (hg : g.IsHomogeneous n) :
    (chart j g).totalDegree ≤ n := by
  rw [g.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  have hd : ∑ i ∈ e.support, e i = n := (hg.degree_eq_sum_deg_support he).symm
  rw [chart, aeval_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  have c0 : (algebraMap K (MvPolynomial (Fin 2) K) (g.coeff e)).totalDegree = 0 := totalDegree_C _
  rw [c0, zero_add, ← hd]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  have : (j.insertNth (α := fun _ => MvPolynomial (Fin 2) K) 1 X i).totalDegree ≤ 1 := by
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp
  nlinarith

/-- A common factor in the copy of the plane, made homogeneous, is a common factor. -/
theorem chart_coprime [Infinite K] (j : Fin 3) {ι : Type*} {g : ι → MvPolynomial (Fin 3) K}
    (hg : ∀ i, ∃ n, (g i).IsHomogeneous n) (cop : ∀ d, (∀ i, d ∣ g i) → IsUnit d)
    (d : MvPolynomial (Fin 2) K) (hd : ∀ i, d ∣ chart j (g i)) : IsUnit d := by
  have := cop (homog j d.totalDegree d) fun i => by
    obtain ⟨n, hn⟩ := hg i
    obtain ⟨k, hk⟩ := hd i
    by_cases h0 : chart j (g i) = 0
    · rw [chart_injective j hn h0]; exact dvd_zero _
    · have d0 : d ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
      have k0 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
      have deg : d.totalDegree + k.totalDegree ≤ n := by
        rw [← totalDegree_mul_of_isDomain d0 k0, ← hk]; exact chart_degree j hn
      refine ⟨homog j (n - d.totalDegree) k, ?_⟩
      have form := (homog_form j d.totalDegree d).mul (homog_form j (n - d.totalDegree) k)
      rw [Nat.add_sub_cancel' (by omega)] at form
      refine sub_eq_zero.1 (chart_injective j (hn.sub form) ?_)
      rw [map_sub, map_mul, chart_homog j le_rfl, chart_homog j (by omega), hk, sub_self]
  have := this.map (chart j)
  rwa [chart_homog j le_rfl] at this

/-! ### Elimination -/

/-- By Gauss, polynomials without a common factor have none over the field of fractions. This is a
principal ideal domain, and a combination gives, after multiplication by a common denominator, a
constant different from zero. -/
theorem eliminate {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {ι : Type*}
    [Fintype ι] (h : ι → Polynomial R) (cop : ∀ d, (∀ i, d ∣ h i) → IsUnit d) :
    ∃ (a : ι → Polynomial R) (r : R), r ≠ 0 ∧ ∑ i, a i * h i = Polynomial.C r := by
  classical
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let F := FractionRing R
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have injP : Function.Injective (Polynomial.map (algebraMap R F)) := Polynomial.map_injective _ inj
  -- a multiple of a polynomial over the field of fractions has coefficients in `R`
  have den : ∀ c : Polynomial F, ∃ (b : R) (A : Polynomial R), b ≠ 0 ∧
      A.map (algebraMap R F) = Polynomial.C (algebraMap R F b) * c := by
    intro c
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) c
    refine ⟨b, _, nonZeroDivisors.ne_zero hb, e.trans ?_⟩
    rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
  let I : Ideal (Polynomial F) := Ideal.span (Set.range fun i => (h i).map (algebraMap R F))
  obtain ⟨γ, hγ⟩ := (IsPrincipalIdealRing.principal I).principal
  have dvd : ∀ i, γ ∣ (h i).map (algebraMap R F) := fun i => by
    rw [← Ideal.mem_span_singleton]
    have : (h i).map (algebraMap R F) ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rwa [hγ] at this
  have γ0 : γ ≠ 0 := by
    rintro rfl
    refine not_isUnit_zero (cop 0 fun i => ?_)
    have := zero_dvd_iff.1 (dvd i)
    rw [injP (this.trans (Polynomial.map_zero _).symm)]
  have unit : IsUnit γ := by
    obtain ⟨b, A, hb, hA⟩ := den γ
    have b0 : algebraMap R F b ≠ 0 := fun e => hb (inj (e.trans (map_zero _).symm))
    have eγ : γ = Polynomial.C ((algebraMap R F b)⁻¹ * algebraMap R F A.content) *
        A.primPart.map (algebraMap R F) := by
      have : A.map (algebraMap R F) = Polynomial.C (algebraMap R F A.content) *
          A.primPart.map (algebraMap R F) := by
        conv_lhs => rw [A.eq_C_content_mul_primPart]
        rw [Polynomial.map_mul, Polynomial.map_C]
      rw [Polynomial.C_mul, mul_assoc, ← this, hA, ← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ b0, Polynomial.C_1, one_mul]
    have pu := cop A.primPart fun i => A.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map
      ((Dvd.intro_left _ eγ.symm).trans (dvd i))
    rw [eγ]
    refine IsUnit.mul (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun e => γ0 ?_))
      (pu.map (Polynomial.mapRingHom (algebraMap R F)))
    rw [eγ, e, Polynomial.C_0, zero_mul]
  have one : (1 : Polynomial F) ∈ I := by
    rw [hγ]; exact Ideal.mem_span_singleton.2 unit.dvd
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 one
  choose b A hb hA using fun i => den (c i)
  refine ⟨fun i => Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) * A i, ∏ i, b i,
    Finset.prod_ne_zero_iff.2 fun i _ => hb i, injP ?_⟩
  rw [Polynomial.map_sum, Polynomial.map_C]
  have : ∀ i, (Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) * A i * h i).map (algebraMap R F) =
      Polynomial.C (algebraMap R F (∏ i, b i)) * (c i * (h i).map (algebraMap R F)) := by
    intro i
    rw [Polynomial.map_mul, Polynomial.map_mul, hA, Polynomial.map_C,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul (algebraMap R F), Polynomial.C_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hc, mul_one]

/-- The second coordinate takes only finitely many values at the common zeros. -/
theorem second [Infinite K] {ι : Type*} [Fintype ι] (h : ι → MvPolynomial (Fin 2) K)
    (cop : ∀ d, (∀ i, d ∣ h i) → IsUnit d) :
    ∃ S : Set K, S.Finite ∧ ∀ a, (∀ i, eval a (h i) = 0) → a 1 ∈ S := by
  let e := finSuccEquiv K 1
  obtain ⟨a, r, hr, eq⟩ := eliminate (fun i => e (h i)) fun d hd => by
    have := cop (e.symm d) fun i => by
      have := map_dvd e.symm (hd i)
      rwa [e.symm_apply_apply] at this
    have := this.map e
    rwa [e.apply_symm_apply] at this
  let p : Polynomial K := aeval (fun _ => Polynomial.X) r
  have ev : ∀ c, p.eval c = eval (fun _ => c) r := fun c => by
    have : (Polynomial.aeval c).comp (aeval fun _ => Polynomial.X : _ →ₐ[K] Polynomial K) =
        (aeval fun _ => c : MvPolynomial (Fin 1) K →ₐ[K] K) := by ext1 i; simp
    exact DFunLike.congr_fun this r
  have p0 : p ≠ 0 := fun h0 => hr (MvPolynomial.funext fun x => by
    have := ev (x 0)
    rw [h0, Polynomial.eval_zero] at this
    rw [map_zero, this]; congr 2; funext j; fin_cases j; rfl)
  refine ⟨{c | p.IsRoot c}, Polynomial.finite_setOfPred_isRoot p0, fun x hx => ?_⟩
  change p.eval (x 1) = 0
  rw [ev]
  have sx : (fun _ => x 1 : Fin 1 → K) = fun i => x i.succ := by funext j; fin_cases j; rfl
  have cx : x = Fin.cons (x 0) (fun i : Fin 1 => x i.succ) := by
    funext j; refine Fin.cases rfl (fun i => rfl) j
  have := congrArg (fun q => Polynomial.eval (x 0) (Polynomial.map (eval fun i => x i.succ) q)) eq
  simp only [Polynomial.map_C, Polynomial.eval_C] at this
  rw [sx, ← this, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.eval_mul, ← eval_eq_eval_mv_eval', ← cx, hx i, mul_zero]

/-- Polynomials without a common factor have only finitely many common zeros in the plane. -/
theorem finite_zeros [Infinite K] {ι : Type*} [Fintype ι] (h : ι → MvPolynomial (Fin 2) K)
    (cop : ∀ d, (∀ i, d ∣ h i) → IsUnit d) : {a | ∀ i, eval a (h i) = 0}.Finite := by
  obtain ⟨S, hS, h1⟩ := second h cop
  -- in the same way for the first coordinate
  let e := renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  obtain ⟨S', hS', h2⟩ := second (fun i => e (h i)) fun d hd => by
    have := cop (e.symm d) fun i => by
      have := map_dvd e.symm (hd i)
      rwa [e.symm_apply_apply] at this
    have := this.map e
    rwa [e.apply_symm_apply] at this
  refine (Set.Finite.pi' (t := ![S', S]) fun i => by fin_cases i <;> assumption).subset ?_
  intro a ha i
  fin_cases i
  · have := h2 (a ∘ Equiv.swap 0 1) fun i => by
      change eval _ (rename _ (h i)) = 0
      rw [eval_rename, Function.comp_assoc]
      have : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
        funext j; simp
      rw [this]; exact ha i
    simpa using this
  · exact h1 a ha

/-- Forms without a common factor have only finitely many common zeros in `ℙ²`. -/
theorem finite_projZeros [Infinite K] {ι : Type*} [Fintype ι] (g : ι → MvPolynomial (Fin 3) K)
    (hg : ∀ i, ∃ n, (g i).IsHomogeneous n) (cop : ∀ d, (∀ i, d ∣ g i) → IsUnit d) :
    {P : ℙ K (Fin 3 → K) | ∀ i, ZeroAt (g i) P}.Finite := by
  have pt0 : ∀ j (a : Fin 2 → K), pt j a ≠ 0 := fun j a e => by
    have := congrFun e j
    simp [pt] at this
  refine (Set.finite_iUnion fun j : Fin 3 => ((finite_zeros (fun i => chart j (g i))
    (chart_coprime j hg cop)).image fun a => Projectivization.mk K (pt j a) (pt0 j a))).subset ?_
  intro P hP
  obtain ⟨j, hj⟩ := Function.ne_iff.1 P.rep_ne_zero
  have hj : P.rep j ≠ 0 := hj
  let a : Fin 2 → K := fun k => P.rep (j.succAbove k) / P.rep j
  have e : P.rep = P.rep j • pt j a := by
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp [pt, a, mul_div_cancel₀ _ hj]
  have eP : Projectivization.mk K (pt j a) (pt0 j a) = P := by
    conv_rhs => rw [← P.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨P.rep j, e.symm⟩).symm
  refine Set.mem_iUnion.2 ⟨j, a, fun i => ?_, eP⟩
  rw [eval_chart]
  obtain ⟨n, hn⟩ := hg i
  rw [← zeroAt_mk hn _ (pt0 j a), eP]
  exact hP i

/-! ### Step 2 -/

/-- An infinite closed set in `ℙ²` contains the zeros of a form of positive degree. -/
theorem contains_curve [Infinite K] {Z : Set (ℙ K (Fin 3 → K))} (hZ : ProjClosed Z)
    (inf : Z.Infinite) : ∃ (f : MvPolynomial (Fin 3) K) (d : ℕ), 0 < d ∧ f.IsHomogeneous d ∧
      projZeros {f} ⊆ Z := by
  classical
  let : StrongNormalizationMonoid (MvPolynomial (Fin 3) K) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid (MvPolynomial (Fin 3) K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨J, hJ, rfl⟩ := hZ
  -- finitely many forms are enough
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset J).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin 3) K) J))
  have ZT : projZeros J = projZeros (T : Set (MvPolynomial (Fin 3) K)) := by
    refine (projZeros_span J).symm.trans (Eq.trans ?_ (projZeros_span (T : Set (MvPolynomial (Fin 3) K))))
    exact congrArg (fun I : Ideal (MvPolynomial (Fin 3) K) =>
      projZeros (I : Set (MvPolynomial (Fin 3) K))) eT
  rw [ZT] at inf ⊢
  by_cases all : ∀ f ∈ T, f = 0
  · refine ⟨X 0, 1, one_pos, isHomogeneous_X _ _, fun P _ f hf => ?_⟩
    rw [all f hf]; simp [ZeroAt]
  push Not at all
  obtain ⟨f₀, h₀, n₀⟩ := all
  obtain ⟨g, hg, g1⟩ := Finset.extract_gcd (s := T) id ⟨f₀, h₀⟩
  let f := T.gcd id
  have hg : ∀ p ∈ T, p = f * g p := hg
  have f0 : f ≠ 0 := fun e => n₀ (by rw [hg _ h₀, e, zero_mul])
  obtain ⟨d, hd⟩ : ∃ d, f.IsHomogeneous d := by
    obtain ⟨n, hn⟩ := hJ _ (hT h₀)
    rw [hg _ h₀] at hn
    exact form_of_mul hn (by rwa [← hg _ h₀])
  have gforms : ∀ p : T, ∃ n, (g p).IsHomogeneous n := fun ⟨p, hp⟩ => by
    by_cases p0 : g p = 0
    · exact ⟨0, by rw [p0]; exact isHomogeneous_zero _ _ _⟩
    · obtain ⟨n, hn⟩ := hJ _ (hT hp)
      rw [hg _ hp, mul_comm] at hn
      exact form_of_mul hn (mul_ne_zero p0 f0)
  have fin := finite_projZeros (fun p : T => g p) gforms fun D hD => by
    have : D ∣ T.gcd g := Finset.dvd_gcd fun p hp => hD ⟨p, hp⟩
    rw [g1] at this; exact isUnit_of_dvd_one this
  refine ⟨f, d, Nat.pos_of_ne_zero ?_, hd, ?_⟩
  · -- otherwise `f` is a constant and the set is finite
    rintro rfl
    refine inf (fin.subset fun P hP p => ?_)
    have h1 : eval P.rep p.1 = 0 := hP p.1 p.2
    obtain ⟨c, hc⟩ : ∃ c, f = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hd)⟩
    rw [hg _ p.2, map_mul, hc, eval_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left fun c0 => f0 (by rw [hc, c0, C_0])
  · intro P hP p hp
    change eval P.rep p = 0
    rw [hg p hp, map_mul, show eval P.rep f = 0 from hP f rfl, zero_mul]

/-- Set the first `k` variables to zero. -/
noncomputable def kill (k : ℕ) : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval fun i => if i.val < k then 0 else X i

/-- The ideal generated by the first `k` variables, as the kernel of `kill k`. -/
noncomputable def killed (K : Type*) [Field K] (k : ℕ) : Ideal (MvPolynomial (Fin 3) K) :=
  RingHom.ker (kill (K := K) k).toRingHom

theorem mem_killed {k : ℕ} {p : MvPolynomial (Fin 3) K} : p ∈ killed K k ↔ kill k p = 0 := Iff.rfl

instance (k : ℕ) : (killed K k).IsPrime := RingHom.ker_isPrime _

theorem kill_lt {k : ℕ} (hk : k < 3) :
    killed K k < killed K (k + 1) := by
  refine lt_of_le_of_ne (fun p hp => ?_) fun e => ?_
  · have : (kill (K := K) (k + 1)).comp (kill k) = kill (k + 1) := by
      ext1 i
      by_cases h : i.val < k
      · have h' : i.val < k + 1 := by omega
        simp only [kill, AlgHom.comp_apply, aeval_X, h, h', ite_true, map_zero]
      · simp [kill, h]
    rw [mem_killed, ← this, AlgHom.comp_apply, show kill k p = 0 from hp, map_zero]
  · have h1 : X ⟨k, hk⟩ ∈ killed K (k + 1) := by
      rw [mem_killed]; simp [kill]
    rw [← e, mem_killed] at h1
    simp [kill, X_ne_zero] at h1

/-- The ideal `(x₀, x₁, x₂)` has the height `3`, at least. -/
theorem height_vars : 3 ≤ (killed K 3).height := by
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (kill_lt (K := K) (k := 0) (by norm_num))
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (kill_lt (K := K) (k := 1) (by norm_num))
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime (kill_lt (K := K) (k := 2) (by norm_num))
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (killed K 0).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ _ := (add_le_add_left ((add_le_add_left h1 1).trans h2) 1).trans h3

/-- Two forms of positive degree have a common zero in `ℙ²`. -/
theorem common_zero [IsAlgClosed K] {f g : MvPolynomial (Fin 3) K} {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) :
    (projZeros {f, g}).Nonempty := by
  classical
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty, ← projZeros_span] at hn
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {f, g}
  have hI : HomIdeal I := ⟨{f, g}, by rintro _ (rfl | rfl); exacts [⟨_, hf⟩, ⟨_, hg⟩], rfl⟩
  -- the radical contains all variables
  have rad := (ProjectiveNull.cone_iff_radical I).1 ((ProjectiveNull.empty_iff_cone hI).1 hn)
  let M := killed K 3
  have at0 : ∀ p : MvPolynomial (Fin 3) K, kill 3 p = C (eval 0 p) := fun p => by
    have : kill (K := K) 3 = (Algebra.ofId K _).comp (aeval 0) := by ext1 i; simp [kill]
    rw [this]; rfl
  have pos : ∀ {p : MvPolynomial (Fin 3) K} {d : ℕ}, 0 < d → p.IsHomogeneous d → p ∈ M := by
    intro p d hd hp
    rw [mem_killed, at0]
    have := eval_smul_form hp 0 0
    rw [zero_smul, zero_pow hd.ne', zero_mul] at this
    rw [this, C_0]
  have le : I ≤ M := Ideal.span_le.2 (by rintro _ (rfl | rfl); exacts [pos ha hf, pos hb hg])
  have min : M ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, le⟩, fun Q hQ _ => ?_⟩
    have vars : Ideal.span (Set.range X) ≤ Q := Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨n, hn⟩ := rad i
      exact hQ.1.mem_of_pow_mem n (hQ.2 hn))
    refine le_trans (fun p hp => ?_) vars
    have key : ∀ p : MvPolynomial (Fin 3) K, p - C (eval 0 p) ∈ Ideal.span (Set.range X) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q h1 h2 => simpa [add_sub_add_comm] using add_mem h1 h2
      | mul_X p i _ =>
        simpa using Ideal.mul_mem_left (Ideal.span (Set.range X)) p (Ideal.subset_span ⟨i, rfl⟩)
    have h0 : C (eval 0 p) = (0 : MvPolynomial (Fin 3) K) := (at0 p).symm.trans hp
    have := key p
    rwa [h0, sub_zero] at this
  have h2 : M.height ≤ 2 := by
    refine (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I M min).trans ?_
    have := Cardinal.toENat.monotone' ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin 3) K)
      ({f, g} : Set _)).trans (Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton])))
    refine this.trans (le_of_eq ?_)
    norm_num
  exact absurd (height_vars.trans h2) (by decide)

/-- Step 2. Two infinite closed sets in `ℙ²` have a common point. -/
theorem meet [IsAlgClosed K] {Z W : Set (ℙ K (Fin 3 → K))} (hZ : ProjClosed Z) (hW : ProjClosed W)
    (iZ : Z.Infinite) (iW : W.Infinite) : (Z ∩ W).Nonempty := by
  obtain ⟨f, a, ha, hf, h1⟩ := contains_curve hZ iZ
  obtain ⟨g, b, hb, hg, h2⟩ := contains_curve hW iW
  obtain ⟨P, hP⟩ := common_zero ha hb hf hg
  exact ⟨P, h1 fun _ h => hP _ (.inl h), h2 fun _ h => hP _ (.inr h)⟩

/-! ### Step 1 -/

/-- The set `{p} × ℙ¹` is closed. -/
theorem fibre_closed (p : ℙ K (Fin 2 → K)) :
    BiClosed {P : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) | P.1 = p} := by
  refine ⟨{X (.inl 0) * C (p.rep 1) - X (.inl 1) * C (p.rep 0)}, ?_, ?_⟩
  · rintro _ rfl
    have hx : ∀ i, FormX (K := K) (τ := Fin 2) 1 (X (.inl i) * C (p.rep (1 - i))) := fun i => by
      simpa [FormX] using (isWeightedHomogeneous_X K
        (Sum.elim (fun _ => 1) (fun _ => 0) : Fin 2 ⊕ Fin 2 → ℕ) (.inl i)).mul
        (isWeightedHomogeneous_C _ (p.rep (1 - i)))
    have hy : ∀ i, FormY (K := K) (σ := Fin 2) (τ := Fin 2) 0 (X (.inl i) * C (p.rep (1 - i))) :=
      fun i => by
        simpa [FormY] using (isWeightedHomogeneous_X K
          (Sum.elim (fun _ => 0) (fun _ => 1) : Fin 2 ⊕ Fin 2 → ℕ) (.inl i)).mul
          (isWeightedHomogeneous_C _ (p.rep (1 - i)))
    exact ⟨1, 0, (hx 0).sub (hx 1), (hy 0).sub (hy 1)⟩
  · ext ⟨P, Q⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_sub, map_mul, eval_X, eval_C,
      Sum.elim_inl]
    constructor
    · rintro rfl; ring
    · intro h
      rw [← P.mk_rep, ← p.mk_rep, Projectivization.mk_eq_mk_iff']
      by_cases h0 : p.rep 0 = 0
      · have h1 : p.rep 1 ≠ 0 := fun h1 => p.rep_ne_zero (by ext j; fin_cases j <;> assumption)
        refine ⟨P.rep 1 / p.rep 1, funext fun j => ?_⟩
        have : P.rep 0 = 0 := by simpa [h0, h1] using h
        fin_cases j <;> simp [h0, h1, this]
      · refine ⟨P.rep 0 / p.rep 0, funext fun j => ?_⟩
        fin_cases j
        · simp [h0]
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          field_simp
          linear_combination h

theorem line_infinite [Infinite K] : Infinite (ℙ K (Fin 2 → K)) := by
  have ne : ∀ t : K, (![1, t] : Fin 2 → K) ≠ 0 := fun t e => one_ne_zero (congrFun e 0)
  refine Infinite.of_injective (fun t => Projectivization.mk K ![1, t] (ne t)) fun s t h => ?_
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have h0 : c = 1 := by simpa using congrFun hc 0
  have h1 : c * t = s := by simpa using congrFun hc 1
  rw [← h1, h0, one_mul]

/-- Step 1. The product contains two disjoint infinite closed sets. -/
theorem disjoint_lines [Infinite K] : ∃ A B : Set (ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)),
    BiClosed A ∧ BiClosed B ∧ A.Infinite ∧ B.Infinite ∧ A ∩ B = ∅ := by
  have := line_infinite (K := K)
  obtain ⟨p, q, ne⟩ := exists_pair_ne (ℙ K (Fin 2 → K))
  have inf : ∀ p : ℙ K (Fin 2 → K),
      {P : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) | P.1 = p}.Infinite := fun p =>
    Set.infinite_of_injective_forall_mem (f := fun q => (p, q))
      (fun _ _ h => congrArg Prod.snd h) fun _ => rfl
  refine ⟨_, _, fibre_closed p, fibre_closed q, inf p, inf q, ?_⟩
  ext P
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, h'⟩
  exact ne (h.symm.trans h')

/-- x.geo.varieties.plane-product.solution. The statement of the problem, and before it the two
facts of the answer. -/
theorem planeProduct (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ Z W : Set (ℙ K (Fin 3 → K)), ProjClosed Z → ProjClosed W → Z.Infinite → W.Infinite →
      (Z ∩ W).Nonempty) ∧
    (∃ A B : Set (ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)),
      BiClosed A ∧ BiClosed B ∧ A.Infinite ∧ B.Infinite ∧ A ∩ B = ∅) ∧
    ¬ ∃ φ : ℙ K (Fin 3 → K) → ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K), Function.Bijective φ ∧
      (∀ Z, ProjClosed Z → BiClosed (φ '' Z)) ∧ ∀ W, BiClosed W → ProjClosed (φ ⁻¹' W) := by
  refine ⟨fun Z W => meet, disjoint_lines, ?_⟩
  -- Step 3
  rintro ⟨φ, bij, -, pre⟩
  obtain ⟨A, B, cA, cB, iA, iB, disj⟩ := disjoint_lines (K := K)
  obtain ⟨P, hA, hB⟩ := meet (pre A cA) (pre B cB) (iA.preimage (by simp [bij.2.range_eq]))
    (iB.preimage (by simp [bij.2.range_eq]))
  have : φ P ∈ A ∩ B := ⟨hA, hB⟩
  rw [disj] at this
  exact this

end Arche.Lessons.Varieties.PlaneProduct
