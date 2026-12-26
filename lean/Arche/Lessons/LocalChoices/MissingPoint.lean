import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Basis.Basic
import Arche.Lessons.Sheaves.Spec
import Arche.Lessons.Sheaves.Cech

/-! # x.top.choices.missing-point.solution: what is missing at one point -/

open MvPolynomial TopologicalSpace Submodule
open PrimeSpectrum (basicOpen)
noncomputable section
namespace Arche.Lessons.LocalChoices.MissingPoint
open Arche.Lessons.Sheaves Arche.Lessons.Sheaves.Spec

variable (K : Type) [Field K]

/-- `R = K[x,y]`; the variables are `X 0` and `X 1`. -/
abbrev R : Type := MvPolynomial (Fin 2) K
/-- The field `K(x,y)`. -/
abbrev F : Type := FractionRing (R K)

variable {K}

/-- The elements `x` and `y` of `K(x,y)`. -/
def x : F K := algebraMap (R K) _ (X 0)
def y : F K := algebraMap (R K) _ (X 1)

lemma inj : Function.Injective (algebraMap (R K) (F K)) := IsFractionRing.injective _ _
lemma x_ne : (x : F K) ≠ 0 := (map_ne_zero_iff _ inj).2 (X_ne_zero 0)
lemma y_ne : (y : F K) ≠ 0 := (map_ne_zero_iff _ inj).2 (X_ne_zero 1)

/-- `R_f ⊆ K(x,y)`: the fractions with a power of `f` as denominator, as a space over `K`. -/
def frac (f : R K) : Submodule K (F K) where
  carrier := {z | ∃ (n : ℕ) (p : R K), z * algebraMap _ _ f ^ n = algebraMap _ _ p}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro z w ⟨n, p, hp⟩ ⟨m, q, hq⟩
    refine ⟨n + m, p * f ^ m + q * f ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, map_pow, map_pow]
    ring
  smul_mem' := by
    rintro c z ⟨n, p, hp⟩
    exact ⟨n, c • p, by rw [smul_mul_assoc, hp, algebraMap_smul_eq c p]⟩
where
  algebraMap_smul_eq (c : K) (p : R K) :
      c • algebraMap (R K) (F K) p = algebraMap _ _ (c • p) :=
    (map_smul (IsScalarTower.toAlgHom K (R K) (F K)) c p).symm

/-! ## Step 1: monomials -/

/-- The monomial `x^i y^j` with integers `i`, `j`. -/
def mon (t : ℤ × ℤ) : F K := x ^ t.1 * y ^ t.2

lemma mon_mul (s t : ℤ × ℤ) : (mon s * mon t : F K) = mon (s + t) := by
  simp only [mon, Prod.fst_add, Prod.snd_add, zpow_add₀ (x_ne (K := K)), zpow_add₀ (y_ne (K := K))]; ring

lemma mon_ne (t : ℤ × ℤ) : (mon t : F K) ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ x_ne) (zpow_ne_zero _ y_ne)

/-- Exponents that are natural numbers. -/
def ex (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

lemma ex_zero (a b : ℕ) : ex a b 0 = a := by simp [ex]
lemma ex_one (a b : ℕ) : ex a b 1 = b := by simp [ex]
lemma eq_ex (e : Fin 2 →₀ ℕ) : e = ex (e 0) (e 1) := by
  ext i; fin_cases i
  · exact (ex_zero _ _).symm
  · exact (ex_one _ _).symm

lemma map_monomial (a b : ℕ) (c : K) :
    algebraMap (R K) (F K) (monomial (ex a b) c) = c • mon (a, b) := by
  have : monomial (ex a b) c = c • (X 0 ^ a * X 1 ^ b : R K) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, smul_monomial, one_mul,
      smul_eq_mul, mul_one, ex]
  rw [this, ← frac.algebraMap_smul_eq, map_mul, map_pow, map_pow, mon, zpow_natCast, zpow_natCast]
  rfl

/-- The monomials are linearly independent: a power of `xy` makes all exponents natural. -/
lemma mon_independent : LinearIndependent K (mon : ℤ × ℤ → F K) := by
  rw [linearIndependent_iff']
  intro s g hg t ht
  let M : ℕ := ∑ u ∈ s, (u.1.natAbs + u.2.natAbs)
  have hM (u) (hu : u ∈ s) : u.1.natAbs + u.2.natAbs ≤ M :=
    Finset.single_le_sum (f := fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs)
      (fun _ _ => Nat.zero_le _) hu
  let e (u : ℤ × ℤ) : Fin 2 →₀ ℕ := ex (u.1 + M).toNat (u.2 + M).toNat
  have zero : ∑ u ∈ s, monomial (e u) (g u) = (0 : R K) := by
    apply inj
    rw [map_sum, map_zero, ← zero_mul (mon ((M : ℤ), (M : ℤ))), ← hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have := hM u hu
    rw [map_monomial, smul_mul_assoc, mon_mul]
    congr 2
    ext <;> simp <;> omega
  have := congrArg (lcoeff K (e t)) zero
  rw [map_sum, map_zero, Finset.sum_eq_single t] at this
  · exact (by simp : lcoeff K (e t) (monomial (e t) (g t)) = g t).symm.trans this
  · intro u hu ne
    refine (coeff_monomial _ _ _).trans (ite_eq_right ?_)
    intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [e, ex_zero, ex_one] at h0 h1
    have := hM u hu
    have := hM t ht
    exact ne (Prod.ext (by omega) (by omega))
  · exact fun h => (h ht).elim

/-- A polynomial times a monomial is a combination of monomials. -/
lemma poly_mem {S : Set (ℤ × ℤ)} (t : ℤ × ℤ) (hS : ∀ a b : ℕ, ((a : ℤ), (b : ℤ)) + t ∈ S) (p : R K) :
    algebraMap (R K) (F K) p * mon t ∈ span K (mon '' S) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [eq_ex e, map_monomial, smul_mul_assoc, mon_mul]
    exact smul_mem _ _ (subset_span ⟨_, hS _ _, rfl⟩)
  | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq

lemma mon_mem {f : R K} (t : ℤ × ℤ) (n a b : ℕ)
    (h : mon t * algebraMap (R K) (F K) f ^ n = mon ((a : ℤ), (b : ℤ))) :
    mon t ∈ frac f :=
  ⟨n, monomial (ex a b) 1, by rw [h, map_monomial, one_smul]⟩

lemma x_pow (n : ℕ) : algebraMap (R K) (F K) (X 0) ^ n = mon (n, 0) := by simp [mon, x]
lemma y_pow (n : ℕ) : algebraMap (R K) (F K) (X 1) ^ n = mon (0, n) := by simp [mon, y]
lemma xy_pow (n : ℕ) : algebraMap (R K) (F K) (X 0 * X 1) ^ n = mon (n, n) := by
  simp [mon, x, y, mul_pow]

/-- `z = p f^{-n}`. -/
lemma solve {z w : F K} {t : ℤ × ℤ} (h : z * mon t = w) : z = w * mon (-t) := by
  rw [← h, mul_assoc, mon_mul, add_neg_cancel]; simp [mon]

/-- `R_x` is spanned by the monomials with `j ≥ 0`. -/
lemma frac_x : frac (X 0 : R K) = span K (mon '' {t | 0 ≤ t.2}) := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · rintro z ⟨n, p, h⟩
    rw [x_pow] at h
    rw [solve h]
    exact poly_mem _ (fun a b => by simp) p
  · rintro _ ⟨t, ht, rfl⟩
    refine mon_mem t (-t.1).toNat t.1.toNat t.2.toNat ?_
    rw [x_pow, mon_mul]
    congr 1
    have : 0 ≤ t.2 := ht
    ext <;> simp <;> omega

/-- `R_y` is spanned by the monomials with `i ≥ 0`. -/
lemma frac_y : frac (X 1 : R K) = span K (mon '' {t | 0 ≤ t.1}) := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · rintro z ⟨n, p, h⟩
    rw [y_pow] at h
    rw [solve h]
    exact poly_mem _ (fun a b => by simp) p
  · rintro _ ⟨t, ht, rfl⟩
    refine mon_mem t (-t.2).toNat t.1.toNat t.2.toNat ?_
    rw [y_pow, mon_mul]
    congr 1
    have : 0 ≤ t.1 := ht
    ext <;> simp <;> omega

/-- `R_{xy}` is spanned by all monomials. -/
lemma frac_xy : frac (X 0 * X 1 : R K) = span K (Set.range mon) := by
  rw [← Set.image_univ]
  refine le_antisymm ?_ (span_le.2 ?_)
  · rintro z ⟨n, p, h⟩
    rw [xy_pow] at h
    rw [solve h]
    exact poly_mem _ (fun a b => trivial) p
  · rintro _ ⟨t, -, rfl⟩
    refine mon_mem t (t.1.natAbs + t.2.natAbs) (t.1 + (t.1.natAbs + t.2.natAbs)).toNat
      (t.2 + (t.1.natAbs + t.2.natAbs)).toNat ?_
    rw [xy_pow, mon_mul]
    congr 1
    have := neg_abs_le t.1
    have := neg_abs_le t.2
    have := abs_nonneg t.1
    have := abs_nonneg t.2
    ext <;> simp <;> omega

/-- `R_x + R_y` is spanned by the monomials with `i ≥ 0` or `j ≥ 0`. -/
lemma sum_eq : frac (X 0 : R K) ⊔ frac (X 1) = span K (mon '' {t | 0 ≤ t.1 ∨ 0 ≤ t.2}) := by
  rw [frac_x, frac_y, ← span_union, ← Set.image_union]
  congr 2
  ext t; exact or_comm

lemma sum_le : frac (X 0 : R K) ⊔ frac (X 1) ≤ frac (X 0 * X 1) := by
  rw [sum_eq, frac_xy]; exact span_mono (Set.image_subset_range _ _)

/-- `R_{xy} / (R_x + R_y)`. -/
abbrev Quot (K : Type) [Field K] : Type :=
  frac (X 0 * X 1 : R K) ⧸ (frac (X 0 : R K) ⊔ frac (X 1)).comap (frac (X 0 * X 1 : R K)).subtype

/-- The class of an element of `R_{xy}`. -/
abbrev mk (z : F K) (h : z ∈ frac (X 0 * X 1 : R K)) : Quot K := Submodule.Quotient.mk ⟨z, h⟩

lemma mk_eq_zero {z : F K} (h : z ∈ frac (X 0 * X 1 : R K)) :
    mk z h = 0 ↔ z ∈ frac (X 0 : R K) ⊔ frac (X 1) := Submodule.Quotient.mk_eq_zero _

lemma mon_xy (t : ℤ × ℤ) : mon t ∈ frac (X 0 * X 1 : R K) := by
  rw [frac_xy]; exact subset_span ⟨t, rfl⟩

/-- The basis of `R_{xy}` of all monomials `x^i y^j`. -/
def monBasis (K : Type) [Field K] : Module.Basis (ℤ × ℤ) K (frac (X 0 * X 1 : R K)) :=
  (Module.Basis.span mon_independent).map (LinearEquiv.ofEq _ _ frac_xy.symm)

lemma monBasis_apply (t : ℤ × ℤ) : (monBasis K t : F K) = mon t := by
  simp [monBasis, Module.Basis.span_apply]

/-- `R_x + R_y` inside `R_{xy}`, spanned by a part of the basis. -/
lemma comap_eq : (frac (X 0 : R K) ⊔ frac (X 1)).comap (frac (X 0 * X 1 : R K)).subtype =
    span K (monBasis K '' {t | 0 ≤ t.1 ∨ 0 ≤ t.2}) := by
  apply Submodule.map_injective_of_injective (frac (X 0 * X 1 : R K)).injective_subtype
  rw [Submodule.map_comap_subtype, inf_eq_right.2 sum_le, sum_eq, Submodule.map_span, Set.image_image]
  congr 1
  exact Set.image_congr fun t _ => (monBasis_apply t).symm

/-- The exponents `(-a,-b)`. -/
def neg (q : ℕ+ × ℕ+) : ℤ × ℤ := (-(q.1 : ℤ), -(q.2 : ℤ))

lemma neg_injective : Function.Injective neg := fun p q h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [neg, neg_inj, Nat.cast_inj, PNat.coe_inj] at h1 h2
  exact Prod.ext h1 h2

/-- Part (b): the classes of the other monomials are a basis of the quotient. -/
theorem partB : ∃ B : Module.Basis (ℕ+ × ℕ+) K (Quot K),
    ∀ a b : ℕ+, B (a, b) = mk (x ^ (-(a : ℤ)) * y ^ (-(b : ℤ))) (mon_xy (-a, -b)) := by
  let q := Submodule.mkQ ((frac (X 0 : R K) ⊔ frac (X 1)).comap (frac (X 0 * X 1 : R K)).subtype)
  let v : ℕ+ × ℕ+ → Quot K := q ∘ (monBasis K ∘ neg)
  have li : LinearIndependent K v := by
    refine ((monBasis K).linearIndependent.comp neg neg_injective).map ?_
    rw [Submodule.ker_mkQ, comap_eq, Set.range_comp]
    refine (monBasis K).linearIndependent.disjoint_span_image (Set.disjoint_left.2 ?_)
    rintro _ ⟨p, rfl⟩ h
    have h1 := p.1.pos
    have h2 := p.2.pos
    simp only [neg, Set.mem_ofPred_eq] at h
    omega
  have sp : ⊤ ≤ span K (Set.range v) := by
    rw [← Submodule.range_mkQ, LinearMap.range_eq_map, ← (monBasis K).span_eq, Submodule.map_span,
      span_le]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    by_cases ht : 0 ≤ t.1 ∨ 0 ≤ t.2
    · have : q (monBasis K t) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ, comap_eq]
        exact subset_span ⟨t, ht, rfl⟩
      exact this ▸ zero_mem _
    · push Not at ht
      refine subset_span ⟨(⟨t.1.natAbs, by omega⟩, ⟨t.2.natAbs, by omega⟩), ?_⟩
      refine congrArg (fun s => q (monBasis K s)) (Prod.ext ?_ ?_) <;> simp only [neg, PNat.mk_coe] <;> omega
  refine ⟨Module.Basis.mk li sp, fun a b => ?_⟩
  rw [Module.Basis.mk_apply]
  exact congrArg q (Subtype.ext (monBasis_apply _))

/-! ## Step 2: the two fractions -/

lemma first_split : (x + y) ^ 2 / (x * y) = (y / x + 2 : F K) + x / y := by
  have := x_ne (K := K); have := y_ne (K := K)
  field_simp; ring

/-- Part (a): the first fraction is a sum, the second is not. -/
theorem partA : (∃ u ∈ frac (X 0 : R K), ∃ v ∈ frac (X 1 : R K), u + v = (x + y) ^ 2 / (x * y)) ∧
    ¬ ∃ u ∈ frac (X 0 : R K), ∃ v ∈ frac (X 1 : R K), u + v = 1 / (x * y) := by
  constructor
  · refine ⟨y / x + 2, ⟨1, X 1 + 2 * X 0, ?_⟩, x / y, ⟨1, X 0, ?_⟩, first_split.symm⟩
    · have := x_ne (K := K)
      rw [map_add, map_mul, map_ofNat]
      change (y / x + 2) * x ^ 1 = y + 2 * x
      field_simp
    · have := y_ne (K := K)
      change x / y * y ^ 1 = x
      field_simp
  · intro h
    obtain ⟨B, hB⟩ := partB (K := K)
    have := B.ne_zero (1, 1)
    rw [hB] at this
    refine this ((mk_eq_zero _).2 (Submodule.mem_sup.2 ?_))
    convert h using 5
    simp [mul_comm]

/-! ## Step 3: the hypothesis -/

/-- The ideal `(x,y)` consists of the polynomials with the value `0` at the origin. -/
lemma origin_eq : Ideal.span {X 0, X 1} = RingHom.ker (constantCoeff : R K →+* K) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;> exact constantCoeff_X K _
  · intro p hp
    have : ({X 0, X 1} : Set (R K)) = X '' Set.univ := by
      ext q; simp [Fin.exists_fin_two, eq_comm]
    rw [this, mem_ideal_span_X_image]
    intro e he
    by_contra! h
    have : e = 0 := Finsupp.ext fun i => h i trivial
    exact mem_support_iff.1 he (this ▸ hp)

lemma origin_maximal : (Ideal.span {X 0, X 1} : Ideal (R K)).IsMaximal := by
  rw [origin_eq]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, constantCoeff_C _ c⟩

/-- The origin, as a point of the spectrum. -/
def origin (K : Type) [Field K] : PrimeSpectrum (R K) := ⟨_, origin_maximal.isPrime⟩

/-- The sets `D(x)` and `D(y)`. -/
def U (K : Type) [Field K] (i : Fin 2) : Opens (PrimeSpectrum (R K)) := basicOpen (X i)

lemma origin_notMem (i : Fin 2) : origin K ∉ U K i := fun h =>
  h (Ideal.subset_span (by fin_cases i <;> simp))

/-- `D(x) ∪ D(y)` is the plane without the origin. -/
lemma mem_union (Q : PrimeSpectrum (R K)) : Q ∈ ⨆ i, U K i ↔ Q ≠ origin K := by
  constructor
  · rintro h rfl
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
    exact origin_notMem i hi
  · intro ne
    by_contra h
    rw [Opens.mem_iSup] at h
    push Not at h
    have mem (i) : X i ∈ Q.asIdeal := not_not.1 (h i)
    refine ne (PrimeSpectrum.ext (origin_maximal.eq_of_le Q.2.ne_top (Ideal.span_le.2 ?_)).symm)
    rintro _ (rfl | rfl)
    exacts [mem 0, mem 1]

/-- No combination of powers of `x` and `y` is `1`. -/
lemma no_combination (n k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0) (b c : R K) :
    b * X 0 ^ n + c * X 1 ^ k ≠ 1 := by
  intro h
  have := congrArg constantCoeff h
  simp [hn, hk] at this

/-! ### The quotient is a cohomology group -/

section TwoSets
variable {T : Type} [TopologicalSpace T] {G : Presheaf T} {W : Fin 2 → Opens T}

/-- For two sets a cocycle is any section over the intersection. -/
lemma exists_cocycle (w : G.sec (W 0 ⊓ W 1)) : ∃ c : Z1 G W, c.1 0 1 = w := by
  let c : ∀ i j, G.sec (W i ⊓ W j) := fun i j => match i, j with
    | 0, 0 => 0
    | 0, 1 => w
    | 1, 0 => -G.res (le_inf inf_le_right inf_le_left) w
    | 1, 1 => 0
  refine ⟨⟨c, fun i j k => ?_⟩, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [c]

lemma cls_zero_iff (c : Z1 G W) : cls G W c = 0 ↔ ∃ (g : G.sec (W 0)) (h : G.sec (W 1)),
    c.1 0 1 = G.res inf_le_right h - G.res inf_le_left g := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g 0, g 1, hg 0 1⟩
  · rintro ⟨g, h, e⟩
    let q : ∀ i, G.sec (W i) := fun i => match i with
      | 0 => g
      | 1 => h
    refine ⟨q, fun i j => ?_⟩
    have s := Z1.symm c.2 (i := 0) (j := 1) (V := W 1 ⊓ W 0) (le_inf inf_le_right inf_le_left) le_rfl
    rw [G.res_self, e] at s
    fin_cases i <;> fin_cases j
    · exact (Z1.self c.2 0).trans (sub_self _).symm
    · exact e
    · refine s.trans ?_
      rw [map_sub, G.res_res, G.res_res, neg_sub]
    · exact (Z1.self c.2 1).trans (sub_self _).symm
end TwoSets

/-- `R_f` as a ring of fractions, sent into `K(x,y)`. -/
def emb (f : R K) (hf : f ≠ 0) : Localization.Away f →ₐ[R K] F K :=
  IsLocalization.Away.liftAlgHom (f := Algebra.ofId _ _) f
    (IsUnit.mk0 _ ((map_ne_zero_iff _ inj).2 hf))

lemma emb_injective {f : R K} (hf : f ≠ 0) : Function.Injective (emb f hf) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f z
  have := congrArg (emb f hf) h
  rw [map_mul, hz, zero_mul, AlgHom.commutes] at this
  have a0 : a = 0 := inj (this.symm.trans (map_zero _).symm)
  rw [a0, map_zero] at h
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow n
    ).mul_left_eq_zero.1 h

lemma emb_range {f : R K} (hf : f ≠ 0) (z : F K) : z ∈ frac f ↔ ∃ w, emb f hf w = z := by
  have f0 : algebraMap (R K) (F K) f ≠ 0 := (map_ne_zero_iff _ inj).2 hf
  constructor
  · rintro ⟨n, p, h⟩
    refine ⟨algebraMap _ _ p * IsLocalization.Away.invSelf f ^ n,
      mul_right_cancel₀ (pow_ne_zero n f0) ?_⟩
    rw [h, ← (emb f hf).commutes f, ← map_pow, ← map_mul, mul_assoc, ← mul_pow,
      mul_comm (IsLocalization.Away.invSelf f), IsLocalization.Away.mul_invSelf, one_pow, mul_one,
      AlgHom.commutes]
  · rintro ⟨w, rfl⟩
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f w
    refine ⟨n, a, ?_⟩
    rw [← (emb f hf).commutes f, ← map_pow, ← map_mul, h, AlgHom.commutes]

lemma emb_res {f g : R K} (hf : f ≠ 0) (hg : g ≠ 0) (h : basicOpen g ≤ basicOpen f)
    (z : Localization.Away f) : emb g hg (res h z) = emb f hf z :=
  DFunLike.congr_fun (hom_unique ((emb g hg).comp (res h)) (emb f hf)) z

variable (O : Model (R K))

/-- The sections of `𝒪` over `D(f)` as elements of `K(x,y)`. -/
def sec (f : R K) (hf : f ≠ 0) : O.sheaf.toPresheaf.sec (basicOpen f) →+ F K :=
  (emb f hf).toRingHom.toAddMonoidHom.comp (O.val f).toAddEquiv.toAddMonoidHom

lemma sec_res {f g : R K} (hf : f ≠ 0) (hg : g ≠ 0) (h : basicOpen g ≤ basicOpen f) (s) :
    sec O g hg (O.sheaf.toPresheaf.res h s) = sec O f hf s :=
  (congrArg (emb g hg) (O.val_res h s)).trans (emb_res hf hg h _)

lemma sec_injective {f : R K} (hf : f ≠ 0) : Function.Injective (sec O f hf) :=
  (emb_injective hf).comp (O.val f).injective

lemma sec_range {f : R K} (hf : f ≠ 0) (z : F K) : z ∈ frac f ↔ ∃ s, sec O f hf s = z := by
  rw [emb_range hf]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(O.val f).symm w, congrArg (emb f hf) ((O.val f).apply_symm_apply w)⟩
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩

lemma X_mul_ne : (X 0 * X 1 : R K) ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)

lemma inter_eq : basicOpen (X 0 * X 1 : R K) = U K 0 ⊓ U K 1 := PrimeSpectrum.basicOpen_mul _ _

/-- The fraction `s_{12}` of a cocycle. -/
def value (c : Z1 O.sheaf.toPresheaf (U K)) : F K :=
  sec O _ X_mul_ne (O.sheaf.toPresheaf.res inter_eq.le (c.1 0 1))

lemma value_mem (c : Z1 O.sheaf.toPresheaf (U K)) : value O c ∈ frac (X 0 * X 1 : R K) :=
  (sec_range O X_mul_ne _).2 ⟨_, rfl⟩

/-- A class is `0` if and only if its fraction lies in `R_x + R_y`. -/
lemma cls_zero_iff_mem (c : Z1 O.sheaf.toPresheaf (U K)) :
    cls _ _ c = 0 ↔ value O c ∈ frac (X 0 : R K) ⊔ frac (X 1) := by
  have key (g : O.sheaf.toPresheaf.sec (U K 0)) (h : O.sheaf.toPresheaf.sec (U K 1)) :
      sec O _ X_mul_ne (O.sheaf.toPresheaf.res inter_eq.le (O.sheaf.toPresheaf.res inf_le_right h -
        O.sheaf.toPresheaf.res inf_le_left g)) =
      sec O (X 1) (X_ne_zero 1) h - sec O (X 0) (X_ne_zero 0) g := by
    rw [map_sub, map_sub, Presheaf.res_res, Presheaf.res_res]
    exact congrArg₂ (· - ·) (sec_res O _ _ (mul_right_le _ _) h) (sec_res O _ _ (mul_left_le _ _) g)
  rw [cls_zero_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨g, h, e⟩
    refine ⟨-sec O (X 0) (X_ne_zero 0) g, neg_mem ((sec_range O _ _).2 ⟨_, rfl⟩),
      sec O (X 1) (X_ne_zero 1) h, (sec_range O _ _).2 ⟨_, rfl⟩, ?_⟩
    rw [value, e, key]; abel
  · rintro ⟨u, hu, v, hv, e⟩
    obtain ⟨g, rfl⟩ := (sec_range O (X_ne_zero 0) _).1 hu
    obtain ⟨h, rfl⟩ := (sec_range O (X_ne_zero 1) _).1 hv
    refine ⟨-g, h, O.sheaf.toPresheaf.res_injective_of_le inter_eq.le inter_eq.ge
      (sec_injective O X_mul_ne ?_)⟩
    refine e.symm.trans (Eq.trans ?_ (key _ _).symm)
    rw [map_neg]; abel

/-- The class in `R_{xy} / (R_x + R_y)` of a cocycle. -/
def toQuot : Z1 O.sheaf.toPresheaf (U K) →+ Quot K :=
  AddMonoidHom.mk' (fun c => mk (value O c) (value_mem O c)) fun c c' => by
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_add _)
    change sec O _ _ (O.sheaf.toPresheaf.res _ (c.1 0 1 + c'.1 0 1)) = _
    rw [map_add, map_add]; rfl

lemma toQuot_surjective : Function.Surjective (toQuot O) := by
  intro z
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨s, rfl⟩ := (sec_range O X_mul_ne z).1 hz
  obtain ⟨c, hc⟩ := exists_cocycle (G := O.sheaf.toPresheaf) (W := U K)
    (O.sheaf.toPresheaf.res inter_eq.ge s)
  refine ⟨c, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  change sec O _ _ (O.sheaf.toPresheaf.res _ (c.1 0 1)) = _
  rw [hc, Presheaf.res_res, Presheaf.res_self]

/-- The quotient is the group `Ȟ¹(𝒰, 𝒪)` of the family `D(x)`, `D(y)`. -/
theorem cohomology : ∃ e : H O.sheaf.toPresheaf (U K) 1 ≃+ Quot K,
    ∀ c, e (cls _ _ c) = mk (value O c) (value_mem O c) := by
  have ker : (cls O.sheaf.toPresheaf (U K)).ker = (toQuot O).ker := by
    ext c
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, cls_zero_iff_mem]
    exact (mk_eq_zero _).symm
  let e₁ := QuotientAddGroup.quotientKerEquivOfSurjective _ (cls_surjective O.sheaf.toPresheaf (U K))
  let e₂ := QuotientAddGroup.quotientKerEquivOfSurjective _ (toQuot_surjective O)
  refine ⟨e₁.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq ker).trans e₂), fun c => ?_⟩
  have : e₁.symm (cls _ _ c) = QuotientAddGroup.mk c := e₁.symm_apply_eq.2 rfl
  rw [AddEquiv.trans_apply, this]
  rfl

/-- Certifies `x.top.choices.missing-point.solution`: (a), (b), and in (c) that the ideal `(x,y)` lies
in neither `D(x)` nor `D(y)`, that these sets cover exactly the other points, that no combination of
powers with exponents at least `1` is `1`, and that the quotient is the first cohomology of the two
sets. -/
theorem solution (K : Type) [Field K] :
    ((∃ u ∈ frac (X 0 : R K), ∃ v ∈ frac (X 1 : R K), u + v = (x + y) ^ 2 / (x * y)) ∧
      ¬ ∃ u ∈ frac (X 0 : R K), ∃ v ∈ frac (X 1 : R K), u + v = 1 / (x * y)) ∧
    (∃ B : Module.Basis (ℕ+ × ℕ+) K (Quot K),
      ∀ a b : ℕ+, B (a, b) = mk (x ^ (-(a : ℤ)) * y ^ (-(b : ℤ))) (mon_xy (-a, -b))) ∧
    ((origin K).asIdeal = Ideal.span {X 0, X 1} ∧ (∀ i, origin K ∉ U K i) ∧
      ⨆ i, U K i ≠ ⊤ ∧ (∀ Q, Q ∈ ⨆ i, U K i ↔ Q ≠ origin K) ∧
      (∀ n k : ℕ, n ≠ 0 → k ≠ 0 → ∀ b c : R K, b * X 0 ^ n + c * X 1 ^ k ≠ 1) ∧
      ∀ O : Model (R K), ∃ e : H O.sheaf.toPresheaf (U K) 1 ≃+ Quot K,
        ∀ c, e (cls _ _ c) = mk (value O c) (value_mem O c)) :=
  ⟨partA, partB, rfl, origin_notMem, fun h => (mem_union (origin K)).1 (h ▸ trivial) rfl, mem_union,
    no_combination, cohomology⟩

end Arche.Lessons.LocalChoices.MissingPoint
