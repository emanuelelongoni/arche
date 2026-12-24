import Arche.Lessons.Depth.CohenMacaulay
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Field

namespace Arche.Lessons.Depth.Embedded

open Arche.Lessons.Depth.Shared IsLocalRing

noncomputable section

universe u
variable (K : Type u) [Field K]

/-- The ideal `(x, y)` of `K[x, y]`. -/
def origin : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- `(x, y)` consists of the polynomials without constant term. -/
lemma mem_origin (p : MvPolynomial (Fin 2) K) :
    p ∈ origin K ↔ MvPolynomial.constantCoeff p = 0 := by
  have le : origin K ≤ RingHom.ker MvPolynomial.constantCoeff := by
    rw [origin, Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp
  refine ⟨fun h => le h, fun h => ?_⟩
  let π := Ideal.Quotient.mkₐ K (origin K)
  have hπ : π = (Algebra.ofId K _).comp (MvPolynomial.aeval (fun _ => (0 : K))) := by
    ext i
    have : MvPolynomial.X i ∈ origin K := Ideal.subset_span (by fin_cases i <;> simp)
    simpa [π] using Ideal.Quotient.eq_zero_iff_mem.mpr this
  have h0 : MvPolynomial.aeval (fun _ => (0 : K)) p = 0 := by
    rw [MvPolynomial.aeval_zero', h, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by
    change π p = 0
    rw [hπ, AlgHom.comp_apply, h0, map_zero])

instance : (origin K).IsPrime := by
  have : origin K = RingHom.ker MvPolynomial.constantCoeff := Ideal.ext fun p => mem_origin K p
  rw [this]
  exact RingHom.ker_isPrime _

/-- The local ring `S` of the plane at the origin. -/
abbrev S : Type u := Localization.AtPrime (origin K)

/-- The ideal `(x², xy)` of `S`. -/
def relations : Ideal (S K) :=
  (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}).map
    (algebraMap (MvPolynomial (Fin 2) K) (S K))

/-- The ring `R = S/(x², xy)`. -/
def Thick : Type u := S K ⧸ relations K

instance : CommRing (Thick K) := inferInstanceAs (CommRing (S K ⧸ relations K))

/-- The projection `S → R`. -/
def proj : S K →+* Thick K := Ideal.Quotient.mk (relations K)

lemma proj_surjective : Function.Surjective (proj K) := Ideal.Quotient.mk_surjective

/-- The image of a polynomial in `R`. -/
def toRing : MvPolynomial (Fin 2) K →+* Thick K :=
  (proj K).comp (algebraMap _ _)

/-- The images of the variables. -/
def x : Thick K := toRing K (MvPolynomial.X 0)
def y : Thick K := toRing K (MvPolynomial.X 1)

/-- Every element of `R` is a fraction with a denominator that has a constant term. -/
lemma fraction (a : Thick K) : ∃ p s : MvPolynomial (Fin 2) K, s ∉ origin K ∧
    IsUnit (toRing K s) ∧ a * toRing K s = toRing K p := by
  obtain ⟨b, rfl⟩ := proj_surjective K a
  obtain ⟨⟨p, s⟩, h⟩ := IsLocalization.surj (origin K).primeCompl b
  refine ⟨p, s, s.2, (IsLocalization.map_units (S K) s).map (proj K), ?_⟩
  change proj K b * proj K _ = proj K _
  rw [← map_mul, h]

lemma toRing_eq_zero (p : MvPolynomial (Fin 2) K) : toRing K p = 0 ↔ ∃ s ∉ origin K,
    s * p ∈ Ideal.span {MvPolynomial.X (R := K) (0 : Fin 2) ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1} := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  rw [relations, IsLocalization.algebraMap_mem_map_algebraMap_iff (origin K).primeCompl]
  exact Iff.rfl

/-- The element `x` is not zero: no polynomial in `(x², xy)` has a term `c x`. -/
lemma x_ne : x K ≠ 0 := by
  intro h
  obtain ⟨s, hs, mem⟩ := (toRing_eq_zero K _).mp h
  refine hs ((mem_origin K s).mpr ?_)
  let c (p : MvPolynomial (Fin 2) K) : K := p.coeff (Finsupp.single 0 1)
  have none : ∀ p ∈ Ideal.span {MvPolynomial.X (R := K) (0 : Fin 2) ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1}, c p = 0 := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hp
    have e : a * MvPolynomial.X 0 ^ 2 + b * (MvPolynomial.X 0 * MvPolynomial.X 1) =
        (a * MvPolynomial.X 0 + b * MvPolynomial.X 1) * MvPolynomial.X 0 := by ring
    simp only [c, e]
    rw [show (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) = 0 + Finsupp.single 0 1 by simp,
      MvPolynomial.coeff_mul_X]
    simp [← MvPolynomial.constantCoeff_eq]
  have := none _ mem
  simp only [c] at this
  rw [show (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) = 0 + Finsupp.single 0 1 by simp,
    MvPolynomial.coeff_mul_X] at this
  exact this

lemma x_sq : x K * x K = 0 := by
  rw [x, ← map_mul, toRing_eq_zero]
  exact ⟨1, by simp [mem_origin], by
    rw [one_mul, ← pow_two]; exact Ideal.subset_span (by simp)⟩

lemma x_mul_y : x K * y K = 0 := by
  rw [x, y, ← map_mul, toRing_eq_zero]
  exact ⟨1, by simp [mem_origin], by rw [one_mul]; exact Ideal.subset_span (by simp)⟩

instance : Nontrivial (Thick K) := ⟨⟨x K, 0, x_ne K⟩⟩
instance : IsLocalRing (Thick K) :=
  .of_surjective' (proj K) (proj_surjective K)
instance : IsNoetherianRing (Thick K) := by
  have : IsNoetherianRing (S K) :=
    IsLocalization.isNoetherianRing (origin K).primeCompl _ inferInstance
  exact isNoetherianRing_of_surjective _ _ (proj K) (proj_surjective K)

/-- The maximal ideal of `R` is `(x, y)`. -/
lemma maximal_eq : maximalIdeal (Thick K) = Ideal.span {x K, y K} := by
  have img : (origin K).map (toRing K) = Ideal.span {x K, y K} := by
    change (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}).map (toRing K) = _
    rw [Ideal.map_span, Set.image_pair]; rfl
  apply le_antisymm
  · intro a ha
    obtain ⟨p, s, -, unit, e⟩ := fraction K a
    have hp : p ∈ origin K := by
      by_contra no
      have : IsUnit (toRing K p) :=
        (IsLocalization.map_units (S K) (⟨p, no⟩ : (origin K).primeCompl)).map (proj K)
      rw [← e] at this
      exact (mem_maximalIdeal a).mp ha (isUnit_of_mul_isUnit_left this)
    rw [← img]
    exact (Ideal.mul_unit_mem_iff_mem _ unit).mp (by rw [e]; exact Ideal.mem_map_of_mem _ hp)
  · rw [Ideal.span_le]
    have nil : x K ∈ maximalIdeal (Thick K) :=
      (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem 2 (by
        rw [pow_two, x_sq]; exact zero_mem _)
    have hy : y K ∈ maximalIdeal (Thick K) := by
      -- A unit `y` would give `x = 0`.
      refine (mem_maximalIdeal _).mpr fun u => x_ne K ?_
      exact (IsUnit.mul_left_eq_zero u).mp (x_mul_y K)
    rintro _ (rfl | rfl)
    · exact nil
    · exact hy

/-- `m x = 0`. -/
lemma kills_x : ∀ a ∈ maximalIdeal (Thick K), a * x K = 0 := by
  intro a ha
  rw [maximal_eq, Ideal.mem_span_pair] at ha
  obtain ⟨b, c, rfl⟩ := ha
  rw [add_mul, mul_assoc, mul_assoc, x_sq, mul_comm (y K), x_mul_y, mul_zero, mul_zero, add_zero]

/-! The quotient `R/(x)` is the localisation of `K[y]` at `(y)`. -/

/-- The ideal `(y)` of `K[y]`. -/
abbrev point : Ideal (Polynomial K) := Ideal.span {Polynomial.X}

instance : (point K).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

/-- The localisation of `K[y]` at `(y)`. -/
abbrev Line : Type u := Localization.AtPrime (point K)

/-- The map `K[x, y] → K[y]`, `x ↦ 0`. -/
def restrict : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := MvPolynomial.aeval ![0, Polynomial.X]

lemma restrict_origin : origin K = (point K).comap (restrict K : MvPolynomial (Fin 2) K →+* Polynomial K) := by
  ext p
  rw [mem_origin, Ideal.mem_comap, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  have : (Polynomial.constantCoeff.comp (restrict K : MvPolynomial (Fin 2) K →+* Polynomial K)) =
      MvPolynomial.constantCoeff := by
    ext i
    · simp
    · fin_cases i <;> simp [restrict]
  rw [← this]
  exact Iff.rfl

/-- The kernel of `x ↦ 0` is `(x)`. -/
lemma restrict_ker {p : MvPolynomial (Fin 2) K} (h : restrict K p = 0) :
    p ∈ Ideal.span {MvPolynomial.X (R := K) (0 : Fin 2)} := by
  let π := Ideal.Quotient.mkₐ K (Ideal.span {MvPolynomial.X (R := K) (0 : Fin 2)})
  have hπ : π = (Polynomial.aeval (π (MvPolynomial.X 1))).comp (restrict K) := by
    ext i
    fin_cases i
    · simp [π, restrict]
    · simp [restrict]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by
    change π p = 0
    rw [hπ, AlgHom.comp_apply, h, map_zero])

/-- The induced map `R → K[y]_(y)`. -/
def toLine : Thick K →+* Line K :=
  Ideal.Quotient.lift (relations K) (Localization.localRingHom _ _ _ (restrict_origin K)) (by
    have : relations K ≤ RingHom.ker (Localization.localRingHom _ _ _ (restrict_origin K)) := by
      rw [relations, Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ (rfl | rfl) <;>
        simp [RingHom.mem_ker, Localization.localRingHom_to_map, restrict]
    exact fun a ha => this ha)

lemma toLine_poly (p : MvPolynomial (Fin 2) K) :
    toLine K (toRing K p) = algebraMap _ (Line K) (restrict K p) :=
  Localization.localRingHom_to_map _ _ _ (restrict_origin K) p

lemma toLine_surjective : Function.Surjective (toLine K) := by
  have lift (q : Polynomial K) : ∃ p, restrict K p = q :=
    ⟨Polynomial.aeval (MvPolynomial.X 1) q, by
      have : (restrict K).comp (Polynomial.aeval (MvPolynomial.X 1)) = AlgHom.id K _ := by
        ext; simp [restrict]
      exact DFunLike.congr_fun this q⟩
  intro v
  obtain ⟨⟨q, t⟩, h⟩ := IsLocalization.surj (point K).primeCompl v
  obtain ⟨p, rfl⟩ := lift q
  obtain ⟨s, hs⟩ := lift t
  have out : s ∉ origin K := fun h => t.2 (by
    rw [restrict_origin, Ideal.mem_comap] at h
    exact hs ▸ h)
  obtain ⟨u, hu⟩ : IsUnit (toRing K s) :=
    (IsLocalization.map_units (S K) (⟨s, out⟩ : (origin K).primeCompl)).map (proj K)
  have unit := IsLocalization.map_units (Line K) t
  refine ⟨toRing K p * ↑u⁻¹, unit.mul_right_cancel ?_⟩
  rw [h, ← hs, ← toLine_poly, ← toLine_poly, ← map_mul, mul_assoc, ← hu, Units.inv_mul, mul_one]

lemma toLine_ker : RingHom.ker (toLine K) = Ideal.span {x K} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨p, s, -, unit, e⟩ := fraction K a
    have h0 : algebraMap _ (Line K) (restrict K p) = 0 := by
      rw [← toLine_poly, ← e, map_mul, RingHom.mem_ker.mp ha, zero_mul]
    have hp := restrict_ker K ((IsLocalization.to_map_eq_zero_iff (Line K)
      (point K).primeCompl_le_nonZeroDivisors).mp h0)
    refine (Ideal.mul_unit_mem_iff_mem _ unit).mp ?_
    rw [e]
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, x, toLine_poly]
    simp [restrict]

/-- `R/(x)` is the localisation of `K[y]` at `(y)`. -/
def quotientIso : (Thick K ⧸ Ideal.span {x K}) ≃+* Line K :=
  (Ideal.quotEquivOfEq (toLine_ker K).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toLine_surjective K))

instance : IsDiscreteValuationRing (Line K) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial K) (P := point K)
    (by simp [point, Polynomial.X_ne_zero]) (Line K)

lemma line_dim : ringKrullDim (Line K) = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)

lemma quotient_dim : ringKrullDim (Thick K ⧸ Ideal.span {x K}) = 1 :=
  (ringKrullDim_eq_of_ringEquiv (quotientIso K)).trans (line_dim K)

lemma prime_x : (Ideal.span {x K}).IsPrime := by
  rw [← toLine_ker]; exact RingHom.ker_isPrime _

/-- Each prime ideal contains `x`, because `x² = 0`. -/
lemma x_mem {P : Ideal (Thick K)} (pr : P.IsPrime) : x K ∈ P :=
  pr.mem_of_pow_mem 2 (by rw [pow_two, x_sq]; exact zero_mem _)

/-- So the prime ideals are `(x)` and `m`, since `R/(x)` has dimension one. -/
lemma primes {P : Ideal (Thick K)} (pr : P.IsPrime) :
    P = Ideal.span {x K} ∨ P = maximalIdeal (Thick K) := by
  have ker : RingHom.ker (toLine K) ≤ P := by
    rw [toLine_ker, Ideal.span_singleton_le_iff_mem]; exact x_mem K pr
  have pr' := Ideal.map_isPrime_of_surjective (toLine_surjective K) ker
  have back : (P.map (toLine K)).comap (toLine K) = P := by
    rw [Ideal.comap_map_of_surjective _ (toLine_surjective K), ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr ker]
  by_cases zero : P.map (toLine K) = ⊥
  · left
    rw [← back, zero, ← RingHom.ker_eq_comap_bot, toLine_ker]
  · right
    have mx := pr'.isMaximal zero
    rw [← back]
    have := Ideal.comap_isMaximal_of_surjective _ (toLine_surjective K) (K := P.map (toLine K))
    exact eq_maximalIdeal this

lemma minimal_eq : minimalPrimes (Thick K) = {Ideal.span {x K}} := by
  have least {P : Ideal (Thick K)} (pr : P.IsPrime) : Ideal.span {x K} ≤ P :=
    (Ideal.span_singleton_le_iff_mem _).mpr (x_mem K pr)
  ext P
  constructor
  · intro h
    exact le_antisymm (h.2 ⟨prime_x K, bot_le⟩ (least h.1.1)) (least h.1.1)
  · rintro rfl
    exact ⟨⟨prime_x K, bot_le⟩, fun Q hQ _ => least hQ.1⟩

lemma ring_dim : ringKrullDim (Thick K) = 1 := by
  refine le_antisymm ?_ ((quotient_dim K).symm.le.trans (ringKrullDim_quotient_le _))
  -- All prime ideals contain `x`, so chains in `R` are chains in `R/(x)`.
  rw [← quotient_dim K, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (fun q => ⟨q, (Ideal.span_singleton_le_iff_mem _).mpr (x_mem K q.2)⟩) fun _ _ h => h

/-- The annihilator of `x` is `m`. -/
lemma ann_x : ann (Thick K) (x K) = maximalIdeal (Thick K) := by
  ext a
  rw [mem_ann, smul_eq_mul]
  refine ⟨fun h => (mem_maximalIdeal a).mpr fun u => x_ne K ?_, kills_x K a⟩
  exact (IsUnit.mul_right_eq_zero u).mp h

/-- The annihilator of `y` is `(x)`. -/
lemma ann_y : ann (Thick K) (y K) = Ideal.span {x K} := by
  apply le_antisymm
  · intro a ha
    rw [mem_ann, smul_eq_mul] at ha
    have h := congrArg (toLine K) ha
    have hy : toLine K (y K) ≠ 0 := by
      rw [y, toLine_poly]
      intro h
      have := (IsLocalization.to_map_eq_zero_iff (Line K)
        (point K).primeCompl_le_nonZeroDivisors).mp h
      simp [restrict] at this
    rw [map_mul, map_zero] at h
    rw [← toLine_ker]
    exact (mul_eq_zero.mp h).resolve_right hy
  · rw [Ideal.span_singleton_le_iff_mem, mem_ann, smul_eq_mul, x_mul_y]

lemma ass_eq_pair : Ass (Thick K) (Thick K) = {Ideal.span {x K}, maximalIdeal (Thick K)} := by
  ext P
  constructor
  · exact fun h => primes K h.1
  · rintro (rfl | rfl)
    · exact ⟨prime_x K, y K, (ann_y K).symm⟩
    · exact ⟨inferInstance, x K, (ann_x K).symm⟩

lemma depth_zero : depth (Thick K) (Thick K) = 0 :=
  Depth.depth_eq_zero_iff.mpr ⟨x K, x_ne K, kills_x K⟩

/-- ring.depth.embedded: for `R = K[x,y]_(x,y)/(x², xy)` all assertions of the example. -/
theorem embedded :
    maximalIdeal (Thick K) = Ideal.span {x K, y K} ∧
    ¬ CohenMacaulay (Thick K) (Thick K) ∧
    x K ≠ 0 ∧ (∀ a ∈ maximalIdeal (Thick K), a * x K = 0) ∧
    depth (Thick K) (Thick K) = 0 ∧ maximalIdeal (Thick K) = ann (Thick K) (x K) ∧
    maximalIdeal (Thick K) ∈ Ass (Thick K) (Thick K) ∧
    (∀ P : Ideal (Thick K), P.IsPrime → x K ∈ P) ∧
    Nonempty ((Thick K ⧸ Ideal.span {x K}) ≃+* Localization.AtPrime (point K)) ∧
    IsDomain (Thick K ⧸ Ideal.span {x K}) ∧
    minimalPrimes (Thick K) = {Ideal.span {x K}} ∧
    dim (Thick K) (Thick K) = 1 ∧ ringKrullDim (Thick K) = 1 ∧
    ann (Thick K) (y K) = Ideal.span {x K} ∧
    Ass (Thick K) (Thick K) = {Ideal.span {x K}, maximalIdeal (Thick K)} ∧
    ringKrullDim (Thick K ⧸ Ideal.span {x K}) = 1 ∧
    ringKrullDim (Thick K ⧸ maximalIdeal (Thick K)) = 0 := by
  have dim1 : dim (Thick K) (Thick K) = 1 := by
    have : Module.annihilator (Thick K) (Thick K) = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
    rw [dim, this, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ring_dim]
  have := prime_x K
  refine ⟨maximal_eq K, ?_, x_ne K, kills_x K, depth_zero K, (ann_x K).symm,
    ⟨inferInstance, x K, (ann_x K).symm⟩, fun P pr => x_mem K pr, ⟨quotientIso K⟩, inferInstance,
    minimal_eq K, dim1, ring_dim K, ann_y K, ass_eq_pair K, quotient_dim K, ?_⟩
  · rw [CohenMacaulay, depth_zero, dim1]
    simp
  · let := Ideal.Quotient.field (maximalIdeal (Thick K))
    exact ringKrullDim_eq_zero_of_field _

end

end Arche.Lessons.Depth.Embedded
