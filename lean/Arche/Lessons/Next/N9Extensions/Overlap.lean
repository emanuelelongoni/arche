import Arche.Lessons.Next.N9Extensions.SixLeft
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! `x.mod.glue.overlap.solution`: common multiples and products. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Overlap

open Function TensorProduct MvPolynomial
open Arche.Lessons.Homological.SharedA
open Common (Modulo)

universe u v v' w

/-! ### Step 1 -/

/-- Step 1: the hours that are lost on the two clocks, and the common multiples behind them. -/
theorem clocks :
    (∀ h : ℕ, 15 ∣ 10 * h ↔ 3 ∣ h) ∧ (∀ h : ℕ, 10 ∣ 15 * h ↔ 2 ∣ h) ∧
    (Finset.range 15).filter (fun h => 15 ∣ 10 * h) = {0, 3, 6, 9, 12} ∧
    (Finset.range 10).filter (fun h => 10 ∣ 15 * h) = {0, 2, 4, 6, 8} ∧
    ({0, 3, 6, 9, 12} : Finset ℕ).image (10 * ·) = {0, 30, 60, 90, 120} ∧
    ({0, 2, 4, 6, 8} : Finset ℕ).image (15 * ·) = {0, 30, 60, 90, 120} ∧
    (Finset.range 150).filter (fun z => 10 ∣ z ∧ 15 ∣ z) = {0, 30, 60, 90, 120} :=
  ⟨fun h => by omega, fun h => by omega, by decide, by decide, by decide, by decide,
    by decide +kernel⟩

/-! ### Step 2 -/

section Polynomials

variable {K : Type u} [Field K]

/-- The ring `K[x,y]`. -/
abbrev Poly (K : Type u) [Field K] := MvPolynomial (Fin 2) K

/-- The ideal `(x,y)`. -/
abbrev origin (K : Type u) [Field K] : Ideal (Poly K) := Ideal.span {X 0, X 1}

/-- A polynomial that `x` and `y` divide is divisible by `xy`. -/
theorem axes : (Ideal.span {X 0} ⊓ Ideal.span {X 1} : Ideal (Poly K)) =
    Ideal.span {X 0} * Ideal.span {X 1} := by
  refine le_antisymm (fun f hf => ?_) Ideal.mul_le_inf
  obtain ⟨⟨a, rfl⟩, hy⟩ := And.imp Ideal.mem_span_singleton.mp Ideal.mem_span_singleton.mp hf
  have ndvd : ¬ (X 1 : Poly K) ∣ X 0 := by
    rw [X_dvd_X]
    simp
  obtain ⟨b, rfl⟩ := ((prime_X (R := K) (1 : Fin 2)).dvd_or_dvd hy).resolve_left ndvd
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
  exact ⟨b, by ring⟩

theorem origin_eq : origin K = idealOfVars (Fin 2) K := by
  rw [idealOfVars]
  congr 1
  ext f
  simp [Fin.exists_fin_two, eq_comm]

/-- The two coefficients of the linear part, as a map on `(x,y)`. -/
def linear : (origin K).restrictScalars K →ₗ[K] (Fin 2 → K) :=
  (LinearMap.pi fun i => MvPolynomial.lcoeff K (Finsupp.single i 1)) ∘ₗ Submodule.subtype _

theorem linear_apply (f : (origin K).restrictScalars K) (i : Fin 2) :
    linear f i = coeff (Finsupp.single i 1) (f : Poly K) := rfl

/-- An element of `(x,y)` without linear part lies in the square, and conversely. -/
theorem linear_eq_zero (f : (origin K).restrictScalars K) :
    linear f = 0 ↔ (f : Poly K) ∈ origin K * origin K := by
  have mem : (f : Poly K) ∈ origin K := f.2
  rw [origin_eq] at mem ⊢
  rw [← pow_one (idealOfVars (Fin 2) K), mem_pow_idealOfVars_iff'] at mem
  rw [← pow_two, mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    by_cases h0 : d 0 = 0 ∧ d 1 = 0
    · exact mem d (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega)
    · have (i : Fin 2) (hi : d i = 1) (hj : ∀ j, j ≠ i → d j = 0) : d = Finsupp.single i 1 := by
        ext j
        by_cases e : j = i
        · rw [e, hi, Finsupp.single_eq_same]
        · rw [hj j e, Finsupp.single_eq_of_ne e]
      obtain h1 | h1 : (d 0 = 1 ∧ d 1 = 0) ∨ (d 1 = 1 ∧ d 0 = 0) := by omega
      · rw [this 0 h1.1 (fun j hj => by fin_cases j <;> simp_all)]
        exact congrFun h 0
      · rw [this 1 h1.1 (fun j hj => by fin_cases j <;> simp_all)]
        exact congrFun h 1
  · intro h
    funext i
    exact h _ (by simp)

theorem X_mem (i : Fin 2) : (X i : Poly K) ∈ origin K := by
  fin_cases i
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

theorem linear_X (i : Fin 2) : linear (K := K) ⟨X i, X_mem i⟩ = Pi.single i 1 := by
  funext j
  rw [linear_apply, coeff_X']
  simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

/-- The class of `x` or of `y` in `I/I²`, for `I = (x,y)`. -/
def var (K : Type u) [Field K] (i : Fin 2) : Modulo (origin K ⊓ origin K) (origin K * origin K) :=
  Submodule.Quotient.mk ⟨X i, X_mem i, X_mem i⟩

/-- `I/I²` is a plane over `K`, and the classes of `x` and `y` go to the unit vectors. -/
theorem plane : ∃ e : Modulo (origin K ⊓ origin K) (origin K * origin K) ≃ₗ[K] (Fin 2 → K),
    ∀ i, e (var K i) = Pi.single i 1 := by
  let S : Submodule (Poly K) (Poly K) := origin K ⊓ origin K
  let N : Submodule (Poly K) S := Submodule.comap S.subtype (origin K * origin K)
  let ψ : S →ₗ[K] (Fin 2 → K) :=
    linear ∘ₗ (LinearMap.restrictScalars K (Submodule.inclusion (inf_le_left : S ≤ origin K)))
  have ker : ψ.ker = N.restrictScalars K := by
    ext f
    exact linear_eq_zero (Submodule.inclusion (inf_le_left : S ≤ origin K) f)
  have unit (i) : ψ ⟨X i, X_mem i, X_mem i⟩ = Pi.single i 1 := linear_X i
  have sur : Surjective ψ := by
    intro c
    refine ⟨∑ i, c i • ⟨X i, X_mem i, X_mem i⟩, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, unit]
    funext j
    simp [Pi.single_apply]
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv K N).symm.trans
    ((Submodule.quotEquivOfEq _ _ ker.symm).trans (ψ.quotKerEquivOfSurjective sur)), unit⟩

/-- Step 2 for `I = J = (x,y)`: `Tor_1(R/I,R/I) ≅ I/I²`, and the classes of `x` and `y` form a basis
over `K`. -/
theorem square_of_origin (P : Resolution (Poly K) (Poly K ⧸ origin K)) :
    ∃ (E : Tor (Poly K ⧸ origin K) P 1 ≃ₗ[Poly K]
        Modulo (origin K ⊓ origin K) (origin K * origin K))
      (b : Module.Basis (Fin 2) K (RestrictScalars K (Poly K) (Tor (Poly K ⧸ origin K) P 1))),
      ∀ i, E (RestrictScalars.addEquiv K (Poly K) _ (b i)) = var K i := by
  obtain ⟨E⟩ := Common.step3 (origin K) (origin K) P
  obtain ⟨e, he⟩ := plane (K := K)
  let E' : RestrictScalars K (Poly K) (Tor (Poly K ⧸ origin K) P 1) ≃ₗ[K]
      Modulo (origin K ⊓ origin K) (origin K * origin K) :=
    { (RestrictScalars.addEquiv K (Poly K) _).trans E.toAddEquiv with
      map_smul' := fun c t => by
        change E (RestrictScalars.addEquiv K (Poly K) _ (c • t)) = c • E _
        rw [RestrictScalars.addEquiv_map_smul, map_smul, algebraMap_smul]
        rfl }
  refine ⟨E, Module.Basis.ofEquivFun (E'.trans e), fun i => ?_⟩
  change E' (Module.Basis.ofEquivFun (E'.trans e) i) = _
  rw [Module.Basis.coe_ofEquivFun]
  apply e.injective
  rw [he]
  exact (E'.trans e).apply_symm_apply _

end Polynomials

/-! ### Step 3 -/

/-- Both `I` and `J` kill `(I ∩ J)/IJ`. So `I + J = R` kills it, and it is `0`. -/
theorem coprime {R : Type u} [CommRing R] {I J : Ideal R} (h : I ⊔ J = ⊤) :
    Subsingleton (Modulo (I ⊓ J) (I * J)) := by
  have killI (a : R) (ha : a ∈ I) (z : Modulo (I ⊓ J) (I * J)) : a • z = 0 := by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_mul ha hx.2)
  have killJ (b : R) (hb : b ∈ J) (z : Modulo (I ⊓ J) (I * J)) : b • z = 0 := by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_mul_rev hx.1 hb)
  obtain ⟨a, ha, b, hb, ab⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ J)
  have zero (z : Modulo (I ⊓ J) (I * J)) : z = 0 := by
    rw [← one_smul R z, ← ab, add_smul, killI a ha, killJ b hb, add_zero]
  exact ⟨fun y z => (zero y).trans (zero z).symm⟩

/-- `S` modulo `T` is `0` only if `S ⊆ T`. -/
theorem le_of_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {S T : Submodule R V}
    (h : Subsingleton (Modulo S T)) : S ≤ T := fun x hx =>
  (Submodule.Quotient.mk_eq_zero (T.comap S.subtype) (x := ⟨x, hx⟩)).mp (Subsingleton.elim _ _)

/-- Step 3: `Tor_1(R/I,R/J) = 0`, and therefore `I ∩ J = IJ`. -/
theorem step3 {R : Type u} [CommRing R] {I J : Ideal R} (h : I ⊔ J = ⊤) :
    (∀ P : Resolution.{u, u, w} R (R ⧸ I), Subsingleton (Tor (R ⧸ J) P 1)) ∧ I ⊓ J = I * J := by
  have := coprime h
  refine ⟨fun P => ?_, le_antisymm (le_of_zero this) Ideal.mul_le_inf⟩
  obtain ⟨E⟩ := Common.step3 I J P
  exact E.toEquiv.subsingleton

/-! ### Step 4 -/

/-- Step 4: `Tor_1(M,C) ≅ Tor_1(C,M) = 0`, and the six terms are exact. -/
theorem step4 {R : Type u} [CommRing R] {A B : Type*} {C : Type v'} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Flat R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : Injective f) (fg : Exact f g) (hg : Surjective g)
    (M : Type v) [AddCommGroup M] [Module R M] : Injective (f.lTensor M) := by
  let PM := Common.resolve.{u, v} (R := R) M
  let PC := Common.resolve.{u, v'} (R := R) C
  obtain ⟨E⟩ := Common.symmetry PM PC
  have := SixLeft.zero_of_flat PC M
  have : Subsingleton (Tor C PM 1) := E.toEquiv.subsingleton
  obtain ⟨δ, -, -, ex, -⟩ := SixLeft.step1 hf fg hg PM
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨z, rfl⟩ := (ex x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

/-- `x.mod.glue.overlap.solution`, parts (a) to (d). `Tor` is computed by an arbitrary projective
resolution. -/
theorem overlap :
    -- (a) the hours `h` with `10h = 0` on the clock with 15 hours, those with `15h = 0` on the
    -- clock with 10 hours, and the common multiples below 150 behind them
    ((∀ h : ℕ, 15 ∣ 10 * h ↔ 3 ∣ h) ∧ (∀ h : ℕ, 10 ∣ 15 * h ↔ 2 ∣ h) ∧
      (Finset.range 15).filter (fun h => 15 ∣ 10 * h) = {0, 3, 6, 9, 12} ∧
      (Finset.range 10).filter (fun h => 10 ∣ 15 * h) = {0, 2, 4, 6, 8} ∧
      ({0, 3, 6, 9, 12} : Finset ℕ).image (10 * ·) = {0, 30, 60, 90, 120} ∧
      ({0, 2, 4, 6, 8} : Finset ℕ).image (15 * ·) = {0, 30, 60, 90, 120} ∧
      (Finset.range 150).filter (fun z => 10 ∣ z ∧ 15 ∣ z) = {0, 30, 60, 90, 120}) ∧
    -- (b) the two axes, and the origin
    (∀ (K : Type u) [Field K],
      (Ideal.span {X 0} ⊓ Ideal.span {X 1} : Ideal (Poly K)) = Ideal.span {X 0 * X 1} ∧
      (∀ P : Resolution.{u, u, w} (Poly K) (Poly K ⧸ Ideal.span {(X 0 : Poly K)}),
        Subsingleton (Tor (Poly K ⧸ Ideal.span {(X 1 : Poly K)}) P 1)) ∧
      ∀ P : Resolution.{u, u, w} (Poly K) (Poly K ⧸ origin K),
        Module.finrank K (RestrictScalars K (Poly K) (Tor (Poly K ⧸ origin K) P 1)) = 2 ∧
        ∃ (E : Tor (Poly K ⧸ origin K) P 1 ≃ₗ[Poly K]
            Modulo (origin K ⊓ origin K) (origin K * origin K))
          (b : Module.Basis (Fin 2) K
            (RestrictScalars K (Poly K) (Tor (Poly K ⧸ origin K) P 1))),
          ∀ i, E (RestrictScalars.addEquiv K (Poly K) _ (b i)) = var K i) ∧
    -- (c) ideals with `I + J = R`
    (∀ (R : Type u) [CommRing R] (I J : Ideal R), I ⊔ J = ⊤ →
      (∀ P : Resolution.{u, u, w} R (R ⧸ I), Subsingleton (Tor (R ⧸ J) P 1)) ∧ I ⊓ J = I * J) ∧
    -- (d) a flat quotient
    (∀ (R : Type u) [CommRing R] (A B C : Type v') [AddCommGroup A] [Module R A] [AddCommGroup B]
      [Module R B] [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Injective f → Exact f g → Surjective g → Module.Flat R C →
      ∀ (M : Type v) [AddCommGroup M] [Module R M], Injective (f.lTensor M)) := by
  refine ⟨clocks, fun K _ => ⟨?_, fun P => ?_, fun P => ?_⟩, fun R _ I J h => step3 h,
    fun R _ A B C _ _ _ _ _ _ f g hf fg hg _ M _ _ => step4 hf fg hg M⟩
  · rw [axes, Ideal.span_singleton_mul_span_singleton]
  · obtain ⟨E⟩ := Common.step3 (Ideal.span {(X 0 : Poly K)}) (Ideal.span {X 1}) P
    have zero (z : Modulo (Ideal.span {(X 0 : Poly K)} ⊓ Ideal.span {X 1})
        (Ideal.span {X 0} * Ideal.span {X 1})) : z = 0 := by
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).mpr (axes.le hx)
    have : Subsingleton (Modulo (Ideal.span {(X 0 : Poly K)} ⊓ Ideal.span {X 1})
      (Ideal.span {X 0} * Ideal.span {X 1})) := ⟨fun y z => (zero y).trans (zero z).symm⟩
    exact E.toEquiv.subsingleton
  · obtain ⟨E, b, h⟩ := square_of_origin P
    exact ⟨(Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2), E, b, h⟩

end Arche.Lessons.Next.N9Extensions.Overlap
