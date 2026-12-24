import Arche.Lessons.PlaneCurves.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Steps 1 and 2 of geo.plane-curves.local.proof: for `f`, `g` without a common factor the ring
`k[x,y]/(f,g)` has finite dimension, and it is the product of the local rings at the common zeros.
-/

namespace Arche.Lessons.PlaneCurves.Decompose
open MvPolynomial Basic
open scoped nonZeroDivisors
noncomputable section

/-! ### Step 1: finite dimension -/

section elimination
variable {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
open Polynomial IsLocalization

/-- Gauss's lemma: without a common factor over `D` there is none over the field of fractions. -/
lemma gauss (f g : D[X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    IsCoprime (f.map (algebraMap D (FractionRing D))) (g.map (algebraMap D (FractionRing D))) := by
  let : NormalizedGCDMonoid D := Classical.arbitrary _
  apply isRelPrime_iff_isCoprime.mp
  intro h hf hg
  have hn := ne_zero_of_dvd_ne_zero ((Polynomial.map_ne_zero_iff
    (IsFractionRing.injective D (FractionRing D))).mpr nf) hf
  let p := integerNormalization D⁰ h
  obtain ⟨b, hb, e⟩ := integerNormalization_spec D⁰ h
  have div : p.primPart.map (algebraMap D (FractionRing D)) ∣ h := by
    have d := Polynomial.map_dvd (algebraMap D (FractionRing D)) p.primPart_dvd
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at e
    change _ ∣ (integerNormalization D⁰ h).map _ at d
    rw [e] at d
    have u : IsUnit (Polynomial.C (algebraMap D (FractionRing D) b)) := (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb))).map Polynomial.C
    exact (u.dvd_mul_left).mp d
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := D) hn
  exact cop (p.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (div.trans hf))
    (p.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (div.trans hg))

/-- Clearing denominators in `u f + v g = 1` over the field of fractions. -/
lemma clear (f g : D[X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    ∃ r : D, r ≠ 0 ∧ ∃ u v : D[X], u * f + v * g = Polynomial.C r := by
  obtain ⟨u, v, e⟩ := gauss f g nf cop
  obtain ⟨a, ha, ua⟩ := integerNormalization_spec D⁰ u
  obtain ⟨b, hb, vb⟩ := integerNormalization_spec D⁰ v
  refine ⟨a * b, mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb),
    Polynomial.C b * integerNormalization D⁰ u, Polynomial.C a * integerNormalization D⁰ v, ?_⟩
  apply Polynomial.map_injective (algebraMap D (FractionRing D)) (IsFractionRing.injective _ _)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ua vb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ua, vb, map_mul]
  linear_combination Polynomial.C (algebraMap D (FractionRing D) a) * Polynomial.C (algebraMap D (FractionRing D) b) * e
end elimination

variable {k : Type*} [Field k]

lemma relPrime_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {f g : A}
    (cop : IsRelPrime f g) : IsRelPrime (e f) (e g) := by
  intro h hf hg
  have a := map_dvd e.symm hf
  have b := map_dvd e.symm hg
  rw [RingEquiv.symm_apply_apply] at a b
  simpa using (cop a b).map e

lemma elim_one {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g) :
    ∃ r : Polynomial k, r ≠ 0 ∧ Polynomial.aeval (X 1 : Aff k) r ∈ Ideal.span {f, g} := by
  let e := (finSuccEquiv k 1)
  obtain ⟨r, nr, u, v, h⟩ := clear (e f) (e g) (by simpa using nf)
    (relPrime_equiv e.toRingEquiv cop)
  let i := (uniqueAlgEquiv k (Fin 1))
  refine ⟨i r, by simpa using nr, Ideal.mem_span_pair.mpr ⟨e.symm u, e.symm v, ?_⟩⟩
  apply e.injective
  rw [map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, h]
  have : (Polynomial.CAlgHom (R := k) (A := MvPolynomial (Fin 1) k)) =
      ((e : Aff k →ₐ[k] _).comp (Polynomial.aeval (X 1 : Aff k))).comp
        (i : MvPolynomial (Fin 1) k →ₐ[k] _) := by
    ext1 j
    have hj : (X 1 : Aff k) = X (Fin.succ j) := by rw [Subsingleton.elim j 0]; rfl
    simp [i, uniqueAlgEquiv_apply, hj, e, finSuccEquiv_X_succ]
  exact DFunLike.congr_fun this r

/-- A nonzero polynomial in one variable that lies in `(f, g)`. -/
theorem elim {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g) (i : Fin 2) :
    ∃ r : Polynomial k, r ≠ 0 ∧ Polynomial.aeval (X i : Aff k) r ∈ Ideal.span {f, g} := by
  fin_cases i
  · let s := renameEquiv k (Equiv.swap (0 : Fin 2) 1)
    obtain ⟨r, nr, h⟩ := elim_one (f := s f) (g := s g) (by simpa using nf)
      (relPrime_equiv s.toRingEquiv cop)
    refine ⟨r, nr, ?_⟩
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp h
    refine Ideal.mem_span_pair.mpr ⟨s.symm u, s.symm v, ?_⟩
    apply s.injective
    rw [map_add, map_mul, map_mul, s.apply_symm_apply, s.apply_symm_apply, e]
    refine Eq.trans ?_ (Polynomial.aeval_algHom_apply (s : Aff k →ₐ[k] Aff k) _ r)
    simp [s]
  · exact elim_one nf cop

/-- The ring `k[x, y]/(f, g)`. -/
abbrev Glob (f g : Aff k) := Aff k ⧸ Ideal.span {f, g}

/-- Step 1. -/
theorem finite_glob {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g) :
    Module.Finite k (Glob f g) := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span {f, g})
  have int (i : Fin 2) : IsIntegral k (q (X i)) := by
    obtain ⟨r, nr, h⟩ := elim nf cop i
    apply IsAlgebraic.isIntegral
    refine ⟨r, nr, ?_⟩
    rw [Polynomial.aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have fin := Algebra.finite_adjoin_of_finite_of_isIntegral (R := k)
    (Set.finite_range fun i => q (X i)) (by rintro _ ⟨i, rfl⟩; exact int i)
  have top : Algebra.adjoin k (Set.range fun i => q (X i)) = ⊤ := by
    have := congrArg (Subalgebra.map q) (adjoin_range_X (R := k) (σ := Fin 2))
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
      (AlgHom.range_eq_top q).mpr (Ideal.Quotient.mkₐ_surjective _ _)] at this
    exact this
  rw [top] at fin
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := k) (A := Glob f g)).toLinearEquiv

/-- The common zeros. -/
def Zeros (f g : Aff k) : Set (Fin 2 → k) := {a | eval a f = 0 ∧ eval a g = 0}

lemma eval_of_mem {f g h : Aff k} (hh : h ∈ Ideal.span {f, g}) {a : Fin 2 → k}
    (ha : a ∈ Zeros f g) : eval a h = 0 := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hh
  simp [ha.1, ha.2]

theorem zeros_finite {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g) : (Zeros f g).Finite := by
  classical
  choose r nr hr using elim nf cop
  refine (Set.Finite.pi' fun i => (r i).roots.toFinset.finite_toSet).subset fun a ha i => ?_
  simp only [SetLike.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (nr i),
    Polynomial.IsRoot.def]
  have := eval_of_mem (hr i) ha
  rw [← aeval_eq_eval', ← Polynomial.aeval_algHom_apply, aeval_X] at this
  simpa using this

/-! ### Step 2: the points -/

lemma maximal_classify [IsAlgClosed k] {I : Ideal (Aff k)} (hI : I.IsMaximal) :
    ∃ a, I = ptIdeal a := by
  obtain ⟨a, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hI
  exact ⟨a, by ext f; simp [aeval_eq_eval']⟩

/-- Some power of the product of the maximal ideals of the common zeros lies in `(f, g)`. -/
lemma exists_pow_le [IsAlgClosed k] {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g)
    (Z : Finset (Fin 2 → k)) (hZ : ↑Z = Zeros f g) :
    ∃ N, ∏ a ∈ Z, ptIdeal a ^ N ≤ Ideal.span {f, g} := by
  have := finite_glob nf cop
  have : IsArtinianRing (Glob f g) := IsArtinianRing.of_finite k _
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (Glob f g)
  refine ⟨N, ?_⟩
  rw [Finset.prod_pow]
  let q := Ideal.Quotient.mk (Ideal.span {f, g})
  have h1 : (∏ a ∈ Z, ptIdeal a).map q ≤ Ring.jacobson (Glob f g) := by
    refine Ideal.map_le_iff_le_comap.mpr fun p hp => ?_
    rw [Ideal.mem_comap, ← Ideal.jacobson_bot, Ideal.jacobson, Submodule.mem_sInf]
    rintro J ⟨_, hJ⟩
    have := Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective (K := J)
    obtain ⟨a, ha⟩ := maximal_classify this
    have hf (h : Aff k) (hh : h ∈ Ideal.span {f, g}) : eval a h = 0 := by
      rw [← mem_ptIdeal, ← ha, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hh]
      exact J.zero_mem
    have haZ : a ∈ Z := by
      rw [← Finset.mem_coe, hZ]
      exact ⟨hf f (Ideal.subset_span (by simp)), hf g (Ideal.subset_span (by simp))⟩
    have : p ∈ ptIdeal a := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ haZ) hp
    rwa [← ha] at this
  have h2 := (Ideal.pow_right_mono h1 N).trans (le_of_eq hN)
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap] at h2
  exact h2.trans fun p hp => Ideal.Quotient.eq_zero_iff_mem.mp hp

lemma ptIdeal_injective : Function.Injective (ptIdeal (k := k)) := fun a b h => by
  ext i
  have : (X i - C (a i) : Aff k) ∈ ptIdeal b := h ▸ (by simp)
  have := mem_ptIdeal.mp this
  simp only [map_sub, eval_X, eval_C] at this
  exact (sub_eq_zero.mp this).symm

lemma ptIdeal_pow_coprime {a b : Fin 2 → k} (h : a ≠ b) (N : ℕ) :
    IsCoprime (ptIdeal a ^ N) (ptIdeal b ^ N) :=
  (Ideal.isCoprime_of_isMaximal (ptIdeal_injective.ne h)).pow

/-- Outside of `m_a` everything is invertible modulo a power of `m_a`. -/
lemma exists_inverse {a : Fin 2 → k} {s : Aff k} (hs : eval a s ≠ 0) (N : ℕ) :
    ∃ t, t * s - 1 ∈ ptIdeal a ^ N := by
  have hc : IsCoprime (Ideal.span {s}) (ptIdeal a) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have := (ptIdeal_isMaximal a).eq_of_le h le_sup_right
    exact hs (mem_ptIdeal.mp (this ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self s)))
  obtain ⟨i, hi, j, hj, e⟩ := Ideal.isCoprime_iff_exists.mp (hc.pow_right (n := N))
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  exact ⟨t, by rw [← e]; simpa using hj⟩

/-- A power of `m_a` lies in `(f, g)` inside of the local ring at `a`. -/
lemma pow_le_local {f g : Aff k} {Z : Finset (Fin 2 → k)} {N : ℕ}
    (hN : ∏ a ∈ Z, ptIdeal a ^ N ≤ Ideal.span {f, g}) {a : Fin 2 → k} (ha : a ∈ Z) :
    ∀ p ∈ ptIdeal a ^ N, toLoc a p ∈ locIdeal f g a := by
  classical
  intro p hp
  have : ¬ ∏ b ∈ Z.erase a, ptIdeal b ^ N ≤ ptIdeal a := by
    rw [(ptIdeal_isPrime a).prod_le]
    rintro ⟨b, hb, h⟩
    have := (ptIdeal_isMaximal b).eq_of_le (ptIdeal_isPrime a).ne_top
      ((ptIdeal_isPrime a).le_of_pow_le h)
    exact (Finset.ne_of_mem_erase hb) (ptIdeal_injective this)
  obtain ⟨s, hs, hsa⟩ := Set.not_subset.mp this
  rw [locIdeal_eq_map, toLoc_mem_map]
  refine ⟨s, hsa, hN ?_⟩
  rw [← Finset.mul_prod_erase _ _ ha, mul_comm s]
  exact Ideal.mul_mem_mul hp hs

/-- The natural map to the product of the local rings. -/
def toLocals (f g : Aff k) : Glob f g →ₐ[k] ∀ a : Zeros f g, Loc a.1 ⧸ locIdeal f g a.1 :=
  Ideal.Quotient.liftₐ _ (AlgHom.pi fun a : Zeros f g =>
      (Ideal.Quotient.mkₐ k (locIdeal f g a.1)).comp (IsScalarTower.toAlgHom k (Aff k) (Loc a.1)))
    fun p hp => by
      ext a
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      rw [locIdeal_eq_map]
      exact Ideal.mem_map_of_mem _ hp

lemma toLocals_mk (f g p : Aff k) (a : Zeros f g) :
    toLocals f g (Ideal.Quotient.mk _ p) a = Ideal.Quotient.mk _ (toLoc a.1 p) := rfl

lemma prod_sup_le {ι R : Type*} [CommRing R] (I : Ideal R) (K : ι → Ideal R) (s : Finset ι) :
    ∏ i ∈ s, (I ⊔ K i) ≤ I ⊔ ∏ i ∈ s, K i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup (K i)]
    exact sup_le (le_sup_of_le_left Ideal.mul_le_left)
      (sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right)

/-- Part (e), by the Chinese remainder theorem. -/
theorem toLocals_bijective [IsAlgClosed k] {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g) :
    Function.Bijective (toLocals f g) := by
  classical
  let Z := (zeros_finite nf cop).toFinset
  have hZ : (Z : Set (Fin 2 → k)) = Zeros f g := by simp [Z]
  obtain ⟨N, hN⟩ := exists_pow_le nf cop Z hZ
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h1 : ∀ a ∈ Z, p ∈ Ideal.span {f, g} ⊔ ptIdeal a ^ N := by
      intro a ha
      have ha' : a ∈ Zeros f g := hZ ▸ Finset.mem_coe.mpr ha
      have h := congrFun hx ⟨a, ha'⟩
      rw [toLocals_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, locIdeal_eq_map,
        toLoc_mem_map] at h
      obtain ⟨s, hs, h⟩ := h
      obtain ⟨t, ht⟩ := exists_inverse hs N
      have : p = t * (s * p) - (t * s - 1) * p := by ring
      rw [this]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ h))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ ht))
    have h2 : p ∈ ∏ a ∈ Z, (Ideal.span {f, g} ⊔ ptIdeal a ^ N) := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
      · simpa [Submodule.mem_iInf] using h1
      · intro a _ b _ hab
        have := Ideal.isCoprime_iff_sup_eq.mp (ptIdeal_pow_coprime hab N)
        refine Ideal.isCoprime_iff_sup_eq.mpr (top_le_iff.mp ?_)
        rw [← this]
        exact sup_le_sup le_sup_right le_sup_right
    exact (prod_sup_le _ _ _).trans (sup_le le_rfl hN) h2
  · intro y
    have hy (a : Zeros f g) : ∃ u v t : Aff k, t * v - 1 ∈ ptIdeal a.1 ^ N ∧
        ∃ w, y a = Ideal.Quotient.mk _ w ∧ w * toLoc a.1 v = toLoc a.1 u := by
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (y a)
      obtain ⟨u, s, rfl⟩ := IsLocalization.exists_mk'_eq (ptIdeal a.1).primeCompl w
      obtain ⟨t, ht⟩ := exists_inverse (a := a.1) (s := s) s.2 N
      exact ⟨u, s, t, ht, _, hw.symm, IsLocalization.mk'_spec _ _ _⟩
    choose u v t ht w hw hu using hy
    have : Finite (Zeros f g) := zeros_finite nf cop
    obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal
      (I := fun a : Zeros f g => ptIdeal a.1 ^ N)
      (fun a b hab => ptIdeal_pow_coprime (Subtype.coe_injective.ne hab) N) (fun a => u a * t a)
    refine ⟨Ideal.Quotient.mk _ p, funext fun a => ?_⟩
    rw [toLocals_mk, hw, Ideal.Quotient.eq]
    have key := pow_le_local hN (a := a.1) (by rw [← Finset.mem_coe, hZ]; exact a.2)
    have h1 := key _ (hp a)
    have h2 := key _ (ht a)
    have : toLoc a.1 p - w a = toLoc a.1 (p - u a * t a) + w a * toLoc a.1 (t a * v a - 1) := by
      simp only [map_sub, map_mul, map_one, ← hu a]; ring
    rw [this]
    exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ h2)

lemma length_of_bijective {V ι : Type*} [Fintype ι] {W : ι → Type*} [AddCommGroup V]
    [∀ i, AddCommGroup (W i)] [Module k V] [∀ i, Module k (W i)] (e : ∀ i, V →ₗ[k] W i)
    (h : Function.Bijective fun x i => e i x) : Module.length k V = ∑ i, Module.length k (W i) := by
  rw [← Module.length_pi_of_fintype]
  exact (LinearEquiv.ofBijective (LinearMap.pi e) h).length_eq

/-- The dimension of `k[x,y]/(f,g)` is the sum of the intersection numbers. -/
theorem sum_interNum [IsAlgClosed k] {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g)
    [Fintype (Zeros f g)] :
    ∑ a : Zeros f g, interNum f g a.1 = Module.finrank k (Glob f g) := by
  have := finite_glob nf cop
  rw [← Module.length_eq_finrank]
  simp only [interNum_eq_length]
  exact (length_of_bijective (fun a : Zeros f g =>
    ((Pi.evalAlgHom k _ a).comp (toLocals f g)).toLinearMap) (toLocals_bijective nf cop)).symm

end
end Arche.Lessons.PlaneCurves.Decompose
