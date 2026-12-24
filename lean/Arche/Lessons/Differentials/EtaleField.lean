import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic
import Arche.Lessons.Rings.SeveralRemainders
import Arche.Lessons.Differentials.Etale
import Arche.Lessons.Differentials.Separable

/-!
# Adjoin a simple root: algebras over a field

Step 3 of `ring.differentials.etale.proof`, and the certificate for all three parts.
-/

namespace Arche.Lessons.Differentials.EtaleField

open Arche.Lessons.Differentials Etale Polynomial UniqueFactorizationMonoid
open scoped Polynomial.Bivariate KaehlerDifferential

universe u v w

variable {K : Type u} [Field K] {f g : K[X]}

/-- A quotient of a formally unramified algebra is formally unramified. -/
theorem unramified_of_surjective {B B' : Type*} [CommRing B] [CommRing B'] [Algebra K B]
    [Algebra K B'] (p : B →ₐ[K] B') (hp : Function.Surjective p)
    (h : Unramified'.{_, _, w} K B) : Unramified'.{_, _, w} K B' := by
  intro C _ _ N hN φ ψ₁ ψ₂ h₁ h₂
  have := h C N hN (φ.comp p) (ψ₁.comp p) (ψ₂.comp p) (fun b => h₁ (p b)) (fun b => h₂ (p b))
  ext b'
  obtain ⟨b, rfl⟩ := hp b'
  exact AlgHom.congr_fun this b

/-- If `q` divides `f` and not `g`, then `q` does not divide `f'`. -/
theorem not_dvd_derivative (hf' : IsUnit (aeval (root f g) (derivative f))) {q : K[X]}
    (hq : Irreducible q) (hqf : q ∣ f) (hqg : ¬ q ∣ g) : ¬ q ∣ derivative f := by
  have := Fact.mk hq
  obtain ⟨φ, hφ⟩ := exists_hom (f := f) (g := g) (AdjoinRoot.root q)
    (by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.2 hqf)
    (by rw [AdjoinRoot.aeval_eq]; exact isUnit_iff_ne_zero.2 (mt AdjoinRoot.mk_eq_zero.1 hqg))
  have h := hf'.map φ
  rw [← aeval_algHom_apply, hφ, AdjoinRoot.aeval_eq] at h
  exact fun hd => h.ne_zero (AdjoinRoot.mk_eq_zero.2 hd)

/-- If `e ≥ 2`, then `q` would divide `f'`. So `e = 1`. -/
theorem not_sq_dvd (hf' : IsUnit (aeval (root f g) (derivative f))) {q : K[X]}
    (hq : Irreducible q) (hqf : q ∣ f) (hqg : ¬ q ∣ g) : ¬ q ^ 2 ∣ f := by
  rintro ⟨h, hh⟩
  apply not_dvd_derivative hf' hq hqf hqg
  refine ⟨2 * derivative q * h + q * derivative h, ?_⟩
  rw [hh, derivative_mul, derivative_pow]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

/-- `f = q h` and `f' = q' h + q h'` show that `q` does not divide `q'`: `q` is separable. -/
theorem separable_factor (hf' : IsUnit (aeval (root f g) (derivative f))) {q : K[X]}
    (hq : Irreducible q) (hqf : q ∣ f) (hqg : ¬ q ∣ g) : IsCoprime q (derivative q) := by
  refine (hq.coprime_iff_not_dvd).2 fun hd => not_dvd_derivative hf' hq hqf hqg ?_
  obtain ⟨h, rfl⟩ := hqf
  rw [derivative_mul]
  exact dvd_add (hd.mul_right h) (dvd_mul_right q _)

/-- The factor `K[x]/(q)` is finite over `K` with separable elements: it has no differentials by
Step 2 for `q` and `1`. -/
theorem factor_separable {q : K[X]} (hq : Irreducible q) (hs : IsCoprime q (derivative q)) :
    letI := Fact.mk hq
    FiniteDimensional K (AdjoinRoot q) ∧ ∀ z : AdjoinRoot q, IsSeparable K z := by
  have := Fact.mk hq
  have hfin : FiniteDimensional K (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have hu : IsUnit (aeval (root q 1) (derivative q)) := by
    obtain ⟨a, b, hab⟩ := hs
    have h := congrArg (aeval (root q 1)) hab
    rw [map_add, map_mul, map_mul, aeval_root_f, mul_zero, zero_add, map_one] at h
    exact isUnit_of_mul (B := Alg q 1) ((mul_comm _ _).trans h)
  obtain ⟨φ, hφ⟩ := exists_hom (f := q) (g := 1) (AdjoinRoot.root q)
    (by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.2 dvd_rfl)
    (by rw [map_one]; exact isUnit_one)
  have hsurj : Function.Surjective φ := fun z => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨aeval (root q 1) p, by rw [← aeval_algHom_apply, hφ, AdjoinRoot.aeval_eq]⟩
  have h0 : Subsingleton Ω[AdjoinRoot q⁄K] := SquareZero.unramified_iff.1
    (unramified_of_surjective φ hsurj (etale'_iff.1 (etale q 1 hu)).2)
  exact (Separable.certificate K (AdjoinRoot q)
    (IntermediateField.fg_of_noetherian (⊤ : IntermediateField K (AdjoinRoot q)))).1 h0

/-- Every element of `B` is a polynomial in `x`, divided by a power of `g(x)`. -/
theorem exists_numerator (z : Alg f g) :
    ∃ (n : ℕ) (p : K[X]), z * aeval (root f g) g ^ n = aeval (root f g) p := by
  obtain ⟨t, rfl⟩ := proj_surjective f g z
  induction t using Polynomial.induction_on' with
  | add s t hs ht =>
    obtain ⟨n, p, hp⟩ := hs
    obtain ⟨m, q, hq⟩ := ht
    refine ⟨n + m, p * g ^ m + q * g ^ n, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hp, ← hq]
    ring
  | monomial n p =>
    refine ⟨n, p, ?_⟩
    have h1 : proj f g (monomial n p) =
        aeval (root f g) p * inv f g ^ n := by
      rw [aeval_root, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
    rw [h1, mul_assoc, ← mul_pow, mul_comm (inv f g), aeval_root_g, one_pow, mul_one]

open scoped Classical in
/-- `f = u ∏ q^{e(q)}` over the different monic irreducible factors, and the Chinese remainder
theorem: a family of remainders modulo the `q^{e(q)}` comes from a polynomial, and a polynomial
divisible by all of them is divisible by `f`. -/
theorem remainders (hf : f ≠ 0) :
    (∀ r : (normalizedFactors f).toFinset → K[X], ∃ p : K[X],
      ∀ q : (normalizedFactors f).toFinset, (q : K[X]) ^ (normalizedFactors f).count (q : K[X]) ∣ p - r q) ∧
    (∀ p : K[X], (∀ q : (normalizedFactors f).toFinset,
      (q : K[X]) ^ (normalizedFactors f).count (q : K[X]) ∣ p) → f ∣ p) := by
  let P : (normalizedFactors f).toFinset → K[X] :=
    fun q => (q : K[X]) ^ (normalizedFactors f).count (q : K[X])
  have hmem (q : (normalizedFactors f).toFinset) :=
    (Polynomial.mem_normalizedFactors_iff hf).1 (Multiset.mem_toFinset.1 q.2)
  have hco : Pairwise fun i j => Ideal.span {P i} ⊔ Ideal.span {P j} = ⊤ := by
    intro i j hij
    rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff]
    refine IsCoprime.pow ?_
    refine ((hmem i).1.coprime_iff_not_dvd).2 fun hd => hij (Subtype.ext ?_)
    exact eq_of_monic_of_associated (hmem i).2.1 (hmem j).2.1
      ((hmem i).1.associated_of_dvd (hmem j).1 hd)
  obtain ⟨hinf, e, he⟩ := Arche.Rings.SeveralRemainders.productCRT (fun q => Ideal.span {P q}) hco
  have hprod : Associated (∏ q, P q) f := by
    have h1 : ∏ q, P q = (normalizedFactors f).prod := by
      rw [Finset.prod_multiset_count]
      exact Finset.prod_coe_sort (normalizedFactors f).toFinset
        (fun q => q ^ (normalizedFactors f).count q)
    rw [h1]; exact prod_normalizedFactors hf
  constructor
  · intro r
    obtain ⟨z, hz⟩ := e.surjective fun q => Ideal.Quotient.mk _ (r q)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨p, fun q => ?_⟩
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact (he p q).symm.trans (congrFun hz q)
  · intro p hp
    have h1 : p ∈ ⨅ q, Ideal.span {P q} :=
      (Submodule.mem_iInf _).2 fun q => Ideal.mem_span_singleton.2 (hp q)
    rw [← hinf, Ideal.prod_span_singleton, Ideal.mem_span_singleton] at h1
    exact hprod.symm.dvd.trans h1

open scoped Classical in
/-- **Step 3**, `ring.differentials.etale` (c). The factors are the `K[x]/(q)` for the monic
irreducible `q` that divide `f` and not `g`. -/
theorem field_case (hf : f ≠ 0) (hf' : IsUnit (aeval (root f g) (derivative f))) :
    ∃ (ι : Type u) (_ : Finite ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra K (L i)),
      (∀ i, FiniteDimensional K (L i) ∧ ∀ z : L i, IsSeparable K z) ∧
      Nonempty (Alg f g ≃ₐ[K] ∀ i, L i) := by
  let ι : Type u := {q : (normalizedFactors f).toFinset // ¬ (q : K[X]) ∣ g}
  have hmem (q : (normalizedFactors f).toFinset) :=
    (Polynomial.mem_normalizedFactors_iff hf).1 (Multiset.mem_toFinset.1 q.2)
  have (i : ι) : Fact (Irreducible (i.1 : K[X])) := ⟨(hmem i.1).1⟩
  let L : ι → Type u := fun i => AdjoinRoot (i.1 : K[X])
  refine ⟨ι, inferInstance, L, fun i => inferInstance, fun i => inferInstance,
    fun i => factor_separable (hmem i.1).1
      (separable_factor hf' (hmem i.1).1 (hmem i.1).2.2 i.2), ?_⟩
  -- in a remaining factor the exponent is `1`
  have hone (i : ι) : (normalizedFactors f).count (i.1 : K[X]) = 1 := by
    have h1 : 0 < (normalizedFactors f).count (i.1 : K[X]) :=
      Multiset.count_pos.2 (Multiset.mem_toFinset.1 i.1.2)
    have h2 : ¬ 2 ≤ (normalizedFactors f).count (i.1 : K[X]) := fun h =>
      not_sq_dvd hf' (hmem i.1).1 (hmem i.1).2.2 i.2 <| by
        have h3 := Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.1 h)
        rw [Multiset.prod_replicate] at h3
        exact h3.trans (prod_normalizedFactors hf).dvd
    omega
  obtain ⟨hsur, hinj⟩ := remainders hf
  have hev (p : K[X]) (i : ι) :
      aeval (fun i : ι => (AdjoinRoot.root (i.1 : K[X]) : L i)) p i = AdjoinRoot.mk _ p := by
    rw [← AdjoinRoot.aeval_eq]
    exact (aeval_algHom_apply (Pi.evalAlgHom K L i) _ p).symm
  obtain ⟨Φ, hΦ⟩ := exists_hom (f := f) (g := g)
    (fun i : ι => (AdjoinRoot.root (i.1 : K[X]) : L i))
    (funext fun i => (hev f i).trans (AdjoinRoot.mk_eq_zero.2 (hmem i.1).2.2))
    (Pi.isUnit_iff.2 fun i => by
      rw [hev]; exact isUnit_iff_ne_zero.2 (mt AdjoinRoot.mk_eq_zero.1 i.2))
  have hΦp (p : K[X]) (i : ι) : Φ (aeval (root f g) p) i = AdjoinRoot.mk _ p := by
    rw [← aeval_algHom_apply, hΦ, hev]
  refine ⟨AlgEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun z hz => ?_, fun t => ?_⟩⟩
  · obtain ⟨n, p, hp⟩ := exists_numerator z
    -- `g` is nilpotent in the factors where `q` divides `g`
    set M := (normalizedFactors f).card
    have hd : f ∣ g ^ M * p := hinj _ fun q => by
      by_cases hqg : (q : K[X]) ∣ g
      · exact Dvd.dvd.mul_right ((pow_dvd_pow_of_dvd hqg _).trans
          (pow_dvd_pow g (Multiset.count_le_card _ _))) p
      · rw [hone ⟨q, hqg⟩, pow_one]
        refine Dvd.dvd.mul_left (AdjoinRoot.mk_eq_zero.1 ?_) _
        rw [← hΦp p ⟨q, hqg⟩, ← hp, map_mul, hz, zero_mul]; rfl
    have h0 : aeval (root f g) g ^ M * aeval (root f g) p = 0 := by
      obtain ⟨c, hc⟩ := hd
      rw [← map_pow, ← map_mul, hc, map_mul, aeval_root_f, zero_mul]
    have hu : IsUnit (aeval (root f g) g ^ (M + n)) :=
      (isUnit_g f g).pow _
    refine hu.mul_left_eq_zero.1 ?_
    rw [← hp] at h0
    rw [pow_add]; linear_combination h0
  · choose r hr using fun i : ι => AdjoinRoot.mk_surjective (t i)
    obtain ⟨p, hp⟩ := hsur fun q => if h : ¬ (q : K[X]) ∣ g then r ⟨q, h⟩ else 0
    refine ⟨aeval (root f g) p, funext fun i => ?_⟩
    have h := hp i.1
    rw [hone i, pow_one, dite_eq_left i.2] at h
    rw [hΦp, ← hr i]
    exact AdjoinRoot.mk_eq_mk.2 h

/-- The certificate of `ring.differentials.etale.proof`: parts (a), (b) and (c). The hypothesis is
that `f'(x)` is invertible in `B = Alg f g = R[x, y]/(f(x), g(x) y - 1)`. -/
theorem certificate :
    (∀ (R : Type u) [CommRing R] (f g : R[X]), IsUnit (aeval (root f g) (derivative f)) →
      Etale'.{u, u, w} R (Alg f g) ∧ Algebra.FinitePresentation R (Alg f g) ∧
      Subsingleton Ω[Alg f g⁄R]) ∧
    (∀ (C : Type v) [CommRing C] (N : Ideal C) (m : ℕ), 1 ≤ m → N ^ m = ⊥ →
      ∀ (f : C[X]) (a : C), f.eval a ∈ N → IsUnit (Ideal.Quotient.mk N (f.derivative.eval a)) →
        ∃! b, b - a ∈ N ∧ f.eval b = 0) ∧
    (∀ (K : Type u) [Field K] (f g : K[X]), f ≠ 0 →
      IsUnit (aeval (root f g) (derivative f)) →
      ∃ (ι : Type u) (_ : Finite ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
        (_ : ∀ i, Algebra K (L i)),
        (∀ i, FiniteDimensional K (L i) ∧ ∀ z : L i, IsSeparable K z) ∧
        Nonempty (Alg f g ≃ₐ[K] ∀ i, L i)) :=
  ⟨fun _ _ f g h => ⟨etale f g h, finitePresentation f g, differentials f g h⟩,
    fun _ _ _ _ hm hN f a ha hd => existsUnique_root f a hm hN ha hd,
    fun _ _ _ _ hf hf' => field_case hf hf'⟩

end Arche.Lessons.Differentials.EtaleField
