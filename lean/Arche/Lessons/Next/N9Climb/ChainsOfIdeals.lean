import Arche.Lessons.Next.N9Climb.ZeroProducts
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The longest chains of ideals, the number of maximal ideals, and a ring without `1` that descends
and does not climb (x.ring.climb.steps.solution). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.ChainsOfIdeals

/-! ### (a) Chains of ideals and prime factors -/

/-- The longest chain `I₀ ⊂ I₁ ⊂ ⋯ ⊂ Iₖ` of ideals of `A` has `m` steps. -/
def Longest (A : Type*) [CommRing A] (m : ℕ) : Prop :=
  (∃ I : Fin (m + 1) → Ideal A, StrictMono I) ∧
    ∀ (k : ℕ) (I : Fin (k + 1) → Ideal A), StrictMono I → k ≤ m

section Quotients

variable {D A : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [CommRing A]
  {φ : D →+* A} {a : D}

omit [IsDomain D] in
/-- Step 1. The ideals of `D/(a)` are `(d)/(a)` for the divisors `d` of `a`. -/
theorem exists_divisor (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {a})
    (J : Ideal A) : ∃ d, d ∣ a ∧ J = (Ideal.span {d}).map φ := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (J.comap φ)).principal
  refine ⟨d, Ideal.mem_span_singleton.mp ?_, ?_⟩
  · rw [Ideal.submodule_span_eq] at hd
    rw [← hd, Ideal.mem_comap,
      (RingHom.mem_ker).mp (hker.ge (Ideal.mem_span_singleton_self a))]
    exact J.zero_mem
  · rw [← Ideal.submodule_span_eq, ← hd, Ideal.map_comap_of_surjective φ hφ]

omit [IsDomain D] [IsPrincipalIdealRing D] in
/-- For a divisor `d` of `a` the ideal `(d)/(a)` determines `(d)`. -/
theorem comap_divisor (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {a}) {d : D}
    (hd : d ∣ a) : ((Ideal.span {d}).map φ).comap φ = Ideal.span {d} := by
  rw [Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left]
  exact Ideal.span_singleton_le_span_singleton.mpr hd

omit [IsPrincipalIdealRing D] in
/-- Step 1. For divisors `d, d'` of `a`, `(d)/(a) ⊂ (d')/(a)` if and only if `d'` is a proper
divisor of `d`. -/
theorem lt_iff (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {a}) {d d' : D}
    (hd : d ∣ a) (hd' : d' ∣ a) :
    (Ideal.span {d}).map φ < (Ideal.span {d'}).map φ ↔ DvdNotUnit d' d := by
  rw [← Ideal.span_singleton_lt_span_singleton]
  constructor
  · intro h
    refine lt_of_le_of_ne ?_ fun e => h.ne (by rw [e])
    rw [← comap_divisor hφ hker hd, ← comap_divisor hφ hker hd']
    exact Ideal.comap_mono h.le
  · intro h
    refine lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne ?_
    rw [← comap_divisor hφ hker hd, ← comap_divisor hφ hker hd', e]

/-- Step 1. If `a` is, up to a unit, the product of the prime elements of the list `l`, then the
longest chain of ideals of `D/(a)` has as many steps as `l` has entries. -/
theorem longest (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {a}) {l : List D}
    (hl : ∀ p ∈ l, Prime p) (ha : Associated l.prod a) : Longest A l.length := by
  classical
  let _ : StrongNormalizationMonoid D := UniqueFactorizationMonoid.strongNormalizationMonoid
  have h0 : a ≠ 0 := fun h => by
    have := ha.trans (Associated.of_eq h)
    exact (List.prod_ne_zero fun h => (hl 0 h).ne_zero rfl) (associated_zero_iff.mp this)
  constructor
  · -- if each step uses one prime factor, all are used
    have dv : ∀ i, (l.drop i).prod ∣ a := fun i =>
      (Dvd.intro_left (l.take i).prod (List.prod_take_mul_prod_drop l i)).trans ha.dvd
    refine ⟨fun i => (Ideal.span {(l.drop i).prod}).map φ, Fin.strictMono_iff_lt_succ.mpr fun i => ?_⟩
    rw [lt_iff hφ hker (dv _) (dv _)]
    have hi : (i : ℕ) < l.length := i.2
    refine ⟨fun h => h0 (zero_dvd_iff.mp (h ▸ dv _)), l[(i : ℕ)], (hl _ (List.getElem_mem hi)).not_isUnit, ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [List.drop_eq_getElem_cons hi, List.prod_cons, mul_comm]
  · -- each step uses up at least one prime factor
    intro k I hI
    choose d hd hId using fun i => exists_divisor hφ hker (I i)
    have dn : ∀ i, d i ≠ 0 := fun i h => h0 (zero_dvd_iff.mp (h ▸ hd i))
    let ν : D → ℕ := fun x => (UniqueFactorizationMonoid.normalizedFactors x).card
    have step : ∀ i j, i < j → ν (d j) < ν (d i) := fun i j hij => by
      have h := hI hij
      rw [hId i, hId j, lt_iff hφ hker (hd i) (hd j)] at h
      exact Multiset.card_lt_card
        ((UniqueFactorizationMonoid.dvdNotUnit_iff_normalizedFactors_lt_normalizedFactors
          (dn j) (dn i)).mp h)
    have top : ∀ i, ν (d i) ≤ l.length := fun i => by
      have h1 : ν (d i) ≤ ν a := Multiset.card_le_card
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (dn i) h0).mp
          (hd i))
      have h2 : ν a = l.length := by
        have := UniqueFactorizationMonoid.factors_unique (f := UniqueFactorizationMonoid.normalizedFactors a)
          (g := (l : Multiset D)) (fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
          (fun p hp => (hl p (by simpa using hp)).irreducible)
          ((UniqueFactorizationMonoid.prod_normalizedFactors h0).trans (by simpa using ha.symm))
        simpa using Multiset.card_eq_card_of_rel this
      omega
    have := Fintype.card_le_of_injective
      (fun i => (⟨ν (d i), Nat.lt_succ_of_le (top i)⟩ : Fin (l.length + 1)))
      (fun i j hij => by
        have hij : ν (d i) = ν (d j) := Fin.val_eq_of_eq hij
        rcases lt_trichotomy i j with h | h | h
        · have := step i j h; omega
        · exact h
        · have := step j i h; omega)
    simpa using this

end Quotients

/-- (a) for `ℤ/n`. -/
theorem longest_zmod {n : ℕ} (hn : 1 ≤ n) : Longest (ZMod n) n.primeFactorsList.length := by
  have h := longest (φ := Int.castRingHom (ZMod n)) (a := (n : ℤ))
    (l := n.primeFactorsList.map (Nat.cast : ℕ → ℤ)) (ZMod.ringHom_surjective _)
    (by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd x n)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactorsList hq))
    (by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList (by omega)]
      exact Associated.refl _)
  rwa [List.length_map] at h

/-- (a) for `K[x]/(f)`: if `f` is a nonzero constant times the product of a list of irreducible
polynomials, the longest chain has as many steps as the list has entries. -/
theorem longest_polynomial (K : Type*) [Field K] {f : Polynomial K} {c : K} (hc : c ≠ 0)
    {l : List (Polynomial K)} (hl : ∀ p ∈ l, Irreducible p) (hf : f = Polynomial.C c * l.prod) :
    Longest (Polynomial K ⧸ Ideal.span {f}) l.length := by
  refine longest Ideal.Quotient.mk_surjective (Ideal.mk_ker) (fun p hp => (hl p hp).prime) ?_
  obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr hc.isUnit
  exact ⟨u, by rw [hu, hf, mul_comm]⟩

/-- Every nonzero polynomial has such a factorisation. -/
theorem factors (K : Type*) [Field K] {f : Polynomial K} (hf : f ≠ 0) :
    ∃ (c : K) (l : List (Polynomial K)), c ≠ 0 ∧ (∀ p ∈ l, Irreducible p) ∧
      f = Polynomial.C c * l.prod := by
  obtain ⟨s, hs, u, hu⟩ := WfDvdMonoid.exists_factors f hf
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨c, s.toList, hc.ne_zero, fun p hp => hs p (Multiset.mem_toList.mp hp), by
    rw [Multiset.prod_toList, e, mul_comm, hu]⟩

/-! ### (b) At most `d` maximal ideals -/

section Maximal

variable (K : Type*) [Field K]

/-- Step 2. `k` different maximal ideals need `k` dimensions: `R` maps onto the product of the
fields `R/Mᵢ`, by the Chinese remainder theorem. -/
theorem card_le {R : Type*} [CommRing R] [Algebra K R] [FiniteDimensional K R] {k : ℕ}
    {M : Fin k → Ideal R} (hM : ∀ i, (M i).IsMaximal) (inj : Function.Injective M) :
    k ≤ Module.finrank K R := by
  have coprime : Pairwise (Function.onFun IsCoprime M) := fun i j hij =>
    Ideal.isCoprime_iff_sup_eq.mpr ((hM i).coprime_of_ne (hM j) (inj.ne hij))
  let g : R →ₗ[K] ∀ i, R ⧸ M i := LinearMap.pi fun i => (Ideal.Quotient.mkₐ K (M i)).toLinearMap
  have hg : Function.Surjective g := fun t => by
    obtain ⟨r, hr⟩ := Ideal.quotientInfToPiQuotient_surj coprime t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨r, hr⟩
  have fin : ∀ i, Module.Finite K (R ⧸ M i) := fun i =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (M i)).toLinearMap Ideal.Quotient.mk_surjective
  have pos : ∀ i, 1 ≤ Module.finrank K (R ⧸ M i) := fun i => by
    have : Nontrivial (R ⧸ M i) := Ideal.Quotient.nontrivial_iff.mpr (hM i).ne_top
    exact Module.finrank_pos
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i, Module.finrank K (R ⧸ M i) := Finset.sum_le_sum fun i _ => pos i
    _ = Module.finrank K (∀ i, R ⧸ M i) := (Module.finrank_pi_fintype K).symm
    _ ≤ Module.finrank K R := LinearMap.finrank_le_finrank_of_surjective hg

/-- (b) `R` has at most `dim R` maximal ideals. -/
theorem maximal_le (R : Type*) [CommRing R] [Algebra K R] [FiniteDimensional K R] :
    {M : Ideal R | M.IsMaximal}.encard ≤ Module.finrank K R := by
  by_contra! h
  obtain ⟨t, ht, e⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have ft : t.Finite := Set.finite_of_encard_eq_coe (k := Module.finrank K R + 1) (by exact_mod_cast e)
  have : Fintype t := ft.fintype
  have hc : Fintype.card t = Module.finrank K R + 1 := by
    rw [← Set.toFinset_card]
    rw [Set.encard_eq_coe_toFinset_card] at e
    exact_mod_cast e
  let q := (Fintype.equivFinOfCardEq hc).symm
  have := card_le K (M := fun i => (q i : Ideal R)) (fun i => ht (q i).2)
    (Subtype.val_injective.comp q.injective)
  omega

/-- Step 2. In `K^d` the elements whose entry at the place `i` is `0`. -/
def place {d : ℕ} (i : Fin d) : Ideal (Fin d → K) := RingHom.ker (Pi.evalRingHom (fun _ => K) i)

theorem place_maximal {d : ℕ} (i : Fin d) : (place K i).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (Function.surjective_eval i)

theorem place_injective {d : ℕ} : Function.Injective (place K (d := d)) := fun i j h => by
  by_contra hij
  have : (Pi.single i 1 : Fin d → K) ∈ place K j := by
    change (Pi.single i 1 : Fin d → K) j = 0
    exact Pi.single_eq_of_ne (Ne.symm hij) 1
  rw [← h] at this
  have : (Pi.single i 1 : Fin d → K) i = 0 := this
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

/-- (b) `K^d` has exactly the `d` maximal ideals `place i`. -/
theorem power_exact (d : ℕ) : Module.finrank K (Fin d → K) = d ∧
    {M : Ideal (Fin d → K) | M.IsMaximal} = Set.range (place K (d := d)) ∧
    {M : Ideal (Fin d → K) | M.IsMaximal}.encard = d := by
  have hd : Module.finrank K (Fin d → K) = d := Module.finrank_fin_fun K
  have sub : Set.range (place K (d := d)) ⊆ {M | M.IsMaximal} := by
    rintro _ ⟨i, rfl⟩
    exact place_maximal K i
  have card : (Set.range (place K (d := d))).encard = d := by
    rw [← Set.image_univ, (place_injective K).encard_image, Set.encard_univ]
    simp
  have le := maximal_le K (Fin d → K)
  rw [hd] at le
  have eq : Set.range (place K (d := d)) = {M | M.IsMaximal} :=
    by
    refine (Set.finite_range _).eq_of_subset_of_encard_le sub ?_
    exact le.trans card.ge
  exact ⟨hd, eq.symm, eq ▸ card⟩

end Maximal

/-! ### All parts -/

open ZeroProducts in
/-- x.ring.climb.steps.solution, parts (a), (b) and (c). -/
theorem steps :
    -- (a)
    ((∀ n : ℕ, 1 ≤ n → Longest (ZMod n) n.primeFactorsList.length) ∧
      ∀ (K : Type*) [Field K] (f : Polynomial K), f ≠ 0 →
        (∃ (c : K) (l : List (Polynomial K)), c ≠ 0 ∧ (∀ p ∈ l, Irreducible p) ∧
          f = Polynomial.C c * l.prod) ∧
        ∀ (c : K) (l : List (Polynomial K)), c ≠ 0 → (∀ p ∈ l, Irreducible p) →
          f = Polynomial.C c * l.prod → Longest (Polynomial K ⧸ Ideal.span {f}) l.length) ∧
    -- (b)
    (∀ (K : Type*) [Field K],
      (∀ (R : Type*) [CommRing R] [Algebra K R] [FiniteDimensional K R],
        {M : Ideal R | M.IsMaximal}.encard ≤ Module.finrank K R) ∧
      ∀ d : ℕ, Module.finrank K (Fin d → K) = d ∧
        {M : Ideal (Fin d → K) | M.IsMaximal} = Set.range (place K (d := d)) ∧
        {M : Ideal (Fin d → K) | M.IsMaximal}.encard = d) ∧
    -- (c) the ideals are the subgroups, which are `G` and the finite groups `Gₙ`
    ((∀ H : AddSubgroup G, IsIdeal H) ∧
      (∀ H : AddSubgroup G, H = ⊤ ∨ ∃ n, H = cyclic n) ∧
      (∀ n, Nat.card (cyclic n) = 2 ^ n) ∧
      -- descending sequences become constant, and `G₀ ⊂ G₁ ⊂ ⋯` climbs for ever
      (∀ f : ℕ → AddSubgroup G, (∀ n, IsIdeal (f n)) → Antitone f → ∃ n, ∀ m ≥ n, f m = f n) ∧
      ((∀ n, IsIdeal (cyclic n)) ∧ StrictMono cyclic) ∧
      -- no maximal ideal, and the family of Step 2 of `ring.artinian.zero-product` is empty
      (∀ H : AddSubgroup G, IsIdeal H → H ≠ ⊤ → ∃ H', IsIdeal H' ∧ H < H' ∧ H' < ⊤) ∧
      (¬ ∃ J : AddSubgroup G, IsIdeal J ∧ ∃ j ∈ J, ∃ g : G, j * g ≠ 0) ∧
      -- with a `1` the family contains the whole ring
      ∀ (R : Type*) [CommRing R] (I : Ideal R), I ≠ ⊥ → ⊤ * I = I ∧ ⊤ * I ≠ ⊥) :=
  ⟨⟨fun _ => longest_zmod, fun K _ _ hf => ⟨factors K hf, fun _ _ hc hl => longest_polynomial K hc hl⟩⟩,
    fun K _ => ⟨fun R _ _ _ => maximal_le K R, power_exact K⟩,
    ideal_all, classify, card_cyclic, fun f _ => descends f, ⟨fun _ => ideal_all _, cyclic_strict⟩,
    fun H _ hH => let ⟨H', h⟩ := not_maximal hH; ⟨H', ideal_all H', h⟩,
    fun ⟨_, _, _, _, _, h⟩ => h rfl,
    fun R _ I hI => ⟨Ideal.top_mul I, by rwa [Ideal.top_mul]⟩⟩

end Arche.Lessons.Next.N9Climb.ChainsOfIdeals
