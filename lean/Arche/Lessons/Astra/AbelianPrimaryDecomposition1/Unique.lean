import Mathlib
namespace Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Unique
open Finset CommGroup
noncomputable section

variable {A : Type*} [CommGroup A] {ι : Type*} {B : ι → Subgroup A} {r : ι → ℕ}

/-- In a commutative group the primary component itself is Sylow. -/
lemma primary_size [Finite A] {p : ℕ} (hp : p.Prime) :
    Nat.card (primaryComponent A p) = p ^ (Nat.card A).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := (primaryComponent.isPGroup (G := A) (p := p)).exists_le_sylow
  have eq : primaryComponent A p = P.toSubgroup := by
    refine le_antisymm hP ?_
    intro x hx
    obtain ⟨k,hk⟩ := P.isPGroup ⟨x,hx⟩
    exact mem_primaryComponent.mpr ⟨k,by simpa using congrArg P.toSubgroup.subtype hk⟩
  rw [eq,P.card_eq_multiplicity]

lemma support_iff [Finite A] {p : ℕ} (hp : p.Prime) :
    primaryComponent A p ≠ ⊥ ↔ p ∣ Nat.card A := by
  constructor
  · intro hn
    by_contra h
    apply hn
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,hk⟩ := mem_primaryComponent_iff_orderOf.mp hx
    have d := orderOf_dvd_natCard x
    rw [hk] at d
    have e : k = 0 := by
      by_contra ne
      exact h ((dvd_pow_self p ne).trans d)
    exact orderOf_eq_one_iff.mp (by rw [hk,e,pow_zero])
  · intro h
    rw [←Subgroup.one_lt_card_iff_ne_bot, primary_size hp]
    exact one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd Nat.card_pos.ne' h).ne'

structure Factors (B : ι → Subgroup A) (r : ι → ℕ) : Prop where
  primes : ∀ i, (r i).Prime
  different : Function.Injective r
  nontrivial : ∀ i, B i ≠ ⊥

def InternalProduct [Fintype ι] (B : ι → Subgroup A) :=
  Function.Bijective (fun b : ∀ i, B i => ∏ i, (b i : A))

def Conclusion (B : ι → Subgroup A) (r : ι → ℕ) :=
  (∀ p : ℕ, p.Prime → (p ∣ Nat.card A ↔ ∃ i, r i = p)) ∧
  ∀ i, B i = primaryComponent A (r i)

lemma inclusion {H : Subgroup A} {p : ℕ} (size : ∃ k : ℕ, Nat.card H = p^k) :
    H ≤ primaryComponent A p := by
  obtain ⟨k,hk⟩ := size
  intro x hx
  refine mem_primaryComponent.mpr ⟨k,?_⟩
  have h := pow_card_eq_one' (x := (⟨x,hx⟩ : H))
  rw [hk] at h
  simpa using congrArg H.subtype h

/-- Finite proof by counting. Unique factorization computes the multiplicity
in the order of the group, then the original inclusion is an equality. -/
theorem compareSizes [Finite A] [Fintype ι] (data : Factors B r)
    (size : ∀ i, ∃ k : ℕ, Nat.card (B i) = (r i)^k) (prod : InternalProduct B) :
    Conclusion B r := by
  classical
  choose f hf using size
  have positive (i : ι) : 0 < f i := by
    have h := (Subgroup.one_lt_card_iff_ne_bot _).mpr (data.nontrivial i)
    rw [hf i] at h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at h
    exact lt_irrefl _ h
  have total : Nat.card A = ∏ i, (r i)^(f i) := by
    have e := (Nat.card_eq_of_bijective _ prod).symm
    simpa only [Nat.card_pi,hf] using e
  have mult (p : ℕ) : (Nat.card A).factorization p =
      ∑ i, ((r i)^(f i)).factorization p := by
    rw [total]
    exact Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (data.primes i).ne_zero)
  have exactPow (i : ι) : (Nat.card A).factorization (r i) = f i := by
    rw [mult,sum_eq_single i]
    · rw [(data.primes i).factorization_pow,Finsupp.single_eq_same]
    · intro j _ hji
      rw [(data.primes j).factorization_pow,Finsupp.single_eq_of_ne]
      exact fun he => hji (data.different he.symm)
    · simp
  constructor
  · intro p hp
    rw [hp.dvd_iff_one_le_factorization Nat.card_pos.ne']
    constructor
    · intro h
      by_contra! no
      have z : (Nat.card A).factorization p = 0 := by
        rw [mult]
        apply sum_eq_zero
        intro j _
        rw [(data.primes j).factorization_pow,Finsupp.single_eq_of_ne (no j).symm]
      omega
    · rintro ⟨i,rfl⟩
      rw [exactPow]
      exact positive i
  · intro i
    apply Subgroup.eq_of_le_of_card_ge (inclusion ⟨f i,hf i⟩)
    rw [primary_size (data.primes i),exactPow,hf]

/-- Internal direct sum in finite-support form. The uniqueness clause only
needs to test products equal to one, by taking quotients of expressions. -/
structure InternalSum (B : ι → Subgroup A) : Prop where
  spans : ∀ a : A, ∃ s : Finset ι, ∃ b : ∀ i, B i, (∏ i ∈ s, (b i : A)) = a
  independent : ∀ (s : Finset ι) (b : ∀ i, B i), (∏ i ∈ s, (b i : A)) = 1 →
    ∀ i ∈ s, (b i : A) = 1

lemma InternalProduct.toSum [Fintype ι] (prod : InternalProduct B) : InternalSum B where
  spans a := ⟨univ,prod.2 a⟩
  independent s b eq := by
    classical
    let c : ∀ i, B i := fun i => if i ∈ s then b i else 1
    have e : (∏ i, (c i : A)) = 1 := by
      rw [←prod_subset (subset_univ s) (by intro i _ hi; simp [c,hi])]
      exact (prod_congr rfl (fun i hi => by simp [c,hi] : ∀ i ∈ s, (c i : A) = (b i : A))).trans eq
    have id : c = 1 := prod.1 (by simpa using e)
    intro i hi
    have h := congrFun id i
    simpa [c,hi] using congrArg (B i).subtype h

lemma otherComponents (data : Factors B r)
    (inc : ∀ i, B i ≤ primaryComponent A (r i)) (sum : InternalSum B)
    {p : ℕ} (hp : p.Prime) {s : Finset ι} {b : ∀ i, B i}
    (mem : (∏ i ∈ s, (b i : A)) ∈ primaryComponent A p) :
    ∀ j ∈ s, r j ≠ p → (b j : A) = 1 := by
  obtain ⟨t,kill⟩ := mem_primaryComponent.mp mem
  have killEach : ∀ j ∈ s, (b j : A)^(p^t) = 1 := by
    have e : (∏ i ∈ s, ((b i ^ (p^t) : B i) : A)) = 1 := by
      simpa only [Subgroup.coe_pow,prod_pow] using kill
    exact sum.independent s (fun i => (b i)^(p^t)) e
  intro j hj ne
  obtain ⟨k,hk⟩ := mem_primaryComponent.mp (inc j (b j).property)
  have cp := ((Nat.coprime_primes (data.primes j) hp).mpr ne).pow k t
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cp
    (orderOf_dvd_iff_pow_eq_one.mpr hk) (orderOf_dvd_iff_pow_eq_one.mpr (killEach j hj)))

/-- The elementwise argument needs only the given direct sum. The factors
may be infinite and the index type need not be finite or countable. -/
theorem components (data : Factors B r)
    (inc : ∀ i, B i ≤ primaryComponent A (r i)) (sum : InternalSum B) :
    (∀ p : ℕ, p.Prime → (primaryComponent A p ≠ ⊥ ↔ ∃ i, r i = p)) ∧
    ∀ i, B i = primaryComponent A (r i) := by
  have eq (i : ι) : B i = primaryComponent A (r i) := by
    apply le_antisymm (inc i)
    intro a ha
    obtain ⟨s,b,rfl⟩ := sum.spans a
    apply (B i).prod_mem
    intro j hj
    by_cases h : r j = r i
    · obtain rfl := data.different h
      exact (b j).property
    · rw [otherComponents data inc sum (data.primes i) (b := b) ha j hj h]
      exact (B i).one_mem
  refine ⟨fun p hp => ⟨?_,?_⟩,eq⟩
  · intro hn
    by_contra! no
    apply hn
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    obtain ⟨s,b,rfl⟩ := sum.spans a
    exact prod_eq_one (fun j hj => otherComponents data inc sum hp (b := b) ha j hj (no j))
  · rintro ⟨i,rfl⟩
    rw [←eq]
    exact data.nontrivial i

theorem finiteComponents [Finite A] [Fintype ι] (data : Factors B r)
    (size : ∀ i, ∃ k : ℕ, Nat.card (B i) = (r i)^k) (prod : InternalProduct B) :
    Conclusion B r := by
  obtain ⟨support,eq⟩ := components data (fun i => inclusion (size i)) prod.toSum
  exact ⟨fun p hp => (support_iff hp).symm.trans (support p hp),eq⟩

theorem powerCertificate : (type_of% (@finiteComponents)) ∧ (type_of% (@components)) :=
  ⟨@finiteComponents,@components⟩

end
end Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Unique
