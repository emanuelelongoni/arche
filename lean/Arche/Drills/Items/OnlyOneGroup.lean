import Arche.Developments.SylowOrderPqHowManyGroups.Check04
import Arche.Drills.Items.HowManyGroups
import Arche.Drills.Items.TwoRunsPSquaredQ
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Certificates for the drills of
`library/drills/dev.grp.classification.cyclic-orders.only-one-group.yaml`, and for the claim `m1` of the
reading with the same name. Lines, rows and options are counted from `0`, as in the keys. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OnlyOneGroup

open Arche.Developments.SylowOrderPqHowManyGroups
open TwoRunsPSquaredQ (C card_C pow_C order_sq)

/-! ### Products of cyclic groups -/

/-- A product of two finite cyclic groups is cyclic exactly if the two orders have no common divisor
except `1`. -/
theorem cyclic_prod_iff (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] [IsCyclic A]
    [IsCyclic B] : IsCyclic (A × B) ↔ (Nat.card A).Coprime (Nat.card B) := by
  rw [Group.isCyclic_prod_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

/-- `…/products-with-hundred`: for all cyclic groups with the orders named, the four products have `100`
elements, `C₄ × C₂₅` is cyclic, and the three others are not: every `x` has `x ^ 50 = e` in
`C₂ × C₅₀`, `x ^ 10 = e` in `C₁₀ × C₁₀` and `x ^ 20 = e` in `C₂₀ × C₅`, and no element has order `100`. In general, a product of two finite
cyclic groups is cyclic exactly if their orders have no common divisor except `1`. -/
theorem products_with_hundred :
    (∀ (A B : Type*) [Group A] [Group B] [IsCyclic A] [IsCyclic B],
      (Nat.card A = 4 → Nat.card B = 25 → Nat.card (A × B) = 100 ∧ IsCyclic (A × B)) ∧
      (Nat.card A = 2 → Nat.card B = 50 → Nat.card (A × B) = 100 ∧ ¬ IsCyclic (A × B) ∧
        ∀ x : A × B, x ^ 50 = 1 ∧ orderOf x ≠ 100) ∧
      (Nat.card A = 10 → Nat.card B = 10 → Nat.card (A × B) = 100 ∧ ¬ IsCyclic (A × B) ∧
        ∀ x : A × B, x ^ 10 = 1 ∧ orderOf x ≠ 100) ∧
      (Nat.card A = 20 → Nat.card B = 5 → Nat.card (A × B) = 100 ∧ ¬ IsCyclic (A × B) ∧
        ∀ x : A × B, x ^ 20 = 1 ∧ orderOf x ≠ 100)) ∧
    (∀ (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] [IsCyclic A] [IsCyclic B],
      IsCyclic (A × B) ↔ (Nat.card A).Coprime (Nat.card B)) := by
  refine ⟨fun A B _ _ _ _ => ?_, fun A B _ _ _ _ _ _ => cyclic_prod_iff A B⟩
  have fin (a b : ℕ) (ha : Nat.card A = a + 1) (hb : Nat.card B = b + 1) : Finite A ∧ Finite B :=
    ⟨Nat.finite_of_card_ne_zero (by omega), Nat.finite_of_card_ne_zero (by omega)⟩
  have no (a b k : ℕ) (ha : Nat.card A = a) (hb : Nat.card B = b) (h100 : a * b = 100)
      (h1 : a ∣ k) (h2 : b ∣ k) (h3 : ¬ 100 ∣ k) :
      Nat.card (A × B) = 100 ∧ ¬ IsCyclic (A × B) ∧
        ∀ x : A × B, x ^ k = 1 ∧ orderOf x ≠ 100 := by
    have c : Nat.card (A × B) = 100 := by rw [Nat.card_prod, ha, hb, h100]
    have p (x : A × B) : x ^ k = 1 := Prod.ext
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x.1).trans (ha ▸ h1)))
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x.2).trans (hb ▸ h2)))
    have o (x : A × B) : orderOf x ≠ 100 := fun h => h3 (h ▸ orderOf_dvd_of_pow_eq_one (p x))
    refine ⟨c, fun h => ?_, fun x => ⟨p x, o x⟩⟩
    have : Finite (A × B) := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
    exact o g (hg.trans c)
  refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · obtain ⟨_, _⟩ := fin 3 24 ha hb
    exact ⟨by rw [Nat.card_prod, ha, hb], (cyclic_prod_iff A B).mpr (by rw [ha, hb]; norm_num)⟩
  · exact no 2 50 50 ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact no 10 10 10 ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact no 20 5 20 ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The orders with one group -/

/-- If a prime `p` divides `φ(n)`, then `p ^ 2` divides `n`, or `p` divides `q - 1` for a prime
factor `q` of `n`. -/
theorem two_reasons {n p : ℕ} (h0 : n ≠ 0) (hp : p.Prime) (hf : p ∣ n.totient) :
    p * p ∣ n ∨ ∃ q, q.Prime ∧ q ∣ n ∧ p ∣ q - 1 := by
  rw [Nat.totient_eq_prod_factorization h0] at hf
  obtain ⟨q, hq, h⟩ := hp.prime.exists_mem_finset_dvd hf
  have hq' := Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hq)
  rcases hp.dvd_mul.mp h with h | h
  · left
    have e : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.1).mp (hp.dvd_of_dvd_pow h)
    subst e
    have : n.factorization p - 1 ≠ 0 := by
      intro h1
      rw [h1, pow_zero] at h
      exact hp.one_lt.ne' (Nat.dvd_one.mp h)
    rw [← pow_two]
    exact (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd n p)
  · exact .inr ⟨q, hq'.1, hq'.2.1, h⟩

/-- The two constructions: if `n` and `φ(n)` have a common divisor besides `1`, there is a group with `n`
elements that is not cyclic. -/
theorem second_group {n : ℕ} (h0 : n ≠ 0) (h : ¬ n.Coprime n.totient) :
    ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ IsCyclic G := by
  obtain ⟨p, hp, hn, hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have := Fact.mk hp
  rcases two_reasons h0 hp hf with ⟨k, rfl⟩ | ⟨q, hq, hqn, hpq⟩
  · have k0 : k ≠ 0 := by rintro rfl; simp at h0
    have : NeZero (p * k) := ⟨mul_ne_zero hp.ne_zero k0⟩
    refine ⟨C p × C (p * k), inferInstance, by rw [Nat.card_prod, card_C, card_C, mul_assoc], ?_⟩
    rw [cyclic_prod_iff, card_C, card_C, Nat.Coprime, Nat.gcd_mul_right_right]
    exact hp.one_lt.ne'
  · have := Fact.mk hq
    have ne : p ≠ q := by
      rintro rfl
      have := Nat.le_of_dvd (by have := hp.two_le; omega) hpq
      have := hp.two_le
      omega
    obtain ⟨k, rfl⟩ := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd hn hqn
    have k0 : k ≠ 0 := by rintro rfl; simp at h0
    have : NeZero k := ⟨k0⟩
    have cc : Nat.card {c : ZMod q // c ^ p = 1} = p := by
      rw [HowManyGroups.card_roots p q hp hq, Nat.gcd_eq_right hpq]
    obtain ⟨⟨c, hc⟩, hne⟩ : ∃ c : {c : ZMod q // c ^ p = 1}, c ≠ ⟨1, one_pow p⟩ := by
      by_contra! all
      have : Nat.card {c : ZMod q // c ^ p = 1} = 1 :=
        Nat.card_eq_one_iff_exists.mpr ⟨_, all⟩
      exact hp.one_lt.ne' (cc.symm.trans this)
    refine ⟨Check02.aff q p × C k, inferInstance, ?_, fun hcyc => ?_⟩
    · rw [Nat.card_prod, Check02.card_aff, cc, card_C]
    · obtain ⟨a, b, hab⟩ := Check02.not_comm_aff q p c hc fun e => hne (Subtype.ext e)
      exact hab (congrArg Prod.fst (IsCyclic.commGroup.mul_comm (a, (1 : C k)) (b, 1)))

/-- For a positive number `n` there is only one group with `n` elements exactly if `n` and `φ(n)` have no
common divisor except `1`, and exactly if every group with `n` elements is cyclic. -/
theorem criterion {n : ℕ} (h0 : n ≠ 0) :
    (n.gcd n.totient = 1 ↔ Check04.OnlyOne n) ∧
    (n.gcd n.totient = 1 ↔ ∀ (G : Type) [Group G], Nat.card G = n → IsCyclic G) := by
  constructor
  · refine ⟨fun h => Check04.one h0 h, fun h => ?_⟩
    by_contra hc
    obtain ⟨G, _, hG, hn⟩ := second_group h0 hc
    exact Check04.not_one h0 G hG hn h
  · refine ⟨fun h G _ hG => Check04.cyc h0 h G hG, fun h => ?_⟩
    by_contra hc
    obtain ⟨G, _, hG, hn⟩ := second_group h0 hc
    exact hn (h G hG)

/-- `…/common-divisors-with-phi`: the greatest common divisors are `1`, `3`, `1` and `9`, with the values
of `φ` that the explanation gives; `φ(n)` counts the residues modulo `n` that have no common divisor with
`n` except `1`. For every positive `n` the greatest common divisor is `1` exactly if there is only one
group with `n` elements up to isomorphism. The divisibilities named for `57` and `63` hold. -/
theorem common_divisors_with_phi :
    (Nat.gcd 65 (Nat.totient 65) = 1 ∧ Nat.gcd 57 (Nat.totient 57) = 3 ∧
      Nat.gcd 85 (Nat.totient 85) = 1 ∧ Nat.gcd 63 (Nat.totient 63) = 9) ∧
    (Nat.totient 65 = 4 * 12 ∧ Nat.totient 57 = 2 * 18 ∧ Nat.totient 85 = 4 * 16 ∧
      Nat.totient 63 = 6 * 6) ∧
    (∀ n : ℕ, n ≠ 0 → Nat.totient n = Nat.card {a : ZMod n // a.val.Coprime n}) ∧
    (∀ n : ℕ, n ≠ 0 → (n.gcd n.totient = 1 ↔ Check04.OnlyOne n)) ∧
    (3 ∣ 57 ∧ 19 ∣ 57 ∧ 3 ∣ 19 - 1 ∧ 3 ^ 2 ∣ 63 ∧ 7 ∣ 63 ∧ 3 ∣ 7 - 1) := by
  refine ⟨by decide +kernel, by decide +kernel, fun n h0 => ?_, fun n h0 => (criterion h0).1,
    by norm_num⟩
  have : NeZero n := ⟨h0⟩
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ZMod.unitsEquivCoprime

/-- `…/three-prime-factors`: every group with `435` or `1001` elements is cyclic, and for `165`, `147` and
`273` there is a group that is not. The numbers have the factors shown, these factors are primes, and the
divisibilities of the explanation hold. -/
theorem three_prime_factors :
    ((∀ (G : Type*) [Group G], Nat.card G = 435 → IsCyclic G) ∧
      (∃ (G : Type) (_ : Group G), Nat.card G = 165 ∧ ¬ IsCyclic G) ∧
      (∀ (G : Type*) [Group G], Nat.card G = 1001 → IsCyclic G) ∧
      (∃ (G : Type) (_ : Group G), Nat.card G = 147 ∧ ¬ IsCyclic G) ∧
      (∃ (G : Type) (_ : Group G), Nat.card G = 273 ∧ ¬ IsCyclic G)) ∧
    (435 = 3 * 5 * 29 ∧ 165 = 3 * 5 * 11 ∧ 1001 = 7 * 11 * 13 ∧ 147 = 3 * 7 ^ 2 ∧
      273 = 3 * 7 * 13 ∧ ∀ p ∈ [3, 5, 7, 11, 13, 29], Nat.Prime p) ∧
    (∀ p ∈ [3, 5, 29], ∀ q ∈ [3, 5, 29], ¬ p ∣ q - 1) ∧
    (∀ p ∈ [7, 11, 13], ∀ q ∈ [7, 11, 13], ¬ p ∣ q - 1) ∧
    (5 ∣ 11 - 1 ∧ 7 ^ 2 ∣ 147 ∧ 3 ∣ 7 - 1 ∧ 3 ∣ 13 - 1) :=
  ⟨⟨fun G _ => Check04.cyc (by norm_num) (by decide +kernel) G,
      second_group (by norm_num) (by decide +kernel),
      fun G _ => Check04.cyc (by norm_num) (by decide +kernel) G,
      second_group (by norm_num) (by decide +kernel),
      second_group (by norm_num) (by decide +kernel)⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by decide, by decide, by norm_num⟩

/-- The groups with `p ^ 2` elements, for a prime `p`. -/
theorem squares (p : ℕ) (hp : p.Prime) :
    (∀ (G : Type*) [Group G], Nat.card G = p ^ 2 → (∀ x y : G, x * y = y * x) ∧
      (Nonempty (G ≃* C (p ^ 2)) ∨ Nonempty (G ≃* C p × C p))) ∧
    Nat.card (C (p ^ 2)) = p ^ 2 ∧ Nat.card (C p × C p) = p ^ 2 ∧ IsCyclic (C (p ^ 2)) ∧
    ¬ IsCyclic (C p × C p) ∧ (∀ x : C p × C p, x ^ p = 1) ∧
    ¬ Nonempty (C (p ^ 2) ≃* C p × C p) := by
  have := Fact.mk hp
  have nc : ¬ IsCyclic (C p × C p) := by
    rw [cyclic_prod_iff, card_C, Nat.coprime_self]
    exact hp.one_lt.ne'
  refine ⟨fun G _ hG => ⟨(IsPGroup.commGroupOfCardEqPrimeSq hG).mul_comm, order_sq hp hG⟩,
    card_C _, by rw [Nat.card_prod, card_C, pow_two], inferInstance, nc,
    fun x => Prod.ext (pow_C p x.1) (pow_C p x.2), fun ⟨e⟩ => nc ?_⟩
  exact isCyclic_of_surjective e e.surjective

/-- `…/commutative-is-weaker`: the answer is no. For `n = 4`, and for the square `p ^ 2` of any prime, every
group with that many elements is commutative, and there are exactly two of them: the cyclic one, and
`C p × C p`, in which every `p`-th power is `e` (for `4`, every square). -/
theorem commutative_is_weaker :
    (¬ ∀ n : ℕ, (∀ (G : Type) [Group G], Nat.card G = n → ∀ x y : G, x * y = y * x) →
      Check04.OnlyOne n) ∧
    (∀ p : ℕ, p.Prime →
      (∀ (G : Type*) [Group G], Nat.card G = p ^ 2 → (∀ x y : G, x * y = y * x) ∧
        (Nonempty (G ≃* C (p ^ 2)) ∨ Nonempty (G ≃* C p × C p))) ∧
      Nat.card (C (p ^ 2)) = p ^ 2 ∧ Nat.card (C p × C p) = p ^ 2 ∧ IsCyclic (C (p ^ 2)) ∧
      ¬ IsCyclic (C p × C p) ∧ (∀ x : C p × C p, x ^ p = 1) ∧
      ¬ Nonempty (C (p ^ 2) ≃* C p × C p)) := by
  refine ⟨fun h => ?_, squares⟩
  obtain ⟨h1, h2, h3, -, -, -, h4⟩ := squares 2 Nat.prime_two
  exact h4 (h (2 ^ 2) (fun G _ hG => (h1 G hG).1) _ _ h2 h3)

/-- Claim `m1` of the reading. Let `n` be positive, let every group with `n` elements be cyclic, and let
`d` divide `n`. Then every group `D` with `d` elements is cyclic. The proof is the one of the text: the
product of `D` with a cyclic group with `n / d` elements has `n` elements, so it is cyclic, and `D` is
isomorphic to its subgroup of the pairs `(x, e)`. -/
theorem claim_divisors.{u} (n d : ℕ) (_ : 0 < n)
    (h : ∀ (G : Type u) [Group G], Nat.card G = n → IsCyclic G) (hd : d ∣ n) :
    ∀ (D : Type u) [Group D], Nat.card D = d → IsCyclic D := by
  intro D _ hD
  have := h (D × C (n / d)) (by rw [Nat.card_prod, hD, card_C, Nat.mul_div_cancel' hd])
  exact isCyclic_of_injective (MonoidHom.inl D (C (n / d))) fun x y e => congrArg Prod.fst e

/-! ### Conjugates of a subgroup -/

section Conjugates

variable {G : Type*} [Group G]

/-- The conjugate `g M g⁻¹`. -/
def conj (g : G) (M : Subgroup G) : Subgroup G := M.map (MulAut.conj g).toMonoidHom

theorem mem_conj {g x : G} {M : Subgroup G} : x ∈ conj g M ↔ g⁻¹ * x * g ∈ M := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- The set of the conjugates of `M`. -/
def conjugates (M : Subgroup G) : Set (Subgroup G) := {K | ∃ g : G, K = conj g M}

/-- The elements other than `e` that the conjugates of `M` contain together. -/
def swept (M : Subgroup G) : Set G := {x | x ≠ 1 ∧ ∃ K ∈ conjugates M, x ∈ K}

/-- The two suppositions of the drill: `g M g⁻¹ = M` holds only for `g` in `M`, and any two different
conjugates of `M` have only `e` in common. -/
structure Apart (M : Subgroup G) : Prop where
  self : ∀ g : G, conj g M = M → g ∈ M
  meet : ∀ K ∈ conjugates M, ∀ L ∈ conjugates M, K ≠ L → K ⊓ L = ⊥

theorem conj_mul (g h : G) (M : Subgroup G) : conj (g * h) M = conj g (conj h M) := by
  ext x; simp only [mem_conj]; group

theorem conj_eq_iff {M : Subgroup G} (hM : ∀ g : G, conj g M = M → g ∈ M) (g h : G) :
    conj g M = conj h M ↔ g⁻¹ * h ∈ M := by
  constructor
  · intro e
    refine hM _ ?_
    rw [conj_mul, ← e, ← conj_mul, inv_mul_cancel]
    ext x; simp [mem_conj]
  · intro m
    ext x
    rw [mem_conj, mem_conj]
    have e : h⁻¹ * x * h = (g⁻¹ * h)⁻¹ * (g⁻¹ * x * g) * (g⁻¹ * h) := by group
    rw [e, Subgroup.mul_mem_cancel_right _ m, Subgroup.mul_mem_cancel_left _ (inv_mem m)]

/-- One conjugate for each left coset of `M`. -/
theorem card_conjugates {M : Subgroup G} (hM : ∀ g : G, conj g M = M → g ∈ M) :
    Nat.card (conjugates M) = M.index := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun q : G ⧸ M => (⟨conj q.out M, q.out, rfl⟩ : conjugates M)) ⟨fun q r h => ?_, ?_⟩)
  · rw [← q.out_eq', ← r.out_eq']
    exact QuotientGroup.eq.mpr ((conj_eq_iff hM _ _).mp (congrArg Subtype.val h))
  · rintro ⟨_, g, rfl⟩
    refine ⟨g, Subtype.ext ((conj_eq_iff hM _ _).mpr ?_)⟩
    exact QuotientGroup.eq.mp (Quotient.out_eq' (g : G ⧸ M))

/-- Each conjugate has the `m - 1` elements other than `e` for itself. -/
theorem card_swept [Finite G] {M : Subgroup G} (h : Apart M) :
    Nat.card (swept M) = M.index * (Nat.card M - 1) := by
  have ne (g y : G) (hy : y ≠ 1) : g * y * g⁻¹ ≠ 1 := fun e => hy (by
    simpa using e)
  have key : Nat.card ((G ⧸ M) × {y : M // y ≠ 1}) = Nat.card (swept M) := by
    refine Nat.card_congr (Equiv.ofBijective (fun p => (⟨p.1.out * p.2.1 * p.1.out⁻¹,
      ne _ _ fun e => p.2.2 (Subtype.ext e), _, ⟨p.1.out, rfl⟩, mem_conj.mpr (by
        simp [mul_assoc])⟩ : swept M)) ⟨?_, ?_⟩)
    · rintro ⟨q, ⟨y, hy⟩, hy1⟩ ⟨r, ⟨z, hz⟩, hz1⟩ e
      have e : q.out * y * q.out⁻¹ = r.out * z * r.out⁻¹ := congrArg Subtype.val e
      have hq : conj q.out M = conj r.out M := by
        by_contra hne
        have := h.meet _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
        refine ne q.out y (fun e => hy1 (Subtype.ext e)) ?_
        rw [← Subgroup.mem_bot, ← this]
        refine ⟨mem_conj.mpr (by simpa [mul_assoc] using hy), mem_conj.mpr ?_⟩
        rw [e]; simpa [mul_assoc] using hz
      have : q = r := by
        rw [← q.out_eq', ← r.out_eq']
        exact QuotientGroup.eq.mpr ((conj_eq_iff h.self _ _).mp hq)
      subst this
      have : y = z := by simpa using e
      subst this
      rfl
    · rintro ⟨x, hx, _, ⟨g, rfl⟩, hg⟩
      let q : G ⧸ M := g
      have hq : conj q.out M = conj g M := (conj_eq_iff h.self _ _).mpr
        (QuotientGroup.eq.mp (Quotient.out_eq' (g : G ⧸ M)))
      rw [← hq] at hg
      refine ⟨(q, ⟨⟨_, mem_conj.mp hg⟩, fun e => hx ?_⟩), Subtype.ext ?_⟩
      · have e := congrArg Subtype.val e
        have e : q.out⁻¹ * x * q.out = 1 := e
        have : x = q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ := by group
        rw [this, e]; simp
      · change q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ = x
        group
  rw [← key, Nat.card_prod]
  congr 1
  let _ := Fintype.ofFinite M
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card]

/-- The count of the drill, for every group with `n` elements and every such subgroup with `m`. -/
theorem count [Finite G] {M : Subgroup G} (h : Apart M) {n m : ℕ} (hn : Nat.card G = n)
    (hm : Nat.card M = m) :
    Nat.card (conjugates M) = n / m ∧ Nat.card (swept M) = n / m * (m - 1) ∧
      Nat.card (swept M) = n - n / m ∧ (2 ≤ m → n ≤ 2 * Nat.card (swept M)) := by
  have m0 : 0 < m := hm ▸ Nat.card_pos
  have hi : M.index * m = n := by rw [← hm, ← hn, M.index_mul_card]
  have hd : n / m = M.index := by rw [← hi, Nat.mul_div_cancel _ m0]
  have hs := card_swept h
  rw [hm] at hs
  refine ⟨by rw [card_conjugates h.self, hd], by rw [hs, hd], ?_, fun h2 => ?_⟩
  · rw [hs, hd, Nat.mul_sub, mul_one, hi]
  · rw [hs, ← hi]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have : k + 2 - 1 = k + 1 := by omega
    rw [this]
    nlinarith [Nat.zero_le (M.index * k)]

/-- There is no room for two such families that have only `e` in common. -/
theorem no_room [Finite G] {M L : Subgroup G} (hM : Apart M) (hL : Apart L) (m2 : 2 ≤ Nat.card M)
    (l2 : 2 ≤ Nat.card L) : ¬ Disjoint (swept M) (swept L) := by
  intro d
  have h1 := (count hM rfl rfl).2.2.2 m2
  have h2 := (count hL rfl rfl).2.2.2 l2
  rw [Nat.card_coe_set_eq] at h1 h2
  have h3 := Set.ncard_union_eq d
  have h4 : swept M ∪ swept L ⊆ {1}ᶜ := by
    rintro x (h | h) <;> exact h.1
  have h5 := Set.ncard_le_ncard h4
  have h6 := Set.ncard_add_ncard_compl ({1} : Set G)
  rw [Set.ncard_singleton] at h6
  omega

/-- What the suppositions force: each prime factor of `m` divides `n / m - 1`. An element of `M` of order
`p` permutes the left cosets of `M`, and it leaves only `M` itself in place. -/
theorem index_condition [Finite G] {M : Subgroup G} (h : Apart M) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card M) : M.index % p = 1 := by
  have := Fact.mk hp
  obtain ⟨⟨x, hx⟩, ox⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [Subgroup.orderOf_mk] at ox
  have pg : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ox, pow_one])
  have c := pg.card_modEq_card_fixedPoints (G ⧸ M)
  have one : Nat.card (MulAction.fixedPoints (Subgroup.zpowers x) (G ⧸ M)) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨((1 : G) : G ⧸ M), ?_⟩, ?_⟩
    · rintro ⟨y, hy⟩
      change ((y * 1 : G) : G ⧸ M) = _
      rw [eq_comm, QuotientGroup.eq]
      simpa using (Subgroup.zpowers_le.mpr hx) hy
    · rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine Subtype.ext ?_
      have e : ((x * g : G) : G ⧸ M) = g := hq ⟨x, Subgroup.mem_zpowers x⟩
      have hg : x ∈ conj g M := by
        rw [mem_conj, mul_assoc]; exact QuotientGroup.eq.mp e.symm
      have h1 : x ∈ conj 1 M := by simpa [mem_conj] using hx
      have : conj 1 M = conj g M := by
        by_contra hne
        have hb := h.meet _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
        have : x ∈ (⊥ : Subgroup G) := hb ▸ ⟨h1, hg⟩
        rw [Subgroup.mem_bot] at this
        rw [this, orderOf_one] at ox
        exact hp.one_lt.ne ox
      exact ((QuotientGroup.eq.mpr ((conj_eq_iff h.self _ _).mp this))).symm
  rw [one, ← Subgroup.index_eq_card] at c
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at c

/-- If only `e` leaves two points in place, the elements that leave one point in place form such a
subgroup, provided there are any besides `e`. -/
theorem apart_stabilizer {X : Type*} [MulAction G X] (a : X)
    (two : ∀ (g : G) (b c : X), b ≠ c → g • b = b → g • c = c → g = 1)
    (nt : MulAction.stabilizer G a ≠ ⊥) : Apart (MulAction.stabilizer G a) := by
  have hc (g : G) : conj g (MulAction.stabilizer G a) = MulAction.stabilizer G (g • a) :=
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj g a).symm
  have disj (b c : X) (h : b ≠ c) : MulAction.stabilizer G b ⊓ MulAction.stabilizer G c = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun x hx => two x b c h hx.1 hx.2
  constructor
  · intro g hg
    by_contra hne
    have := disj a (g • a) fun e => hne e.symm
    rw [← hc, hg, inf_idem] at this
    exact nt this
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
    rw [hc, hc] at hne ⊢
    exact disj _ _ fun e => hne (by rw [e])

end Conjugates

/-- The maps `x ↦ c x + d` modulo a prime `q` with `c ^ k = 1`, for a divisor `k ≥ 2` of `q - 1`: they are
`k q` in number, and those that leave `0` in place are such a subgroup, with `k` elements. -/
theorem affine_occurs (q k : ℕ) [Fact q.Prime] [NeZero k] (hk : 2 ≤ k)
    (hc : Nat.card {c : ZMod q // c ^ k = 1} = k) :
    ∃ (G : Type) (_ : Group G) (M : Subgroup G), Nat.card G = k * q ∧ Nat.card M = k ∧ Apart M := by
  have cG : Nat.card (Check02.aff q k) = k * q := by rw [Check02.card_aff, hc]
  have tr (b : ZMod q) : ∃ g : Check02.aff q k, g • (0 : ZMod q) = b :=
    ⟨Check02.mk q k 1 b (one_pow k), by change 1 * (0 : ZMod q) + b = b; ring⟩
  have : MulAction.IsPretransitive (Check02.aff q k) (ZMod q) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := tr x
    obtain ⟨h, rfl⟩ := tr y
    exact ⟨h * g⁻¹, by simp [mul_smul]⟩
  have cM : Nat.card (MulAction.stabilizer (Check02.aff q k) (0 : ZMod q)) = k := by
    have h1 := (MulAction.stabilizer (Check02.aff q k) (0 : ZMod q)).card_mul_index
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_zmod, cG] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.Prime.pos Fact.out) h1
  refine ⟨Check02.aff q k, inferInstance, _, cG, cM, apart_stabilizer 0 ?_ fun h => ?_⟩
  · rintro ⟨g, c, d, h1, hg⟩ x y hxy hx hy
    have hx : c * x + d = x := (hg x).symm.trans hx
    have hy : c * y + d = y := (hg y).symm.trans hy
    have e : (c - 1) * (x - y) = 0 := by linear_combination hx - hy
    have c1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hxy))
    have d0 : d = 0 := by rw [c1] at hx; linear_combination hx
    exact Subtype.ext (Equiv.ext fun z => by rw [hg, c1, d0]; simp)
  · rw [h, Subgroup.card_bot] at cM
    omega

/-- The even permutations of four things, and those that leave one thing in place. -/
theorem alternating_occurs :
    ∃ (G : Type) (_ : Group G) (M : Subgroup G), Nat.card G = 12 ∧ Nat.card M = 3 ∧ Apart M := by
  have cM : Nat.card (MulAction.stabilizer (alternatingGroup (Fin 4)) (0 : Fin 4)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨alternatingGroup (Fin 4), inferInstance, _, ?_, cM, apart_stabilizer 0
    (by decide +kernel) fun h => ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [h, Subgroup.card_bot] at cM
    omega

/-- Each prime factor of `m` divides `n / m - 1`. -/
theorem prime_condition (G : Type*) [Group G] (M : Subgroup G) (n m : ℕ) (h0 : 0 < n)
    (hn : Nat.card G = n) (hm : Nat.card M = m) (h : Apart M) (p : ℕ) (hp : p.Prime) (hd : p ∣ m) :
    p ∣ n / m - 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h1 := index_condition h hp (hm ▸ hd)
  have h2 : M.index * m = n := by rw [← hm, ← hn, M.index_mul_card]
  have h3 : n / m = M.index := by rw [← h2, Nat.mul_div_cancel _ (hm ▸ Nat.card_pos)]
  rw [h3]
  exact ⟨M.index / p, by have := Nat.div_add_mod M.index p; omega⟩

instance fact_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `…/room-for-conjugates`. Let a group have `n` elements and let `M` be a subgroup with `m` elements,
such that `g M g⁻¹ = M` holds only for `g` in `M` and any two different conjugates have only `e` in common.
Then `M` has `n / m` conjugates, together they contain `n / m * (m - 1) = n - n / m` elements other than
`e`, for `m ≥ 2` this is at least half of `n`, and two such families always share an element other than `e`.
For the four pairs of the drill, `21, 3`, `12, 3`, `20, 4` and `42, 6`, this gives `14`, `8`, `15` and `35`,
and all four occur.

Not in the drill: for `72`, `6` the formula would give `60`, but no group with `72` elements has such a
subgroup with `6` elements, since each prime factor of `m` divides `n / m - 1`, and `2` does not divide
`11`. -/
theorem room_for_conjugates :
    (∀ (G : Type*) [Group G] (M : Subgroup G) (n m : ℕ), 0 < n → Nat.card G = n → Nat.card M = m →
      Apart M →
      Nat.card (conjugates M) = n / m ∧ Nat.card (swept M) = n / m * (m - 1) ∧
        Nat.card (swept M) = n - n / m ∧ (2 ≤ m → n ≤ 2 * Nat.card (swept M)) ∧
        (∀ p : ℕ, p.Prime → p ∣ m → p ∣ n / m - 1)) ∧
    (∀ (G : Type*) [Group G] (M : Subgroup G), Apart M →
      (Nat.card G = 21 → Nat.card M = 3 → Nat.card (swept M) = 14) ∧
      (Nat.card G = 12 → Nat.card M = 3 → Nat.card (swept M) = 8) ∧
      (Nat.card G = 20 → Nat.card M = 4 → Nat.card (swept M) = 15) ∧
      (Nat.card G = 72 → Nat.card M = 6 → Nat.card (swept M) = 60) ∧
      (Nat.card G = 42 → Nat.card M = 6 → Nat.card (swept M) = 35)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (M L : Subgroup G), Apart M → Apart L → 2 ≤ Nat.card M →
      2 ≤ Nat.card L → ∃ x : G, x ∈ swept M ∧ x ∈ swept L) ∧
    (∃ (G : Type) (_ : Group G) (M : Subgroup G), Nat.card G = 21 ∧ Nat.card M = 3 ∧ Apart M) ∧
    (∃ (G : Type) (_ : Group G) (M : Subgroup G), Nat.card G = 12 ∧ Nat.card M = 3 ∧ Apart M) ∧
    (∃ (G : Type) (_ : Group G) (M : Subgroup G), Nat.card G = 20 ∧ Nat.card M = 4 ∧ Apart M) ∧
    (∃ (G : Type) (_ : Group G) (M : Subgroup G), Nat.card G = 42 ∧ Nat.card M = 6 ∧ Apart M) ∧
    (∀ (G : Type*) [Group G] (M : Subgroup G), Nat.card G = 72 → Nat.card M = 6 → ¬ Apart M) := by
  refine ⟨fun G _ M n m h0 hn hm h => ?_, fun G _ M h => ?_, fun G _ _ M L hM hL m2 l2 => ?_,
    ?_, alternating_occurs, ?_, ?_, fun G _ M hG hM h => ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := count h hn hm
    exact ⟨h1, h2, h3, h4, prime_condition G M n m h0 hn hm h⟩
  · have go (n m : ℕ) (h0 : 0 < n) (hG : Nat.card G = n) (hM : Nat.card M = m) :
        Nat.card (swept M) = n - n / m := by
      have : Finite G := Nat.finite_of_card_ne_zero (by omega)
      exact (count h hG hM).2.2.1
    exact ⟨go 21 3 (by norm_num), go 12 3 (by norm_num), go 20 4 (by norm_num),
      go 72 6 (by norm_num), go 42 6 (by norm_num)⟩
  · exact Set.not_disjoint_iff.mp (no_room hM hL m2 l2)
  · exact affine_occurs 7 3 (by norm_num) (by rw [Nat.card_eq_fintype_card]; decide)
  · exact affine_occurs 5 4 (by norm_num) (by rw [Nat.card_eq_fintype_card]; decide)
  · exact affine_occurs 7 6 (by norm_num) (by rw [Nat.card_eq_fintype_card]; decide)
  · have := prime_condition G M 72 6 (by norm_num) hG hM h 2 Nat.prime_two (by norm_num)
    norm_num at this

/-! ### The proof without the condition on the order -/

/-- The supposition of the drill: `G` is finite with more than one element, every subgroup except perhaps
`G` is cyclic, and only `e` commutes with all elements. -/
structure Supposed (G : Type*) [Group G] : Prop where
  finite : Finite G
  nontrivial : Nontrivial G
  cyclic : ∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H
  centre : ∀ x : G, (∀ g : G, x * g = g * x) → x = 1

section Supposed

variable {G : Type*} [Group G]

theorem Supposed.not_comm (h : Supposed G) : ¬ ∀ x y : G, x * y = y * x := fun hc => by
  have := h.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (h.centre x (hc x))

theorem Supposed.not_cyclic (h : Supposed G) : ¬ IsCyclic G := fun _ =>
  h.not_comm IsCyclic.commGroup.mul_comm

theorem Supposed.exists_maximal (h : Supposed G) (g : G) :
    ∃ M : Subgroup G, IsCoatom M ∧ g ∈ M := by
  have := h.finite
  rcases eq_top_or_exists_le_coatom (Subgroup.zpowers g) with e | ⟨M, hM, hle⟩
  · exact absurd ⟨g, (Subgroup.eq_top_iff' _).mp e⟩ h.not_cyclic
  · exact ⟨M, hM, hle (Subgroup.mem_zpowers g)⟩

theorem Supposed.comm_of (h : Supposed G) {M : Subgroup G} (hM : IsCoatom M) {x y : G} (hx : x ∈ M)
    (hy : y ∈ M) : x * y = y * x := by
  have := h.cyclic M hM.1
  exact congrArg Subtype.val ((IsCyclic.commGroup (α := M)).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)

theorem sup_top {M L : Subgroup G} (hM : IsCoatom M) (hL : IsCoatom L) (ne : M ≠ L) :
    M ⊔ L = ⊤ := by
  refine hM.2 _ (lt_of_le_of_ne le_sup_left fun e => ne ?_)
  have hle : L ≤ M := e ▸ le_sup_right
  exact (hL.le_iff.mp hle).resolve_left hM.1

theorem Supposed.meet (h : Supposed G) {M L : Subgroup G} (hM : IsCoatom M) (hL : IsCoatom L)
    (ne : M ≠ L) {x : G} (hx : x ∈ M) (hx' : x ∈ L) : x = 1 := by
  refine h.centre x fun g => ?_
  have hle : M ⊔ L ≤ Subgroup.centralizer {x} := sup_le
    (fun y hy => Subgroup.mem_centralizer_singleton_iff.mpr (h.comm_of hM hy hx))
    (fun y hy => Subgroup.mem_centralizer_singleton_iff.mpr (h.comm_of hL hy hx'))
  rw [sup_top hM hL ne] at hle
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))).symm

theorem coatom_conj {M : Subgroup G} (hM : IsCoatom M) (g : G) : IsCoatom (conj g M) :=
  (OrderIso.isCoatom_iff (MulAut.conj g).mapSubgroup M).mpr hM

/-- In a group as supposed, a maximal subgroup that is not normal satisfies the suppositions of the count:
it is its own normaliser, and different conjugates have only `e` in common, by the lemma on two maximal
subgroups. Without `Supposed G` the second part can fail. -/
theorem Supposed.apart (h : Supposed G) {M : Subgroup G} (hM : IsCoatom M) (hn : ¬ M.Normal) :
    Apart M := by
  constructor
  · intro g hg
    by_contra hgM
    have hle : M ≤ Subgroup.normalizer (M : Set G) := Subgroup.le_normalizer
    have hgN : g ∈ Subgroup.normalizer (M : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro y
      have e : g * y * g⁻¹ ∈ conj g M ↔ y ∈ M := by rw [mem_conj]; simp [mul_assoc]
      rw [hg] at e
      exact e.symm
    exact hn (Subgroup.normalizer_eq_top_iff.mp
      (hM.2 _ (lt_of_le_of_ne hle fun e => hgM (e ▸ hgN))))
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ ne
    exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
      h.meet (coatom_conj hM g) (coatom_conj hM g') ne hx.1 hx.2

theorem Supposed.two_le (h : Supposed G) {M : Subgroup G} (hn : ¬ M.Normal) : 2 ≤ Nat.card M := by
  have := h.finite
  have h0 : 0 < Nat.card M := Nat.card_pos
  have h1 : Nat.card M ≠ 1 := fun e => hn (Subgroup.card_eq_one.mp e ▸ inferInstance)
  omega

/-- The last line of the proof: if no maximal subgroup is normal, there are too many elements. -/
theorem Supposed.too_much (h : Supposed G) (hn : ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal) :
    False := by
  have := h.finite
  obtain ⟨M, hM, -⟩ := h.exists_maximal 1
  have aM := h.apart hM (hn M hM)
  have two := h.two_le (hn M hM)
  obtain ⟨g, g1, hg⟩ : ∃ g : G, g ≠ 1 ∧ g ∉ swept M := by
    by_contra! all
    have e : swept M = {1}ᶜ := Set.Subset.antisymm (fun x hx => hx.1) fun x hx => all x hx
    have h6 := Set.ncard_add_ncard_compl ({1} : Set G)
    have h7 := (count aM rfl rfl).2.2.1
    rw [Nat.card_coe_set_eq, e] at h7
    rw [Set.ncard_singleton] at h6
    have hi := M.index_mul_card
    have h8 : Nat.card G / Nat.card M = M.index :=
      Nat.div_eq_of_eq_mul_left Nat.card_pos hi.symm
    have h9 : M.index ≠ 1 := fun e => hM.1 (Subgroup.index_eq_one.mp e)
    have h10 : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have h11 : M.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos M.index_dvd_card
    omega
  obtain ⟨L, hL, hgL⟩ := h.exists_maximal g
  refine no_room aM (h.apart hL (hn L hL)) two (h.two_le (hn L hL)) ?_
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨x1, _, ⟨a, rfl⟩, ha⟩ ⟨-, _, ⟨b, rfl⟩, hb⟩
  have e : conj a M = conj b L := by
    by_contra ne
    exact x1 (h.meet (coatom_conj hM a) (coatom_conj hL b) ne ha hb)
  refine hg ⟨g1, conj (b⁻¹ * a) M, ⟨_, rfl⟩, ?_⟩
  rw [conj_mul, e, ← conj_mul, inv_mul_cancel]
  simpa [mem_conj] using hgL

end Supposed

/-- The permutations of three things. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

theorem card_S₃ : Nat.card S₃ = 6 := by simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl

theorem S₃_supposed : Supposed S₃ := by
  refine ⟨inferInstance, inferInstance, fun H hH => ?_, by decide⟩
  have hd := H.card_subgroup_dvd_card
  rw [card_S₃] at hd
  have h6 : Nat.card H ≠ 6 := fun e => hH (Subgroup.eq_top_of_card_eq _ (e.trans card_S₃.symm))
  have hle := Nat.le_of_dvd (by norm_num) hd
  have two : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have three : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
    generalize Nat.card H = k at hd h6 hle
    interval_cases k <;> simp_all
  rcases this with e | e | e
  · rw [Subgroup.card_eq_one.mp e]; infer_instance
  · exact isCyclic_of_prime_card e
  · exact isCyclic_of_prime_card e

/-- `…/without-the-condition`: the first line that does not follow is line `2`. For every group as supposed:
it is not commutative and not cyclic, each element lies in a maximal subgroup, and every maximal subgroup is
cyclic (line `0`); an `x` in two different maximal subgroups commutes with all elements of both, these
generate `G`, and `x = e` (line `1`). Line `2` fails for the permutations of three things: they are as
supposed, and the three that move all things or none form a maximal subgroup that is normal and has one
conjugate, not `6 / 3`. So the claim is false too. The rest follows: a maximal subgroup that is not normal
has `n / m` conjugates, and if no maximal subgroup is normal, there is a contradiction (line `3`). If the
order `n` has no common divisor with `φ(n)` except `1`, no group is as supposed, and `6` is not such an
`n`. -/
theorem without_the_condition :
    (∀ (G : Type*) [Group G], Supposed G →
      ((¬ ∀ x y : G, x * y = y * x) ∧ ¬ IsCyclic G ∧
        (∀ g : G, ∃ M : Subgroup G, IsCoatom M ∧ g ∈ M) ∧
        ∀ M : Subgroup G, IsCoatom M → IsCyclic M) ∧
      (∀ M L : Subgroup G, IsCoatom M → IsCoatom L → M ≠ L → M ⊔ L = ⊤ ∧ ∀ x ∈ M, x ∈ L →
        (∀ y ∈ M, x * y = y * x) ∧ (∀ y ∈ L, x * y = y * x) ∧ x = 1)) ∧
    (¬ ∀ (G : Type) [Group G], Supposed G → ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal) ∧
    (Supposed S₃ ∧ IsCoatom (alternatingGroup (Fin 3)) ∧ (alternatingGroup (Fin 3)).Normal ∧
      (∀ s : S₃, s ∈ alternatingGroup (Fin 3) ↔ s = 1 ∨ ∀ i, s i ≠ i) ∧
      Nat.card (alternatingGroup (Fin 3)) = 3 ∧ Nat.card S₃ = 6 ∧
      Nat.card (conjugates (alternatingGroup (Fin 3))) = 1) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
      (∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H) → ∃ x : G, x ≠ 1 ∧ ∀ g : G, x * g = g * x) ∧
    (∀ (G : Type*) [Group G], Supposed G →
      (∀ M : Subgroup G, IsCoatom M → ¬ M.Normal →
        Nat.card (conjugates M) = Nat.card G / Nat.card M) ∧
      ((∀ M : Subgroup G, IsCoatom M → ¬ M.Normal) → False) ∧
      Nat.gcd (Nat.card G) (Nat.card G).totient ≠ 1) ∧
    Nat.gcd 6 (Nat.totient 6) ≠ 1 := by
  have cA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have iA : (alternatingGroup (Fin 3)).index = 2 := by
    have := (alternatingGroup (Fin 3)).index_mul_card
    rw [cA, card_S₃] at this
    omega
  have coA : IsCoatom (alternatingGroup (Fin 3)) := Subgroup.isCoatom_of_index_prime (by
    rw [iA]; norm_num)
  have nA : (alternatingGroup (Fin 3)).Normal := inferInstance
  refine ⟨fun G _ h => ⟨⟨h.not_comm, h.not_cyclic, h.exists_maximal, fun M hM => h.cyclic M hM.1⟩,
      fun M L hM hL ne => ⟨sup_top hM hL ne, fun x hx hx' => ⟨fun y hy => h.comm_of hM hx hy,
        fun y hy => h.comm_of hL hx' hy, h.meet hM hL ne hx hx'⟩⟩⟩,
    fun h => h S₃ S₃_supposed _ coA nA,
    ⟨S₃_supposed, coA, nA, by simp only [Equiv.Perm.mem_alternatingGroup]; decide +kernel, cA, card_S₃, ?_⟩, fun h => ?_, fun G _ h => ?_,
    by decide +kernel⟩
  · have : conjugates (alternatingGroup (Fin 3)) = {alternatingGroup (Fin 3)} := by
      ext K
      constructor
      · rintro ⟨g, rfl⟩
        exact Subgroup.Normal.map_conj_eq _ g
      · rintro rfl
        exact ⟨1, by ext; simp [mem_conj]⟩
    rw [this]; simp
  · obtain ⟨x, hx, hc⟩ := h S₃ S₃_supposed.cyclic
    exact hx (S₃_supposed.centre x hc)
  · have := h.finite
    refine ⟨fun M hM hn => (count (h.apart hM hn) rfl rfl).1, h.too_much, fun e => ?_⟩
    exact h.not_cyclic (Check01.cyclic_of_coprime_totient e)

end Arche.Drills.Items.OnlyOneGroup
