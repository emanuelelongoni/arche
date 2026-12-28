import Arche.Lessons.Astra.ClassificationListUpTo1.Assembly
import Arche.Lessons.Astra.ClassificationOrder1.Largest
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral
import Arche.Lessons.Catalogue.Sylow.OrderTwelve
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

/-!
Witnesses of false claims in the classification cluster.
-/

namespace Arche.Lessons.Sol.L7.B17

open Subgroup

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev A4 := alternatingGroup (Fin 4)

lemma card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

/-! ### every element of order 4 inverted -/

lemma abelian_fixes {G : Type*} [CommGroup G] (a b : G) : b * a * b⁻¹ = a := by
  rw [mul_comm b a, mul_inv_cancel_right]

/-- grp.classification.false-every-order-4-element-inverted.witness -/
theorem everyOrderFourInverted :
    (Nat.card (C 4 × C 2) = 8 ∧ (∀ x y : C 4 × C 2, x * y = y * x) ∧
      (let a : C 4 × C 2 := (.ofAdd 1, 1)
       orderOf a = 4 ∧ (∀ b : C 4 × C 2, b * a * b⁻¹ = a) ∧ a⁻¹ = (.ofAdd 3, 1) ∧ a⁻¹ ≠ a)) ∧
    (Nat.card (C 8) = 8 ∧
      (let a : C 8 := .ofAdd 2
       orderOf a = 4 ∧ (∀ b : C 8, b * a * b⁻¹ = a) ∧ a⁻¹ ≠ a)) ∧
    ¬ (∀ (G : Type) [Group G], Nat.card G = 8 → ∀ a : G, orderOf a = 4 →
      ∃ b : G, b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹) ∧
    (Nat.card (C 2 × C 2 × C 2) = 8 ∧ (∀ x y : C 2 × C 2 × C 2, x * y = y * x) ∧
      ∀ x : C 2 × C 2 × C 2, orderOf x ≠ 4) := by
  have h1 : orderOf ((.ofAdd 1, 1) : C 4 × C 2) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]; decide
  have h2 : orderOf (.ofAdd 2 : C 8) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]; decide
  have c8 : Nat.card (C 4 × C 2) = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨c8, fun x y => mul_comm x y, h1, fun b => abelian_fixes _ _, by decide, by decide⟩,
    ⟨by rw [Nat.card_eq_fintype_card]; decide, h2, fun b => abelian_fixes _ _, by decide⟩,
    ?_, by rw [Nat.card_eq_fintype_card]; decide, fun x y => mul_comm x y, ?_⟩
  · intro claim
    obtain ⟨b, _, hb⟩ := claim (C 4 × C 2) c8 _ h1
    rw [abelian_fixes] at hb
    revert hb; decide
  · intro x h
    have : x ^ 2 = 1 := by clear h; revert x; decide
    have := orderOf_dvd_of_pow_eq_one this
    rw [h] at this
    omega

/-! ### exponent three -/

@[ext] structure H3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

instance : Mul H3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One H3 := ⟨⟨0, 0, 0⟩⟩
instance : Inv H3 := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

instance : Group H3 :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine H3.ext (add_assoc _ _ _) (add_assoc _ _ _) ?_
      change x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b
        = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring)
    (fun x => by
      refine H3.ext (zero_add _) (zero_add _) ?_
      change 0 + x.c + 0 * x.b = x.c
      ring)
    (fun x => by
      refine H3.ext (neg_add_cancel _) (neg_add_cancel _) ?_
      change -x.c + x.a * x.b + x.c + -x.a * x.b = 0
      ring)

lemma small_exponent_three {G : Type*} [Group G] [Finite G] (h3 : ∀ x : G, x ^ 3 = 1)
    (lt : Nat.card G < 27) : ∀ x y : G, x * y = y * x := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have primes : ∀ {d : ℕ}, d.Prime → d ∣ Nat.card G → d = 3 := by
    intro d hd hdvd
    have := Fact.mk hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' d hdvd
    have := orderOf_dvd_of_pow_eq_one (h3 x)
    rw [hx] at this
    exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp this
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' primes
  set k := (Nat.card G).primeFactorsList.length with hk
  have klt : k < 3 := by
    by_contra h
    have : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with h | h | h <;> rw [h] at pow
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using pow)).1
    exact fun x y => Subsingleton.elim _ _
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic G := isCyclic_of_prime_card (p := 3) (by simpa using pow)
    let := IsCyclic.commGroup (α := G)
    exact fun x y => mul_comm x y
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) pow).is_comm.comm

/-- grp.classification.false-exponent-three-abelian.witness -/
theorem exponentThreeAbelian :
    Nat.card H3 = 27 ∧ (∀ x : H3, x ^ 3 = 1) ∧
    (⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : H3) ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ ∧
    ¬ (∀ (G : Type) [Group G], (∀ x : G, x ^ 3 = 1) → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ x : G, x ^ 3 = 1) → Nat.card G < 27 →
      ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G], (∀ x : G, x ^ 2 = 1) → ∀ x y : G, x * y = y * x) := by
  have e : ∀ x : H3, x ^ 3 = 1 := by decide
  have ne : (⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : H3) ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by decide
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, e, ne,
    fun claim => ne (claim H3 e _ _), fun G _ _ h lt => small_exponent_three h lt, ?_⟩
  intro G _ h x y
  have inv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h z)
  calc x * y = (x * y)⁻¹ := (inv _).symm
    _ = y * x := by rw [mul_inv_rev, inv, inv]

/-! ### the sieve -/

/-- `d` is a value allowed for `n_p`: `d` divides the part of `n` prime to `p` and is `1` mod `p`. -/
def Allowed (n p d : ℕ) : Prop := d ∣ n / p ^ (n.factorization p) ∧ d % p = 1

def Passes (n : ℕ) : Prop :=
  1 < n ∧ ¬ IsPrimePow n ∧ (¬ ∃ m, Odd m ∧ n = 2 * m) ∧
  (¬ ∃ p, p.Prime ∧ p ∣ n ∧ ∀ d, Allowed n p d → d = 1) ∧
  (¬ ∃ p, p.Prime ∧ p ∣ n ∧ ¬ ∃ d, 1 < d ∧ Allowed n p d ∧ n ∣ d.factorial / 2)

lemma allowed_iff {n p d : ℕ} (_hn : n ≠ 0) (hp : p.Prime) :
    Allowed n p d ↔ d ∣ n ∧ d % p = 1 := by
  refine and_congr_left fun h => ⟨fun hd => hd.trans (Nat.ordCompl_dvd n p), fun hd => ?_⟩
  have nd : ¬ p ∣ d := fun c => by
    rw [Nat.mod_eq_zero_of_dvd c] at h; exact zero_ne_one h
  have co : d.Coprime (p ^ n.factorization p) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr nd))
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hd
  exact co.dvd_of_dvd_mul_left hd

lemma below56 : ∀ n ∈ Finset.range 56, 1 < n →
    (∃ p ∈ Finset.range (n + 1), ∃ k ∈ Finset.range 7, p.Prime ∧ 0 < k ∧ p ^ k = n) ∨ n % 4 = 2 ∨
    (∃ p ∈ Finset.range (n + 1), p.Prime ∧ p ∣ n ∧
      ∀ d ∈ Finset.range (n + 1), d ∣ n → d % p = 1 → d = 1) ∨
    (∃ p ∈ Finset.range (n + 1), p.Prime ∧ p ∣ n ∧
      ∀ d ∈ Finset.range (n + 1), 1 < d → d ∣ n → d % p = 1 → ¬ n ∣ d.factorial / 2) := by
  decide +kernel

lemma not_passes_below (n : ℕ) (lt : n < 56) : ¬ Passes n := by
  rintro ⟨h1, t1, t2, t3, t4⟩
  have n0 : n ≠ 0 := by omega
  have le : ∀ d, d ∣ n → d ∈ Finset.range (n + 1) := fun d h =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h))
  rcases below56 n (Finset.mem_range.mpr lt) h1 with ⟨p, _, k, _, hp, hk, e⟩ | h | ⟨p, _, hp, hd, h⟩ | ⟨p, _, hp, hd, h⟩
  · exact t1 ⟨p, k, hp.prime, hk, e⟩
  · exact t2 ⟨n / 2, Nat.odd_iff.mpr (by omega), by omega⟩
  · refine t3 ⟨p, hp, hd, fun d a => ?_⟩
    rw [allowed_iff n0 hp] at a
    exact h d (le d a.1) a.1 a.2
  · refine t4 ⟨p, hp, hd, fun ⟨d, d1, a, f⟩ => ?_⟩
    rw [allowed_iff n0 hp] at a
    exact h d (le d a.1) d1 a.1 a.2 f

lemma passes56 : Passes 56 := by
  have key : ∀ p, p.Prime → p ∣ 56 → p = 2 ∨ p = 7 := by
    intro p hp h
    have : p < 57 := Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h)
    have : ∀ p < 57, p.Prime → p ∣ 56 → p = 2 ∨ p = 7 := by decide
    exact this p ‹_› hp h
  have a2 : Allowed 56 2 7 := (allowed_iff (by norm_num) Nat.prime_two).mpr (by decide)
  have a7 : Allowed 56 7 8 := (allowed_iff (by norm_num) (by norm_num)).mpr (by decide)
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isPrimePow_nat_iff]
    rintro ⟨p, k, hp, hk, e⟩
    have d2 : (2 : ℕ) ∣ p ^ k := by rw [e]; norm_num
    have d7 : (7 : ℕ) ∣ p ^ k := by rw [e]; norm_num
    have x := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow d2)
    have y := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
      ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow d7)
    omega
  · rintro ⟨m, hm, e⟩
    have := Nat.odd_iff.mp hm
    omega
  · rintro ⟨p, hp, hd, h⟩
    rcases key p hp hd with rfl | rfl
    · exact absurd (h 7 a2) (by norm_num)
    · exact absurd (h 8 a7) (by norm_num)
  · rintro ⟨p, hp, hd, h⟩
    rcases key p hp hd with rfl | rfl
    · exact h ⟨7, by norm_num, a2, by decide⟩
    · exact h ⟨8, by norm_num, a7, by decide⟩

lemma not_simple56 (G : Type*) [Group G] (h : Nat.card G = 56) : ¬ IsSimpleGroup G := by
  intro s
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty.not_fifty_six h

/-- grp.classification.false-filters-suffice.witness -/
theorem filtersSuffice :
    Passes 56 ∧
    (∀ d, Allowed 56 7 d ↔ d = 1 ∨ d = 8) ∧ (∀ d, Allowed 56 2 d ↔ d = 1 ∨ d = 7) ∧
    Nat.factorial 8 / 2 = 20160 ∧ 56 ∣ 20160 ∧ Nat.factorial 7 / 2 = 2520 ∧ 56 ∣ 2520 ∧
    (∀ (G : Type*) [Group G], Nat.card G = 56 → ¬ IsSimpleGroup G) ∧
    ¬ (∀ n, Passes n → ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ IsSimpleGroup G) ∧
    (∀ n < 56, ¬ Passes n) := by
  have v : ∀ (p m a : ℕ), p.Prime → 56 / p ^ (Nat.factorization 56 p) = m → m ∣ 56 →
      (∀ d < 57, (d ∣ m ∧ d % p = 1) ↔ d = 1 ∨ d = a) → a < 57 → 1 < 57 →
      ∀ d, Allowed 56 p d ↔ d = 1 ∨ d = a := by
    intro p m a _ hm m56 h al one d
    unfold Allowed
    rw [hm]
    constructor
    · intro x
      exact (h d (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) (x.1.trans m56)))).mp x
    · rintro (rfl | rfl)
      · exact (h 1 one).mpr (Or.inl rfl)
      · exact (h d al).mpr (Or.inr rfl)
  have f7 : 56 / 7 ^ (Nat.factorization 56 7) = 8 := by
    have : Nat.factorization 56 7 = 1 := by
      rw [show (56 : ℕ) = 7 * 8 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_self (by norm_num),
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [this]; norm_num
  have f2 : 56 / 2 ^ (Nat.factorization 56 2) = 7 := by
    have : Nat.factorization 56 2 = 3 := by
      rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 : ℕ) ∣ 7 by norm_num),
        Finsupp.single_eq_same]
    rw [this]; norm_num
  refine ⟨passes56, v 7 8 8 (by norm_num) f7 (by norm_num) (by decide) (by norm_num) (by norm_num),
    v 2 7 7 Nat.prime_two f2 (by norm_num) (by decide) (by norm_num) (by norm_num),
    by decide, by norm_num, by decide, by norm_num, fun G _ h => not_simple56 G h, ?_,
    not_passes_below⟩
  intro claim
  obtain ⟨G, _, h, s⟩ := claim 56 passes56
  exact not_simple56 G h s

/-! ### 4m with m odd -/

lemma A4_no_index_two : ∀ H : Subgroup A4, H.index ≠ 2 := by
  intro H h
  have sq : ∀ g : A4, g * g ∈ H := fun g => by
    rw [← sq]; exact Subgroup.sq_mem_of_index_two h g
  have le : (Finset.univ.image fun g : A4 => g * g).card ≤ Nat.card H := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => (⟨x.1, ?_⟩ : H)) fun a b e => ?_
    · obtain ⟨g, _, e⟩ := Finset.mem_image.mp x.2
      exact e ▸ sq g
    · exact Subtype.ext (congrArg Subtype.val e :)
  have nine : (Finset.univ.image fun g : A4 => g * g).card = 9 := by decide
  have := H.card_mul_index
  rw [h, card_A4] at this
  omega

lemma four_has_half (G : Type*) [Group G] (h : Nat.card G = 4) : ∃ H : Subgroup G, H.index = 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by omega)
  refine ⟨zpowers x, ?_⟩
  have := (zpowers x).card_mul_index
  rw [Nat.card_zpowers, hx, h] at this
  omega

lemma involution_even {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (h : Fintype.card G = 4 * m) {t : G} (t2 : t ^ 2 = 1) (t1 : t ≠ 1) :
    Equiv.Perm.sign (Equiv.mulLeft t) = 1 := by
  set σ : Equiv.Perm G := Equiv.mulLeft t with hσ
  have pow : σ ^ 2 = 1 := by
    ext x
    simp [hσ, sq, ← mul_assoc, show t * t = 1 by rw [← sq]; exact t2]
  have supp : σ.supportFinset = Finset.univ := by
    ext x
    rw [Equiv.Perm.mem_supportFinset_iff]
    simp [hσ, t1]
  have all : ∀ n ∈ σ.cycleType, n = 2 := by
    intro n hn
    have d : n ∣ 2 := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one pow)
    have one := Equiv.Perm.one_lt_of_mem_cycleType hn
    have := Nat.le_of_dvd (by norm_num) d
    omega
  have rep := Multiset.eq_replicate_card.mpr all
  have s := σ.sum_cycleType
  rw [supp, Finset.card_univ, h, rep, Multiset.sum_replicate, smul_eq_mul] at s
  rw [Equiv.Perm.sign_of_cycleType, rep, Multiset.sum_replicate, Multiset.card_replicate,
    smul_eq_mul]
  exact Even.neg_one_pow ⟨3 * m, by omega⟩

lemma A4_even (g : A4) : Equiv.Perm.sign (Equiv.mulLeft g) = 1 := by
  have cases : ∀ g : A4, g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
  rcases cases g with h | h
  · by_cases g1 : g = 1
    · subst g1
      rw [show Equiv.mulLeft (1 : A4) = 1 by ext; simp, map_one]
    · exact involution_even (m := 3) (by rw [← Nat.card_eq_fintype_card, card_A4]) h g1
  · have p : (Equiv.mulLeft g) ^ 3 = 1 := by
      have : ∀ x : A4, g * (g * (g * x)) = x := fun x => by
        rw [← mul_assoc, ← mul_assoc, ← pow_three', h, one_mul]
      ext1 x
      simp [pow_succ, Equiv.Perm.mul_apply, this]
    have s := congrArg Equiv.Perm.sign p
    rw [map_pow, map_one] at s
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.mulLeft g)) with e | e
    · exact e
    · rw [e] at s; exact absurd s (by decide)

lemma six_of {G : Type*} [Group G] (x : G) (h : orderOf x = 6) : ∃ H : Subgroup G, Nat.card H = 6 :=
  ⟨zpowers x, by rw [Nat.card_zpowers, h]⟩

/-- grp.classification.false-four-times-odd-index-two.witness -/
theorem fourTimesOddIndexTwo :
    Nat.card A4 = 4 * 3 ∧ (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧ (∀ H : Subgroup A4, H.index ≠ 2) ∧
    ¬ (∀ (G : Type) [Group G] (m : ℕ), Odd m → Nat.card G = 4 * m → ∃ H : Subgroup G, H.index = 2) ∧
    (∀ (G : Type*) [Group G] (m : ℕ), Odd m → Nat.card G = 4 * m → 4 * m < 12 →
      ∃ H : Subgroup G, H.index = 2) ∧
    ((∃ H : Subgroup (C 12), Nat.card H = 6) ∧ (∃ H : Subgroup (C 6 × C 2), Nat.card H = 6) ∧
      (∃ H : Subgroup (DihedralGroup 6), Nat.card H = 6) ∧
      (∃ H : Subgroup (QuaternionGroup 3), Nat.card H = 6)) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ), Fintype.card G = 4 * m →
      ∀ t : G, t ^ 2 = 1 → t ≠ 1 → Equiv.Perm.sign (Equiv.mulLeft t) = 1) ∧
    (∀ g : A4, Equiv.Perm.sign (Equiv.mulLeft g) = 1) ∧ (∀ g : A4, orderOf g ≠ 4) := by
  have no := A4_no_index_two
  refine ⟨card_A4, ?_, no, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩,
    fun G _ _ _ m h t a b => involution_even h a b, A4_even, ?_⟩
  · intro H h
    have := H.card_mul_index
    rw [h, card_A4] at this
    exact no H (by omega)
  · intro claim
    obtain ⟨H, h⟩ := claim A4 3 (by decide) card_A4
    exact no H h
  · intro G _ m hm h lt
    have := Nat.odd_iff.mp hm
    exact four_has_half G (by omega)
  · exact six_of (.ofAdd 2 : C 12) (by rw [orderOf_eq_iff (by norm_num)]; decide)
  · exact six_of ((.ofAdd 1, 1) : C 6 × C 2) (by rw [orderOf_eq_iff (by norm_num)]; decide)
  · exact six_of (DihedralGroup.r 1 : DihedralGroup 6) DihedralGroup.orderOf_r_one
  · exact six_of (QuaternionGroup.a 1 : QuaternionGroup 3) QuaternionGroup.orderOf_a_one
  · intro g h
    have : ∀ g : A4, g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    rcases this g with e | e <;>
    · have d := orderOf_dvd_of_pow_eq_one e
      rw [h] at d
      omega

/-! ### inequivalent actions -/

abbrev D4 := DihedralGroup 4

def σ (h : C 2) : D4 := if h = 1 then 1 else DihedralGroup.sr 0

def ψ : C 2 →* MulAut D4 where
  toFun h := MulAut.conj (σ h)
  map_one' := by simp [σ]
  map_mul' a b := by
    rw [← map_mul]
    exact congrArg _ (by revert a b; decide)

def f : D4 ⋊[ψ] C 2 ≃* D4 × C 2 where
  toFun x := (x.left * σ x.right, x.right)
  invFun y := ⟨y.1 * (σ y.2)⁻¹, y.2⟩
  left_inv x := by
    ext
    · exact mul_inv_cancel_right _ _
    · rfl
  right_inv y := by
    ext
    · exact inv_mul_cancel_right _ _
    · rfl
  map_mul' x y := by
    have key : ∀ (n m : D4) (a b : C 2),
        n * (σ a * m * (σ a)⁻¹) * σ (a * b) = n * σ a * (m * σ b) := by decide
    exact Prod.ext (key x.left y.left x.right y.right) rfl

/-- grp.classification.false-inequivalent-actions-differ.witness -/
theorem inequivalentActionsDiffer :
    orderOf (ψ (.ofAdd 1)) = 2 ∧
    (∀ n : D4, ψ (.ofAdd 1) n = DihedralGroup.sr 0 * n * (DihedralGroup.sr 0)⁻¹) ∧
    ψ (.ofAdd 1) (DihedralGroup.r 1) = (DihedralGroup.r 1)⁻¹ ∧
    (∀ β : MulAut (C 2), β = 1) ∧
    (¬ ∃ (α : MulAut D4) (β : MulAut (C 2)), ∀ h, ψ (β h) = α * (1 : C 2 →* MulAut D4) h * α⁻¹) ∧
    (∀ x : D4 ⋊[ψ] C 2, f x = (x.left * σ x.right, x.right)) ∧
    Nonempty (D4 ⋊[ψ] C 2 ≃* D4 × C 2) ∧
    Nonempty (D4 ⋊[(1 : C 2 →* MulAut D4)] C 2 ≃* D4 × C 2) ∧
    ¬ (∀ (N H : Type) [Group N] [Group H] [Finite N] [Finite H] (φ χ : H →* MulAut N),
      (¬ ∃ (α : MulAut N) (β : MulAut H), ∀ h, χ (β h) = α * φ h * α⁻¹) →
      ¬ Nonempty (N ⋊[φ] H ≃* N ⋊[χ] H)) ∧
    (Nat.card D4 = 8 ∧ Nat.card (C 2) = 2 ∧
      f (SemidirectProduct.inr (.ofAdd 1)) = (DihedralGroup.sr 0, .ofAdd 1) ∧
      (∀ g : D4 × C 2, g * (DihedralGroup.sr 0, .ofAdd 1) * g⁻¹ ≠ (1, .ofAdd 1)) ∧
      (∀ g : D4 × C 2, g * (1, .ofAdd 1) = (1, .ofAdd 1) * g) ∧
      ¬ ∀ g : D4 × C 2, g * (DihedralGroup.sr 0, .ofAdd 1) = (DihedralGroup.sr 0, .ofAdd 1) * g) := by
  have aut : ∀ β : MulAut (C 2), β = 1 := by
    intro β
    have key : ∀ x : C 2, x = 1 ∨ x = .ofAdd 1 := by decide
    ext1 x
    rcases key x with rfl | rfl
    · simp
    · rcases key (β (.ofAdd 1)) with h | h
      · exact absurd (β.injective (h.trans (map_one β).symm)) (by decide)
      · exact h
  have r : ψ (.ofAdd 1) (DihedralGroup.r 1) = (DihedralGroup.r 1)⁻¹ := by
    change σ (.ofAdd 1) * DihedralGroup.r 1 * (σ (.ofAdd 1))⁻¹ = (DihedralGroup.r 1)⁻¹
    decide
  have ne1 : ψ (.ofAdd 1) ≠ 1 := fun h => by
    rw [h] at r
    exact absurd r (show (DihedralGroup.r 1 : D4) ≠ (DihedralGroup.r 1)⁻¹ by decide)
  have ineq : ¬ ∃ (α : MulAut D4) (β : MulAut (C 2)),
      ∀ h, ψ (β h) = α * (1 : C 2 →* MulAut D4) h * α⁻¹ := by
    rintro ⟨α, β, h⟩
    have := h (.ofAdd 1)
    rw [aut β] at this
    exact ne1 (by simpa using this)
  have triv : Nonempty (D4 ⋊[(1 : C 2 →* MulAut D4)] C 2 ≃* D4 × C 2) :=
    ⟨SemidirectProduct.mulEquivProd⟩
  refine ⟨?_, ?_, r, aut, ineq, fun x => rfl, ⟨f⟩, triv, ?_,
    by rw [Nat.card_eq_fintype_card]; decide, by rw [Nat.card_eq_fintype_card]; decide,
    by change (1 * σ (.ofAdd 1), (.ofAdd 1 : C 2)) = _; decide, by decide, by decide, by decide⟩
  · refine orderOf_eq_prime ?_ ne1
    rw [sq, ← map_mul, show (.ofAdd 1 * .ofAdd 1 : C 2) = 1 by decide, map_one]
  · intro n
    rfl
  · intro claim
    obtain ⟨t⟩ := triv
    exact claim D4 (C 2) 1 ψ ineq ⟨t.trans f.symm⟩

/-! ### a cyclic normal subgroup inverted -/

lemma invol_card {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {x : G // x ^ 2 = 1 ∧ x ≠ 1} = Nat.card {x : H // x ^ 2 = 1 ∧ x ≠ 1} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ne_eq, ← map_pow,
      MulEquiv.map_eq_one_iff])

lemma odd_dihedral {G : Type*} [Group G] (n : ℕ) (hn : Odd n) (card : Nat.card G = 2 * n)
    (a b : G) (ha : orderOf a = n) (hb : b ∉ zpowers a) (inv : b * a * b⁻¹ = a⁻¹) :
    b ^ 2 = 1 ∧ Nonempty (G ≃* DihedralGroup n) := by
  have npos : 0 < n := hn.pos
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have idx : (zpowers a).index = 2 := by
    have := (zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, card, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left npos this
  have mem : b ^ 2 ∈ zpowers a := Subgroup.sq_mem_of_index_two idx b
  have b2 : b ^ 2 = 1 := by
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp mem
    have c : b * b ^ 2 * b⁻¹ = b ^ 2 := by group
    have d : b * a ^ i * b⁻¹ = (a ^ i)⁻¹ := by
      rw [← conj_zpow, inv, inv_zpow]
    rw [hi, c] at d
    have e2 : orderOf (b ^ 2) ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      rw [sq (b ^ 2)]
      nth_rewrite 2 [d]
      exact mul_inv_cancel _)
    have en : orderOf (b ^ 2) ∣ n := by
      rw [← hi, ← ha]
      exact orderOf_dvd_of_mem_zpowers (zpow_mem_zpowers a i)
    have co : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
    have : orderOf (b ^ 2) ∣ 1 := co ▸ Nat.dvd_gcd e2 en
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)
  have b1 : b ≠ 1 := fun h => hb (h ▸ one_mem _)
  have ob : orderOf b = 2 := orderOf_eq_prime b2 b1
  refine ⟨b2, ?_⟩
  by_cases h1 : n = 1
  · subst h1
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨mulEquivOfPrimeCardEq (p := 2) (by simpa using card) DihedralGroup.nat_card⟩
  · have h3 : 3 ≤ n := by
      have := Nat.odd_iff.mp hn
      omega
    obtain ⟨_, g, _⟩ := ((Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.certificate
      h3 card).1 a b ha ob inv)
    obtain ⟨g', _⟩ := (((Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.certificate
      h3 card).1 a b ha ob inv).2)
    exact ⟨g'⟩

/-- grp.classification.false-inverted-cyclic-is-dihedral.witness -/
theorem invertedCyclicIsDihedral :
    (Nat.card (QuaternionGroup 3) = 2 * 6 ∧
      (let a : QuaternionGroup 3 := .a 1
       let b : QuaternionGroup 3 := .xa 0
       orderOf a = 6 ∧ (zpowers a).index = 2 ∧ (zpowers a).Normal ∧ b ∉ zpowers a ∧
         b * a * b⁻¹ = a⁻¹) ∧
      Nat.card {x : QuaternionGroup 3 // x ^ 2 = 1 ∧ x ≠ 1} = 1 ∧
      Nat.card {x : DihedralGroup 6 // x ^ 2 = 1 ∧ x ≠ 1} = 7 ∧
      ¬ Nonempty (QuaternionGroup 3 ≃* DihedralGroup 6)) ∧
    (Nat.card (C 4) = 2 * 2 ∧
      (let a : C 4 := .ofAdd 2
       let b : C 4 := .ofAdd 1
       orderOf a = 2 ∧ (zpowers a).Normal ∧ b ∉ zpowers a ∧ a = a⁻¹ ∧ b * a * b⁻¹ = a⁻¹) ∧
      ¬ Nonempty (C 4 ≃* DihedralGroup 2)) ∧
    (Nat.card (QuaternionGroup 2) = 2 * 4 ∧
      (let a : QuaternionGroup 2 := .a 1
       let b : QuaternionGroup 2 := .xa 0
       orderOf a = 4 ∧ (zpowers a).Normal ∧ b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹) ∧
      ¬ Nonempty (QuaternionGroup 2 ≃* DihedralGroup 4)) ∧
    (∀ (G : Type*) [Group G] (n : ℕ), Odd n → Nat.card G = 2 * n → ∀ a b : G, orderOf a = n →
      b ∉ zpowers a → b * a * b⁻¹ = a⁻¹ → b ^ 2 = 1 ∧ Nonempty (G ≃* DihedralGroup n)) ∧
    (∀ (G : Type*) [Group G] (a b : G), b * a * b⁻¹ = a⁻¹ → ∀ i k : ℤ,
      (a ^ i * b) * (a ^ k * b) = a ^ (i - k) * b ^ 2 ∧
      ∀ m : ℤ, b ^ 2 = a ^ m → (a ^ i * b) * (a ^ k * b) = a ^ (i - k + m)) := by
  have normal : ∀ {G : Type} [Group G] [Finite G] (a : G), Nat.card G = 2 * orderOf a →
      (zpowers a).index = 2 ∧ (zpowers a).Normal := by
    intro G _ _ a h
    have i := (zpowers a).card_mul_index
    rw [Nat.card_zpowers, h, mul_comm 2] at i
    have i2 := Nat.eq_of_mul_eq_mul_left (orderOf_pos a) i
    exact ⟨i2, normal_of_index_eq_two i2⟩
  have notmem : ∀ {n : ℕ} [NeZero n],
      (QuaternionGroup.xa 0 : QuaternionGroup n) ∉ zpowers (QuaternionGroup.a 1) := by
    intro n _ h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    have : ∀ k : ℤ, (QuaternionGroup.a 1 : QuaternionGroup n) ^ k = .a (k : ZMod (2 * n)) := by
      intro k
      have nat : ∀ m : ℕ, (QuaternionGroup.a 1 : QuaternionGroup n) ^ m = .a (m : ZMod (2 * n)) :=
        fun m => QuaternionGroup.a_one_pow m
      cases k with
      | ofNat m => simp [nat]
      | negSucc m =>
        rw [zpow_negSucc, nat, Int.cast_negSucc]
        rfl
    rw [this] at hk
    cases hk
  have d3 : orderOf (QuaternionGroup.a 1 : QuaternionGroup 3) = 6 := QuaternionGroup.orderOf_a_one
  have q8 : orderOf (QuaternionGroup.a 1 : QuaternionGroup 2) = 4 := QuaternionGroup.orderOf_a_one
  have c3 : Nat.card (QuaternionGroup 3) = 2 * 6 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have c2 : Nat.card (QuaternionGroup 2) = 2 * 4 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have o2 : orderOf (.ofAdd 2 : C 4) = 2 := orderOf_eq_prime (by decide) (by decide)
  have i1 : Nat.card {x : QuaternionGroup 3 // x ^ 2 = 1 ∧ x ≠ 1} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have i7 : Nat.card {x : DihedralGroup 6 // x ^ 2 = 1 ∧ x ≠ 1} = 7 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c4 : Nat.card (C 4) = 2 * 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have n3 := normal (QuaternionGroup.a 1 : QuaternionGroup 3) (by rw [d3, c3])
  have n2 := normal (QuaternionGroup.a 1 : QuaternionGroup 2) (by rw [q8, c2])
  refine ⟨⟨c3, ⟨d3, n3.1, n3.2, notmem, by decide⟩, i1, i7, fun ⟨e⟩ => ?_⟩,
    ⟨c4, ⟨o2, (normal _ (by rw [o2, c4])).2, ?_, by decide, by decide⟩, fun ⟨e⟩ => ?_⟩,
    ⟨c2, ⟨q8, n2.2, notmem, by decide⟩, fun ⟨e⟩ => ?_⟩,
    fun G _ n hn h a b x y z => odd_dihedral n hn h a b x y z, ?_⟩
  · have := invol_card e
    rw [i1, i7] at this
    omega
  · intro h
    have le : zpowers (.ofAdd 2 : C 4) ≤ (powMonoidHom 2 : C 4 →* C 4).ker := by
      rw [zpowers_le]
      exact (by decide : (.ofAdd 2 : C 4) ^ 2 = 1)
    exact absurd (le h : (.ofAdd 1 : C 4) ^ 2 = 1) (by decide)
  · have := invol_card e
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact absurd this (by decide)
  · have := invol_card e
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact absurd this (by decide)
  · intro G _ a b inv i k
    have conj : b * a ^ k * b⁻¹ = a ^ (-k) := by
      rw [← conj_zpow, inv, inv_zpow']
    have main : (a ^ i * b) * (a ^ k * b) = a ^ (i - k) * b ^ 2 := by
      rw [sub_eq_add_neg, zpow_add, ← conj, sq]
      group
    exact ⟨main, fun m hm => by rw [main, hm, ← zpow_add]⟩

/-! ### involutions on order 8 -/

open Arche.Lessons.Astra.ClassificationOrder1 in
/-- grp.classification.false-involutions-complete-on-order-8.witness -/
theorem involutionsCompleteOnOrderEight :
    let k (d : ℕ) (G : Type) [Group G] : ℕ := Nat.card {g : G // orderOf g = d}
    Nat.card (C 8) = 8 ∧ Nat.card (QuaternionGroup 2) = 8 ∧
    k 2 (C 8) = 1 ∧ k 2 (QuaternionGroup 2) = 1 ∧
    k 4 (C 8) = 2 ∧ k 4 (QuaternionGroup 2) = 6 ∧
    (∀ x y : C 8, x * y = y * x) ∧ (¬ ∀ x y : QuaternionGroup 2, x * y = y * x) ∧
    ¬ Nonempty (C 8 ≃* QuaternionGroup 2) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H], Nat.card G = 8 → Nat.card H = 8 → k 2 G = k 2 H →
      Nonempty (G ≃* H)) ∧
    (∀ (G H : Type*) [Group G] [Group H], Nat.card G = 8 → Nat.card H = 8 →
      Nat.card {g : G // orderOf g = 2} = Nat.card {g : H // orderOf g = 2} →
      (Nat.card {g : G // orderOf g = 2} = 3 ∨ Nat.card {g : G // orderOf g = 2} = 5 ∨
        Nat.card {g : G // orderOf g = 2} = 7) → Nonempty (G ≃* H)) := by
  intro k
  have c8 : Nat.card (C 8) = 8 := Nat.card_zmod 8
  have q8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have rC := Models.rows (G := C 8) 0 ⟨MulEquiv.refl _⟩
  have rQ := Models.rows (G := QuaternionGroup 2) 4 ⟨MulEquiv.refl _⟩
  have pC : k 2 (C 8) = 1 ∧ k 4 (C 8) = 2 := ⟨congrArg Prod.fst rC, congrArg Prod.snd rC⟩
  have pQ : k 2 (QuaternionGroup 2) = 1 ∧ k 4 (QuaternionGroup 2) = 6 :=
    ⟨congrArg Prod.fst rQ, congrArg Prod.snd rQ⟩
  have nc : ¬ ∀ x y : QuaternionGroup 2, x * y = y * x := by decide
  have ni : ¬ Nonempty (C 8 ≃* QuaternionGroup 2) := by
    rintro ⟨e⟩
    exact nc fun x y => e.symm.injective (by rw [map_mul, map_mul, mul_comm])
  refine ⟨c8, q8, pC.1, pQ.1, pC.2, pQ.2, fun x y => mul_comm x y, nc, ni,
    fun claim => ni (claim _ _ c8 q8 (pC.1.trans pQ.1.symm)), ?_⟩
  intro G H _ _ hG hH same val
  obtain ⟨i, hi, _⟩ := (Largest.certificate hG).2.2.2.2.2.2.2.2.2.2
  obtain ⟨j, hj, _⟩ := (Largest.certificate hH).2.2.2.2.2.2.2.2.2.2
  have a : Nat.card {g : G // orderOf g = 2} = (Models.row i).1 :=
    congrArg Prod.fst (Models.rows i hi)
  have b : Nat.card {g : H // orderOf g = 2} = (Models.row j).1 :=
    congrArg Prod.fst (Models.rows j hj)
  rw [← same, a] at b
  rw [a] at val
  have ij : ∀ i j : Fin 5, (Models.row i).1 = (Models.row j).1 →
      ((Models.row i).1 = 3 ∨ (Models.row i).1 = 5 ∨ (Models.row i).1 = 7) → i = j := by
    unfold Models.row; decide
  obtain rfl := ij i j b val
  fin_cases i
  all_goals
    obtain ⟨e⟩ := hi
    obtain ⟨e'⟩ := hj
    exact ⟨e.trans e'.symm⟩

/-! ### the larger prime -/

set_option synthInstance.maxSize 1000 in
lemma A4_conj : ∀ g : A4, g ^ 3 = 1 → g ≠ 1 → ∃ c : A4, c * g * c⁻¹ ≠ 1 ∧ c * g * c⁻¹ ≠ g ∧
    c * g * c⁻¹ ≠ g * g ∧ g * g ≠ 1 ∧ g * g ≠ g := by decide

lemma A4_order_three_not_normal (H : Subgroup A4) (h : Nat.card H = 3) : ¬ H.Normal := by
  intro nH
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨g, hg⟩, ne⟩ := exists_ne (1 : H)
  have g1 : g ≠ 1 := fun e => ne (Subtype.ext e)
  have g3 : g ^ 3 = 1 := by
    have := pow_card_eq_one' (G := H) (x := ⟨g, hg⟩)
    rw [h] at this
    exact congrArg Subtype.val this
  obtain ⟨c, a, b, d, e, f⟩ := A4_conj g g3 g1
  have four : ({1, g, g * g, c * g * c⁻¹} : Finset A4).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (Ne.symm d)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm f, Ne.symm b⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm g1, Ne.symm e, Ne.symm a⟩
  have le : ({1, g, g * g, c * g * c⁻¹} : Finset A4).card ≤ Nat.card H := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => (⟨x.1, ?_⟩ : H)) fun x y e => ?_
    · have hx := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h]
      exacts [one_mem _, hg, mul_mem hg hg, nH.conj_mem g hg c]
    · exact Subtype.ext (congrArg Subtype.val e :)
  omega

lemma sylow3_card {G : Type*} [Group G] (hG : Nat.card G = 12) (P : Sylow 3 G) : Nat.card P = 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact Arche.Lessons.Catalogue.Sylow.OrderTwelve.card3 hG P

lemma A4_sylow3 : Nat.card (Sylow 3 A4) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ne : Nat.card (Sylow 3 A4) ≠ 1 := by
    intro h
    obtain ⟨_, _⟩ := Nat.card_eq_one_iff_unique.mp h
    obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := A4)
    exact A4_order_three_not_normal P (sylow3_card card_A4 P) (Sylow.normal_of_subsingleton P)
  exact ((Arche.Lessons.Catalogue.Sylow.OrderTwelve.byFourSylows A4 card_A4).2 ne).1

lemma larger_only {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (hG : Nat.card G = p ^ 2 * q) (not1 : Nat.card (Sylow q G) ≠ 1) :
    p = 2 ∧ q = 3 ∧ Nonempty (G ≃* A4) := by
  have : Fact q.Prime := ⟨hq⟩
  have pos : 0 < p ^ 2 * q := Nat.mul_pos (pow_pos hp.pos 2) hq.pos
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨P⟩ := Sylow.nonempty (p := q) (G := G)
  have p2 := hp.two_le
  have co : ¬ q ∣ p ^ 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    omega
  have cardP : Nat.card P = q := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      add_apply, Nat.factorization_eq_zero_of_not_dvd co, hq.factorization_self]
    simp
  have idx : (P : Subgroup G).index = p ^ 2 := by
    have := (P : Subgroup G).card_mul_index
    rw [cardP, hG, mul_comm (p ^ 2)] at this
    exact Nat.eq_of_mul_eq_mul_left hq.pos this
  have dvd : Nat.card (Sylow q G) ∣ p ^ 2 := idx ▸ P.card_dvd_index
  have md := card_sylow_modEq_one q G
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp dvd
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact absurd (by simpa using e) not1
  · rw [e, pow_one, Nat.ModEq, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hq.one_lt] at md
    omega
  · rw [e] at md
    have d : q ∣ p ^ 2 - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp md.symm
    rw [show p ^ 2 - 1 = (p + 1) * (p - 1) by
      simpa using Nat.sq_sub_sq p 1] at d
    have q1 : q ∣ p + 1 := by
      rcases hq.dvd_mul.mp d with h | h
      · exact h
      · have := Nat.le_of_dvd (by omega) h
        omega
    have qe : q = p + 1 := by
      have := Nat.le_of_dvd (by omega) q1
      omega
    have pe : p = 2 := by
      rcases hp.eq_two_or_odd with h | h
      · exact h
      · have : 2 ∣ q := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp this
        omega
    have q3 : q = 3 := by omega
    subst pe q3
    exact ⟨rfl, rfl,
      ((Arche.Lessons.Catalogue.Sylow.OrderTwelve.byFourSylows G (by simpa using hG)).2 not1).2.2.2⟩

/-- grp.classification.false-larger-prime-normal.witness -/
theorem largerPrimeNormal :
    Nat.card A4 = 2 ^ 2 * 3 ∧ Nat.card (Sylow 3 A4) = 4 ∧
    (∀ P : Sylow 3 A4, Nat.card P = 3 ∧ ¬ (P : Subgroup A4).Normal) ∧
    (∀ H : Subgroup A4, Nat.card H = 3 → ¬ H.Normal) ∧
    ¬ (∀ (G : Type) [Group G] (p q : ℕ), p.Prime → q.Prime → p < q → Nat.card G = p ^ 2 * q →
      ∀ Q : Sylow q G, (Q : Subgroup G).Normal) ∧
    (∀ (G : Type*) [Group G] (p q : ℕ), p.Prime → q.Prime → p < q → Nat.card G = p ^ 2 * q →
      Nat.card (Sylow q G) ≠ 1 → p = 2 ∧ q = 3 ∧ Nonempty (G ≃* A4)) := by
  have none : ∀ P : Sylow 3 A4, Nat.card P = 3 ∧ ¬ (P : Subgroup A4).Normal := fun P =>
    ⟨sylow3_card card_A4 P, A4_order_three_not_normal P (sylow3_card card_A4 P)⟩
  refine ⟨card_A4, A4_sylow3, none, A4_order_three_not_normal, ?_,
    fun G _ p q hp hq lt h n => larger_only hp hq lt h n⟩
  intro claim
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := A4)
  exact (none P).2 (claim A4 2 3 Nat.prime_two Nat.prime_three (by norm_num) card_A4 P)

/-! ### neither Sylow subgroup normal -/

/-- grp.classification.false-neither-sylow-normal.witness -/
theorem neitherSylowNormal :
    (¬ ∃ (G : Type*) (_ : Group G), Nat.card G = 12 ∧ Nat.card (Sylow 3 G) = 4 ∧
      Nat.card (Sylow 2 G) = 3) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 12 → Nat.card (Sylow 3 G) = 4 →
      Nat.card {g : G // orderOf g = 3} = 8 ∧ Nat.card {g : G // orderOf g ≠ 3} = 4 ∧
      (∀ P : Sylow 2 G, Nat.card P = 4) ∧ Nat.card (Sylow 2 G) = 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, _, h, h3, h2⟩
    have := (Arche.Lessons.Catalogue.Sylow.OrderTwelve.byFourSylows G h).1
    omega
  · intro G _ h h3
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have s := Arche.Lessons.Catalogue.Sylow.OrderTwelve.byFourSylows G h
    obtain ⟨e⟩ := (s.2 (by omega)).2.2.2
    have three : Nat.card {g : G // orderOf g = 3} = 8 := by
      rw [Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun g : A4 => g ^ 3 = 1 ∧ g ≠ 1) fun x => by
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        rw [← orderOf_eq_prime_iff]
        exact (by rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq]))]
      rw [Nat.card_eq_fintype_card]; decide
    have rest : Nat.card {g : G // orderOf g ≠ 3} = 4 := by
      classical
      let := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card] at three h ⊢
      rw [Fintype.card_subtype_compl, three, h]
    refine ⟨three, rest, fun P => ?_, ?_⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have f : Nat.factorization 12 2 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 : ℕ) ∣ 3 by norm_num),
          Finsupp.single_eq_same]
      rw [P.card_eq_multiplicity, h, f]
      rfl
    · rcases s.1 with x | x
      · exact x
      · omega

/-! ### the number of groups -/

open Arche.Lessons.Astra.ClassificationListUpTo1

/-- The group structures on `Fin n`, up to isomorphism. -/
def isoSetoid (n : ℕ) : Setoid (Group (Fin n)) where
  r a b := Nonempty (@MulEquiv (Fin n) (Fin n) a.toMul b.toMul)
  iseqv := ⟨fun a => ⟨@MulEquiv.refl _ a.toMul⟩,
    fun {a b} ⟨e⟩ => ⟨@MulEquiv.symm _ _ a.toMul b.toMul e⟩,
    fun {a b c} ⟨e⟩ ⟨g⟩ => ⟨@MulEquiv.trans _ _ _ a.toMul b.toMul c.toMul e g⟩⟩

/-- The number of groups of order `n` up to isomorphism. -/
noncomputable def numberOfGroups (n : ℕ) : ℕ := Nat.card (Quotient (isoSetoid n))

lemma numberOfGroups_eq (k : Fin 15) : numberOfGroups (k.val + 1) = Assembly.gnu k := by
  obtain ⟨sizes, cover, distinct, counts, _⟩ := Assembly.certificate.{0}
  rw [← counts k]
  have fin : ∀ i, Finite (Shared.M i) := fun i =>
    Nat.finite_of_card_ne_zero (by have := sizes i; omega)
  have le : k.val + 1 ≤ 15 := k.isLt
  have rep : ∀ i : {i // Nat.card (Shared.M i) = k.val + 1},
      ∃ s : Group (Fin (k.val + 1)), Nonempty (@MulEquiv (Fin (k.val + 1)) (Shared.M i.1) s.toMul _) := by
    intro i
    have := fin i.1
    let e : Fin (k.val + 1) ≃ Shared.M i.1 :=
      (Finite.equivFinOfCardEq i.2).symm
    let s : Group (Fin (k.val + 1)) := e.group
    exact ⟨s, ⟨e.mulEquiv⟩⟩
  choose s hs using rep
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun i => Quotient.mk (isoSetoid _) (s i)) ⟨?_, ?_⟩)
  · intro i j h
    obtain ⟨g⟩ := Quotient.exact h
    obtain ⟨a⟩ := hs i
    obtain ⟨b⟩ := hs j
    refine Subtype.ext (by_contra fun ne => distinct i.1 j.1 ne ⟨?_⟩)
    exact @MulEquiv.trans _ _ _ _ (s j).toMul _
      (@MulEquiv.trans _ _ _ _ (s i).toMul (s j).toMul (@MulEquiv.symm _ _ (s i).toMul _ a) g) b
  · intro x
    induction x using Quotient.inductionOn with
    | h t =>
      have c : Nat.card (Fin (k.val + 1)) = k.val + 1 := Nat.card_fin _
      obtain ⟨i, ⟨a⟩, _⟩ := @cover (Fin (k.val + 1)) t inferInstance (c.trans_le le)
      have ci : Nat.card (Shared.M i) = k.val + 1 :=
        (Nat.card_congr (@MulEquiv.toEquiv _ _ t.toMul _ a)).symm.trans c
      refine ⟨⟨i, ci⟩, Quotient.sound ?_⟩
      obtain ⟨b⟩ := hs ⟨i, ci⟩
      exact ⟨@MulEquiv.trans _ _ _ (s ⟨i, ci⟩).toMul _ t.toMul b (@MulEquiv.symm _ _ t.toMul _ a)⟩

lemma two_of_square {p n : ℕ} (hp : p.Prime) (n0 : 0 < n) (h : p ^ 2 ∣ n) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H), Nat.card G = n ∧ Nat.card H = n ∧
      ¬ Nonempty (G ≃* H) := by
  obtain ⟨m, hm⟩ := h
  have e : n = p * (p * m) := by rw [hm, sq, mul_assoc]
  have m0 : m ≠ 0 := by rintro rfl; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * m) := ⟨mul_ne_zero hp.ne_zero m0⟩
  refine ⟨C n, C p × C (p * m), inferInstance, inferInstance, Nat.card_zmod n, ?_, ?_⟩
  · rw [Nat.card_prod]
    change Nat.card (ZMod p) * Nat.card (ZMod (p * m)) = n
    rw [Nat.card_zmod, Nat.card_zmod, ← e]
  · rintro ⟨f⟩
    have cyc : IsCyclic (C p × C (p * m)) := isCyclic_of_surjective f f.surjective
    have co := (Group.isCyclic_prod_iff.mp cyc).2.2
    have c1 : Nat.card (C p) = p := Nat.card_zmod p
    have c2 : Nat.card (C (p * m)) = p * m := Nat.card_zmod (p * m)
    rw [c1, c2] at co
    have := Nat.Coprime.eq_one_of_dvd co (dvd_mul_right p m)
    exact hp.ne_one this

lemma two_of_divides {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (d : p ∣ q - 1) (n0 : 0 < n)
    (hpn : p ∣ n) (hqn : q ∣ n) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H), Nat.card G = n ∧ Nat.card H = n ∧
      ¬ Nonempty (G ≃* H) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have q1 := hq.two_le
  have pq : p < q := by
    have := Nat.le_of_dvd (by omega) d
    omega
  have co : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  obtain ⟨m, hm⟩ := co.mul_dvd_of_dvd_of_dvd hpn hqn
  have m0 : m ≠ 0 := by rintro rfl; omega
  have : NeZero m := ⟨m0⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod q)ˣ) p (by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]; exact d)
  let act : zpowers u →* MulAut (C q) :=
    { toFun := fun v => AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod q) v.1)
      map_one' := by
        ext x
        change Multiplicative.ofAdd (((1 : zpowers u) : (ZMod q)ˣ) • x.toAdd) = x
        simp
      map_mul' := fun a b => by
        ext x
        change Multiplicative.ofAdd (((a * b : zpowers u) : (ZMod q)ˣ) • x.toAdd)
          = Multiplicative.ofAdd ((a : (ZMod q)ˣ) • ((b : (ZMod q)ˣ) • x.toAdd))
        rw [Subgroup.coe_mul, mul_smul] }
  refine ⟨(C q ⋊[act] zpowers u) × C m, C n, inferInstance, inferInstance, ?_, Nat.card_zmod n, ?_⟩
  · have c1 : Nat.card (C q) = q := Nat.card_zmod q
    have c2 : Nat.card (C m) = m := Nat.card_zmod m
    rw [Nat.card_prod, SemidirectProduct.card, c1, Nat.card_zpowers, hu, c2, hm, mul_comm q]
  · rintro ⟨f⟩
    have comm : ∀ x y : (C q ⋊[act] zpowers u) × C m, x * y = y * x := fun x y =>
      f.injective (by rw [map_mul, map_mul, mul_comm])
    set v : zpowers u := ⟨u, mem_zpowers u⟩ with hv
    set a : C q := Multiplicative.ofAdd 1 with ha
    have h := comm (SemidirectProduct.inr v, 1) (SemidirectProduct.inl a, 1)
    have h' := congrArg (fun z => z.1.left) h
    simp only [Prod.fst_mul, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inr, SemidirectProduct.right_inl,
      one_mul, map_one, mul_one] at h'
    have h'' : (u : ZMod q) * 1 = 1 := congrArg Multiplicative.toAdd h'
    rw [mul_one, Units.val_eq_one] at h''
    rw [h'', orderOf_one] at hu
    exact hp.ne_one hu.symm

/-- grp.classification.false-more-elements-more-groups.witness -/
theorem moreElementsMoreGroups :
    (∀ k : Fin 15, numberOfGroups (k.val + 1) = ![1,1,1,2,1,2,1,5,2,2,1,5,1,2,1] k) ∧
    numberOfGroups 4 = 2 ∧ numberOfGroups 5 = 1 ∧
    numberOfGroups 6 = 2 ∧ numberOfGroups 7 = 1 ∧ numberOfGroups 10 = 2 ∧ numberOfGroups 11 = 1 ∧
    numberOfGroups 12 = 5 ∧ numberOfGroups 13 = 1 ∧ numberOfGroups 8 = 5 ∧ numberOfGroups 9 = 2 ∧
    numberOfGroups 14 = 2 ∧ numberOfGroups 15 = 1 ∧
    ¬ (∀ m n, 1 ≤ m → m ≤ n → numberOfGroups m ≤ numberOfGroups n) ∧
    (∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G], Nat.card G = p →
      IsCyclic G ∧ ∀ (H : Type*) [Group H], Nat.card H = p → Nonempty (G ≃* H)) ∧
    (∀ p n : ℕ, p.Prime → 0 < n → p ^ 2 ∣ n → ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Nat.card G = n ∧ Nat.card H = n ∧ ¬ Nonempty (G ≃* H)) ∧
    (∀ p q n : ℕ, p.Prime → q.Prime → p ∣ q - 1 → 0 < n → p ∣ n → q ∣ n →
      ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Nat.card G = n ∧ Nat.card H = n ∧ ¬ Nonempty (G ≃* H)) := by
  have all : ∀ k : Fin 15, numberOfGroups (k.val + 1) = Assembly.gnu k := numberOfGroups_eq
  have g4 : numberOfGroups 4 = 2 := all 3
  have g5 : numberOfGroups 5 = 1 := all 4
  refine ⟨all, g4, g5, all 5, all 6, all 9, all 10, all 11, all 12, all 7, all 8, all 13, all 14,
    ?_, ?_, fun p n hp n0 h => two_of_square hp n0 h,
    fun p q n hp hq d n0 a b => two_of_divides hp hq d n0 a b⟩
  · intro claim
    have := claim 4 5 (by norm_num) (by norm_num)
    omega
  · intro p hp G _ h
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨isCyclic_of_prime_card h, fun H _ hH => ⟨mulEquivOfPrimeCardEq h hH⟩⟩

end Arche.Lessons.Sol.L7.B17
