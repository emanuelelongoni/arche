import Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder
import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Arche.Lessons.Catalogue.Sylow.ProductOfTwoGroups
import Arche.Lessons.Catalogue.Sylow.SylowSubgroupsAndNormalisers
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! Worked solutions of the exercises on counting elements (Sylow theory). -/

namespace Arche.Lessons.Sol.L5.C2

open Subgroup
open Arche.Lessons.Catalogue.Sylow

section general

variable {G : Type*} [Group G] [Finite G] {p m : ℕ}

lemma fact_eq_one (hp : p.Prime) (h : Nat.card G = p * m) (hm : ¬ p ∣ m) :
    (Nat.card G).factorization p = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  rw [h, Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hm]

lemma sylow_card (hp : p.Prime) (h : Nat.card G = p * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card (P : Subgroup G) = p := by
  have := Fact.mk hp
  rw [P.card_eq_multiplicity, fact_eq_one hp h hm, pow_one]

lemma sylow_num (hp : p.Prime) (h : Nat.card G = p * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hi : (P : Subgroup G).index = m := by
    have := (P : Subgroup G).card_mul_index
    rw [sylow_card hp h hm P, h] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  refine ⟨hi ▸ P.card_dvd_index, ?_⟩
  have := card_sylow_modEq_one p G
  rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hp.one_lt.ne'] at this
  exact this

lemma normal_of_num (hp : p.Prime) (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) :
    (P : Subgroup G).Normal := by
  have := Fact.mk hp
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
  exact Sylow.normal_of_subsingleton P

lemma num_of_normal (hp : p.Prime) (P : Sylow p G) (h : (P : Subgroup G).Normal) :
    Nat.card (Sylow p G) = 1 := by
  have := Fact.mk hp
  have := Sylow.unique_of_normal P h
  exact Nat.card_unique

lemma order_count (hp : p.Prime) (h : Nat.card G = p * m) (hm : ¬ p ∣ m) :
    {x : G | orderOf x = p}.ncard = (p - 1) * Nat.card (Sylow p G) := by
  have := Fact.mk hp
  have h1 : p ∣ Nat.card G := h ▸ dvd_mul_right _ _
  have h2 : ¬ p ^ 2 ∣ Nat.card G := by
    rw [h, sq]
    exact fun d => hm (Nat.dvd_of_mul_dvd_mul_left hp.pos d)
  rw [ElementsOfPrimeOrder.count hp]
  congr 1
  refine (Nat.card_congr (Equiv.ofBijective
    (fun S : Sylow p G => (⟨S, sylow_card hp h hm S⟩ : {H : Subgroup G // Nat.card H = p}))
    ⟨fun S T e => Sylow.ext (Subtype.ext_iff.mp e), fun H => ?_⟩)).symm
  obtain ⟨S, hS⟩ := (ElementsOfPrimeOrder.sylow_iff hp h1 h2 H.1).mpr H.2
  exact ⟨S, Subtype.ext hS⟩

omit [Finite G] in
lemma order_set [Fintype G] [DecidableEq G] (hp : p.Prime) :
    {x : G | orderOf x = p}.ncard = (Finset.univ.filter fun x : G => x ^ p = 1 ∧ x ≠ 1).card := by
  have := Fact.mk hp
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [orderOf_eq_prime_iff]

lemma num_by_elements [Fintype G] [DecidableEq G] (hp : p.Prime) (h : Nat.card G = p * m)
    (hm : ¬ p ∣ m) :
    (p - 1) * Nat.card (Sylow p G) = (Finset.univ.filter fun x : G => x ^ p = 1 ∧ x ≠ 1).card := by
  rw [← order_count hp h hm, order_set hp]

lemma card_preimage (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    Nat.card (K.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card K :=
  QuotientGroup.card_preimage_mk N (K : Set (G ⧸ N))

lemma card_quot (N : Subgroup G) {a b : ℕ} (hN : Nat.card N = a) (ha : 0 < a)
    (h : Nat.card G = b * a) : Nat.card (G ⧸ N) = b := by
  have := N.card_eq_card_quotient_mul_card_subgroup
  rw [hN, h] at this
  exact (Nat.eq_of_mul_eq_mul_right ha this).symm

lemma lift (N : Subgroup G) [N.Normal] {a r s : ℕ} (hN : Nat.card N = a) (ha : 0 < a)
    (h : Nat.card G = r * s * a) (hr : r.Prime) (hs : ¬ r ∣ s)
    (one : ∀ n, n ∣ s → n % r = 1 → n = 1) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = a * r := by
  have := Fact.mk hr
  have hq : Nat.card (G ⧸ N) = r * s := card_quot N hN ha h
  obtain ⟨d, m1⟩ := sylow_num (G := G ⧸ N) hr hq hs
  obtain ⟨Q⟩ : Nonempty (Sylow r (G ⧸ N)) := inferInstance
  have := normal_of_num hr (one _ d m1) Q
  refine ⟨(Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N), inferInstance, ?_⟩
  rw [card_preimage, hN, sylow_card hr hq hs Q]

omit [Finite G] in
lemma not_simple_of (H : Subgroup G) (hH : H.Normal) (h1 : Nat.card H ≠ 1)
    (h2 : Nat.card H ≠ Nat.card G) : ¬ IsSimpleGroup G := by
  intro s
  have := hH
  rcases s.eq_bot_or_eq_top_of_normal H with rfl | rfl
  · exact h1 (by simp)
  · exact h2 (by simp)

end general

lemma of_divisors {n d a r : ℕ} {P : ℕ → Prop} (hn : n ≠ 0) (hd : d ∣ n) (hr : d % r = a)
    (h : ∀ d ∈ Nat.divisors n, d % r = a → P d) : P d :=
  h d (Nat.mem_divisors.mpr ⟨hd, hn⟩) hr

/-- x.grp.sylow.counting-elements.05.solution -/
theorem order858 (G : Type*) [Group G] (hG : Nat.card G = 858) :
    ¬ IsSimpleGroup G ∧ Nat.card (Sylow 11 G) = 1 ∧ Nat.card (Sylow 13 G) = 1 ∧
    (∀ S : Sylow 11 G, (S : Subgroup G).Normal) ∧ (∀ S : Sylow 13 G, (S : Subgroup G).Normal) ∧
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 143 ∧ IsCyclic H := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have := Fact.mk p11
  have := Fact.mk p13
  have h13 : Nat.card G = 13 * 66 := by omega
  have h11 : Nat.card G = 11 * 78 := by omega
  obtain ⟨d13, m13⟩ := sylow_num p13 h13 (by norm_num)
  obtain ⟨d11, m11⟩ := sylow_num p11 h11 (by norm_num)
  have v13 : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 66 :=
    of_divisors (P := fun d => d = 1 ∨ d = 66) (by norm_num) d13 m13 (by decide)
  have v11 : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 78 :=
    of_divisors (P := fun d => d = 1 ∨ d = 78) (by norm_num) d11 m11 (by decide)
  have one : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 11 G) = 1 := by
    rcases v13 with a | a
    · exact Or.inl a
    rcases v11 with b | b
    · exact Or.inr b
    exfalso
    have c13 := order_count p13 h13 (by norm_num)
    have c11 := order_count p11 h11 (by norm_num)
    rw [a] at c13
    rw [b] at c11
    have dis : Disjoint {x : G | orderOf x = 13} {x : G | orderOf x = 11} := by
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_setOf_eq] at hx hy
      omega
    have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
    have le := Set.ncard_le_card ({x : G | orderOf x = 13} ∪ {x : G | orderOf x = 11})
    omega
  have key : ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 143 := by
    rcases one with a | a
    · obtain ⟨P⟩ : Nonempty (Sylow 13 G) := inferInstance
      have := normal_of_num p13 a P
      exact lift (P : Subgroup G) (a := 13) (r := 11) (s := 6) (sylow_card p13 h13 (by norm_num) P)
        (by norm_num) (by omega) p11 (by norm_num)
        (fun n d h => of_divisors (P := fun d => d = 1) (by norm_num) d h (by decide))
    · obtain ⟨P⟩ : Nonempty (Sylow 11 G) := inferInstance
      have := normal_of_num p11 a P
      exact lift (P : Subgroup G) (a := 11) (r := 13) (s := 6) (sylow_card p11 h11 (by norm_num) P)
        (by norm_num) (by omega) p13 (by norm_num)
        (fun n d h => of_divisors (P := fun d => d = 1) (by norm_num) d h (by decide))
  obtain ⟨H, hH, cH⟩ := key
  have h11H : Nat.card H = 11 * 13 := by omega
  have h13H : Nat.card H = 13 * 11 := by omega
  obtain ⟨e11, f11⟩ := sylow_num (G := H) p11 h11H (by norm_num)
  obtain ⟨e13, f13⟩ := sylow_num (G := H) p13 h13H (by norm_num)
  have w11 : Nat.card (Sylow 11 H) = 1 :=
    of_divisors (P := fun d => d = 1) (by norm_num) e11 f11 (by decide)
  have w13 : Nat.card (Sylow 13 H) = 1 :=
    of_divisors (P := fun d => d = 1) (by norm_num) e13 f13 (by decide)
  obtain ⟨A⟩ : Nonempty (Sylow 11 H) := inferInstance
  obtain ⟨B⟩ : Nonempty (Sylow 13 H) := inferInstance
  have nA := normal_of_num p11 w11 A
  have nB := normal_of_num p13 w13 B
  have cA := sylow_card p11 h11H (by norm_num) A
  have cB := sylow_card p13 h13H (by norm_num) B
  have cyc : IsCyclic H := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := (A : Subgroup H)) 11 (by rw [cA])
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := (B : Subgroup H)) 13 (by rw [cB])
    have dis : Disjoint (A : Subgroup H) (B : Subgroup H) := by
      refine disjoint_iff.mpr (card_eq_one.mp ?_)
      have a := card_dvd_of_le (inf_le_left : (A : Subgroup H) ⊓ B ≤ A)
      have b := card_dvd_of_le (inf_le_right : (A : Subgroup H) ⊓ B ≤ B)
      rw [cA] at a
      rw [cB] at b
      exact Nat.dvd_one.mp (Nat.dvd_gcd a b)
    have com : Commute (x : H) (y : H) :=
      commute_of_normal_of_disjoint _ _ nA nB dis _ _ x.2 y.2
    have ox : orderOf (x : H) = 11 := by rw [orderOf_coe, hx]
    have oy : orderOf (y : H) = 13 := by rw [orderOf_coe, hy]
    refine isCyclic_of_orderOf_eq_card ((x : H) * y) ?_
    rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ox, oy]; norm_num), ox, oy, h11H]
  have up11 : Nat.card (Sylow 11 G) = 1 := by
    have n := (SylowSubgroupsAndNormalisers.normal_by_characteristic p11 H hH A nA).1
    have c : Nat.card ((A : Subgroup H).map H.subtype) = 11 := by
      rw [card_map_of_injective H.subtype_injective, cA]
    obtain ⟨S, hS⟩ := (ElementsOfPrimeOrder.sylow_iff p11 (h11 ▸ dvd_mul_right _ _)
      (by rw [hG]; norm_num) _).mpr c
    exact num_of_normal p11 S (hS ▸ n)
  have up13 : Nat.card (Sylow 13 G) = 1 := by
    have n := (SylowSubgroupsAndNormalisers.normal_by_characteristic p13 H hH B nB).1
    have c : Nat.card ((B : Subgroup H).map H.subtype) = 13 := by
      rw [card_map_of_injective H.subtype_injective, cB]
    obtain ⟨S, hS⟩ := (ElementsOfPrimeOrder.sylow_iff p13 (h13 ▸ dvd_mul_right _ _)
      (by rw [hG]; norm_num) _).mpr c
    exact num_of_normal p13 S (hS ▸ n)
  refine ⟨?_, up11, up13, normal_of_num p11 up11, normal_of_num p13 up13, H, hH, cH, cyc⟩
  exact not_simple_of H hH (by omega) (by omega)

/-! ### Affine groups `x ↦ a x + b` -/

@[ext]
structure Aff {K : Type*} [Field K] (A : Subgroup Kˣ) where
  a : A
  b : K

namespace Aff

variable {K : Type*} [Field K] {A : Subgroup Kˣ}

instance : Mul (Aff A) := ⟨fun g h => ⟨g.a * h.a, ((g.a : Kˣ) : K) * h.b + g.b⟩⟩
instance : One (Aff A) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff A) := ⟨fun g => ⟨g.a⁻¹, -((((g.a)⁻¹ : A) : Kˣ) : K) * g.b⟩⟩

@[simp] lemma mul_a (g h : Aff A) : (g * h).a = g.a * h.a := rfl
@[simp] lemma mul_b (g h : Aff A) : (g * h).b = ((g.a : Kˣ) : K) * h.b + g.b := rfl
@[simp] lemma one_a : (1 : Aff A).a = 1 := rfl
@[simp] lemma one_b : (1 : Aff A).b = 0 := rfl

instance : Group (Aff A) where
  mul_assoc g h k := by
    ext1
    · simp [mul_assoc]
    · simp only [mul_b, mul_a, Subgroup.coe_mul, Units.val_mul]; ring
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by
    ext1
    · show g.a⁻¹ * g.a = 1
      simp
    · show ((((g.a)⁻¹ : A) : Kˣ) : K) * g.b + -((((g.a)⁻¹ : A) : Kˣ) : K) * g.b = 0
      ring

def equivProd : Aff A ≃ A × K :=
  ⟨fun g => (g.a, g.b), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance [DecidableEq K] : DecidableEq (Aff A) := equivProd.decidableEq
instance [Fintype K] [Fintype A] : Fintype (Aff A) := Fintype.ofEquiv _ equivProd.symm
instance [Finite K] : Finite (Aff A) := Finite.of_equiv _ equivProd.symm

lemma card : Nat.card (Aff A) = Nat.card A * Nat.card K := by
  rw [Nat.card_congr equivProd, Nat.card_prod]

/-- the maps `x ↦ u (x - c) + c` -/
def fix (B : Subgroup A) (c : K) : B →* Aff A :=
  MonoidHom.mk' (fun u => ⟨u.1, c - ((u.1 : Kˣ) : K) * c⟩) (fun u v => by
    ext1
    · rfl
    · simp only [mul_b, Subgroup.coe_mul, Units.val_mul]; ring)

lemma fix_injective (B : Subgroup A) (c : K) : Function.Injective (fix B c) := fun _ _ e =>
  Subtype.ext (congrArg Aff.a e)

lemma fix_range (B : Subgroup A) (hB : B ≠ ⊥) :
    Function.Injective (fun c : K => (fix B c).range) := by
  intro c d e
  obtain ⟨⟨u, hu⟩, u1⟩ := B.ne_bot_iff_exists_ne_one.mp hB
  have mem : fix B c ⟨u, hu⟩ ∈ (fix B d).range := by
    have e' : (fix B c).range = (fix B d).range := e
    rw [← e']; exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := mem
  have ha : (v : A) = u := congrArg Aff.a hv
  have hb : d - (((v : A) : Kˣ) : K) * d = c - (((u : A) : Kˣ) : K) * c := congrArg Aff.b hv
  rw [ha] at hb
  have hne : (((u : A) : Kˣ) : K) ≠ 1 := by
    intro h
    apply u1
    have : ((u : A) : Kˣ) = 1 := Units.val_eq_one.mp h
    exact Subtype.ext (Subtype.ext this)
  have : (1 - (((u : A) : Kˣ) : K)) * (c - d) = 0 := by linear_combination -hb
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hne
  · exact sub_eq_zero.mp h

/-- one subgroup of order `p` for each point, so at least `|K|` Sylow `p`-subgroups -/
lemma many [Finite K] {p m : ℕ} (hp : p.Prime) (B : Subgroup A) (hB : Nat.card B = p)
    (h : Nat.card (Aff A) = p * m) (hm : ¬ p ∣ m) : Nat.card K ≤ Nat.card (Sylow p (Aff A)) := by
  have := Fact.mk hp
  have nb : B ≠ ⊥ := by
    rintro rfl
    rw [card_bot] at hB
    exact hp.one_lt.ne hB
  have c : ∀ c : K, Nat.card (fix B c).range = p := fun c => by
    rw [← Nat.card_congr (MonoidHom.ofInjective (fix_injective B c)).toEquiv, hB]
  have ex : ∀ x : K, ∃ S : Sylow p (Aff A), (S : Subgroup (Aff A)) = (fix B x).range := fun x =>
    (ElementsOfPrimeOrder.sylow_iff hp (h ▸ dvd_mul_right _ _)
      (by rw [h, sq]; exact fun d => hm (Nat.dvd_of_mul_dvd_mul_left hp.pos d)) _).mpr (c x)
  choose S hS using ex
  refine Nat.card_le_card_of_injective S (fun x y e => fix_range B nb ?_)
  show (fix B x).range = (fix B y).range
  rw [← hS x, ← hS y, e]

end Aff

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- the units with `u ^ 3 = 1` -/
def cube (p : ℕ) : Subgroup (ZMod p)ˣ := (powMonoidHom 3).ker

instance (p : ℕ) [NeZero p] : DecidablePred (· ∈ cube p) := fun u =>
  decidable_of_iff (u ^ 3 = 1) Iff.rfl

instance : DecidablePred (· ∈ (⊤ : Subgroup (ZMod 7)ˣ)) := fun u => isTrue (mem_top u)

abbrev F21 := Aff (cube 7)
abbrev F39 := Aff (cube 13)
abbrev AGL7 := Aff (⊤ : Subgroup (ZMod 7)ˣ)

lemma card_cube7 : Nat.card (cube 7) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma card_cube13 : Nat.card (cube 13) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma card_F21 : Nat.card F21 = 21 := by
  rw [Aff.card, card_cube7, Nat.card_zmod]
lemma card_F39 : Nat.card F39 = 39 := by
  rw [Aff.card, card_cube13, Nat.card_zmod]
lemma card_AGL7 : Nat.card AGL7 = 42 := by
  rw [Aff.card, card_top, Nat.card_eq_fintype_card, Nat.card_zmod, ZMod.card_units]

lemma card_C (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

/-! ### Exercise 6 -/

lemma exists_normal_of_num {G : Type*} [Group G] [Finite G] {p m : ℕ} (hp : p.Prime)
    (h : Nat.card G = p * m) (hm : ¬ p ∣ m) (one : Nat.card (Sylow p G) = 1) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p := by
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact ⟨P, normal_of_num hp one P, sylow_card hp h hm P⟩

lemma not_dvd_mul_primes {r a b : ℕ} (hr : r.Prime) (ha : a.Prime) (hb : b.Prime) (h1 : r ≠ a)
    (h2 : r ≠ b) : ¬ r ∣ a * b := by
  intro h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact h1 ((Nat.prime_dvd_prime_iff_eq hr ha).mp h)
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hr hb).mp h)

lemma quot_one {r a n : ℕ} (ha : a.Prime) (hlt : a < r) (d : n ∣ a) (h : n % r = 1) : n = 1 := by
  rcases (Nat.dvd_prime ha).mp d with rfl | rfl
  · rfl
  · rw [Nat.mod_eq_of_lt hlt] at h
    exact h

lemma six_abc {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p < q) (qr : q < r)
    (G : Type*) [Group G] (hG : Nat.card G = p * q * r) :
    (Nat.card (Sylow r G) = 1 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = q * r) ∧
    (Nat.card (Sylow q G) = 1 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = q * r) ∧
    (Nat.card (Sylow p G) = 1 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p * r) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos).ne')
  have pr : p < r := pq.trans qr
  have nqp : ¬ q ∣ p := fun d => (Nat.le_of_dvd hp.pos d).not_gt pq
  have nrp : ¬ r ∣ p := fun d => (Nat.le_of_dvd hp.pos d).not_gt pr
  have nrq : ¬ r ∣ q := fun d => (Nat.le_of_dvd hq.pos d).not_gt qr
  refine ⟨fun one => ?_, fun one => ?_, fun one => ?_⟩
  · obtain ⟨N, hN, cN⟩ := exists_normal_of_num (G := G) (p := r) (m := p * q) hr
      (by rw [hG]; ring) (not_dvd_mul_primes hr hp hq pr.ne' qr.ne') one
    obtain ⟨H, h1, h2⟩ := lift N (a := r) (r := q) (s := p) cN hr.pos (by rw [hG]; ring) hq nqp
      (fun n d h => quot_one hp pq d h)
    exact ⟨H, h1, by rw [h2, mul_comm]⟩
  · obtain ⟨N, hN, cN⟩ := exists_normal_of_num (G := G) (p := q) (m := p * r) hq
      (by rw [hG]; ring) (not_dvd_mul_primes hq hp hr pq.ne' qr.ne) one
    obtain ⟨H, h1, h2⟩ := lift N (a := q) (r := r) (s := p) cN hq.pos (by rw [hG]; ring) hr nrp
      (fun n d h => quot_one hp pr d h)
    exact ⟨H, h1, h2⟩
  · obtain ⟨N, hN, cN⟩ := exists_normal_of_num (G := G) (p := p) (m := q * r) hp
      (by rw [hG]; ring) (not_dvd_mul_primes hp hq hr pq.ne pr.ne) one
    obtain ⟨H, h1, h2⟩ := lift N (a := p) (r := r) (s := q) cN hp.pos (by rw [hG]; ring) hr nrq
      (fun n d h => quot_one hq qr d h)
    exact ⟨H, h1, h2⟩

abbrev W42 := F21 × Multiplicative (ZMod 2)

lemma card_W42 : Nat.card W42 = 42 := by
  rw [Nat.card_prod, card_F21, card_C]

set_option maxRecDepth 20000 in
lemma two_W42 : Nat.card (Sylow 2 W42) = 1 := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have e := num_by_elements (G := W42) (m := 21) p2 card_W42 (by norm_num)
  have : (Finset.univ.filter fun x : W42 => x ^ 2 = 1 ∧ x ≠ 1).card = 1 := by decide +kernel
  omega

set_option maxRecDepth 20000 in
lemma three_W42 : Nat.card (Sylow 3 W42) = 7 := by
  have p3 : Nat.Prime 3 := by norm_num
  have h : Nat.card W42 = 3 * 14 := by rw [card_W42]
  have e := num_by_elements (G := W42) p3 h (by norm_num)
  have : (Finset.univ.filter fun x : W42 => x ^ 3 = 1 ∧ x ≠ 1).card = 14 := by decide +kernel
  omega

set_option maxRecDepth 20000 in
lemma no_six : ¬ ∃ H : Subgroup W42, H.Normal ∧ Nat.card H = 6 := by
  rintro ⟨H, hH, cH⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [cH]; norm_num)
  have ox : (x : W42) ^ 3 = 1 ∧ (x : W42) ≠ 1 := by
    rw [← orderOf_eq_prime_iff, orderOf_coe]; exact hx
  have key : ∀ y : W42, y ^ 3 = 1 → y ≠ 1 → ∃ g h : W42,
      (g * y * g⁻¹) * y ≠ y * (g * y * g⁻¹) ∧ h = g * y * g⁻¹ := by
    have k : ∀ y : W42, y ^ 3 = 1 → y ≠ 1 → ∃ g : W42,
        (g * y * g⁻¹) * y ≠ y * (g * y * g⁻¹) := by decide +kernel
    intro y a b
    obtain ⟨g, hg⟩ := k y a b
    exact ⟨g, _, hg, rfl⟩
  obtain ⟨g, _, ne, -⟩ := key x ox.1 ox.2
  have hm : g * (x : W42) * g⁻¹ ∈ H := hH.conj_mem _ x.2 g
  -- a group of order 6 has only one subgroup of order 3
  have h3 : Nat.card H = 3 * 2 := by rw [cH]
  obtain ⟨d, m1⟩ := sylow_num (G := H) (p := 3) (m := 2) (by norm_num) h3 (by norm_num)
  have one : Nat.card (Sylow 3 H) = 1 :=
    of_divisors (P := fun d => d = 1) (by norm_num) d m1 (by decide)
  obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
  have nP := normal_of_num (by norm_num) one P
  have cP := sylow_card (G := H) (p := 3) (m := 2) (by norm_num) h3 (by norm_num) P
  have mem : ∀ z : H, (z : W42) ^ 3 = 1 → z ∈ (P : Subgroup H) := by
    intro z hz
    have hz' : z ^ 3 = 1 := Subtype.ext hz
    have pz : IsPGroup 3 (zpowers z) := by
      rintro ⟨w, hw⟩
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hw
      refine ⟨1, Subtype.ext ?_⟩
      show (z ^ k) ^ (3 ^ 1) = 1
      rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz', one_zpow]
    obtain ⟨Q, hQ⟩ := pz.exists_le_sylow
    have : Subsingleton (Sylow 3 H) := (Nat.card_eq_one_iff_unique.mp one).1
    rw [Subsingleton.elim P Q]
    exact hQ (mem_zpowers z)
  have a : x ∈ (P : Subgroup H) := mem x ox.1
  have b : (⟨_, hm⟩ : H) ∈ (P : Subgroup H) := by
    refine mem _ ?_
    show (g * (x : W42) * g⁻¹) ^ 3 = 1
    rw [conj_pow, ox.1, mul_one, mul_inv_cancel]
  have : IsCyclic (P : Subgroup H) := isCyclic_of_prime_card (p := 3) cP
  letI := IsCyclic.commGroup (α := (P : Subgroup H))
  have c := mul_comm (⟨_, b⟩ : (P : Subgroup H)) ⟨x, a⟩
  exact ne (congrArg (fun z : (P : Subgroup H) => ((z : H) : W42)) c)

/-- x.grp.sylow.counting-elements.06.solution -/
theorem orderPQR :
    (∀ (p q r : ℕ), p.Prime → q.Prime → r.Prime → p < q → q < r →
      ∀ (G : Type*) [Group G], Nat.card G = p * q * r →
      (Nat.card (Sylow r G) = 1 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = q * r) ∧
      (Nat.card (Sylow q G) = 1 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = q * r) ∧
      (Nat.card (Sylow p G) = 1 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p * r)) ∧
    Nat.card W42 = 42 ∧ Nat.card (Sylow 2 W42) = 1 ∧ Nat.card (Sylow 3 W42) = 7 ∧
    (∀ S : Sylow 3 W42, ¬ (S : Subgroup W42).Normal) ∧
    (¬ ∃ H : Subgroup W42, H.Normal ∧ Nat.card H = 6) ∧
    (∃ H : Subgroup W42, H.Normal ∧ Nat.card H = 14) := by
  refine ⟨fun p q r hp hq hr pq qr G _ hG => six_abc hp hq hr pq qr G hG, card_W42, two_W42,
    three_W42, fun S n => ?_, no_six, ?_⟩
  · have := num_of_normal (by norm_num) S n
    rw [three_W42] at this
    omega
  have h := (six_abc (p := 2) (q := 3) (r := 7) Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) W42 (by rw [card_W42])).2.2 two_W42
  exact h

/-! ### Exercise 7 -/

set_option maxRecDepth 20000 in
/-- x.grp.sylow.counting-elements.07.solution -/
theorem orderLines :
    (∀ (p q : ℕ), p.Prime → q.Prime → p < q → ∀ (G : Type*) [Group G], Nat.card G = p ^ 2 * q →
      -- C
      ((Nat.card (Sylow q G) ∣ p ^ 2 ∧ Nat.card (Sylow q G) % q = 1 ∧
        (Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = p ∨ Nat.card (Sylow q G) = p ^ 2) ∧
        p % q ≠ 1) ∧
      -- F
      ((Nat.card (Sylow q G) = 1 ∧ ∀ Q : Sylow q G, (Q : Subgroup G).Normal) ∨
        Nat.card (Sylow q G) = p ^ 2) ∧
      -- A, B, E
      (Nat.card (Sylow q G) = p ^ 2 →
        {x : G | orderOf x = q}.ncard = p ^ 2 * (q - 1) ∧
        {x : G | orderOf x ≠ q}.ncard = p ^ 2 ∧
        (∀ P : Sylow p G, (P : Set G) = {x : G | orderOf x ≠ q}) ∧
        Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, (P : Subgroup G).Normal))) ∧
    -- line D is false
    (Nat.card (DihedralGroup 6) = 2 ^ 2 * 3 ∧
      ∃ P Q : Sylow 2 (DihedralGroup 6), P ≠ Q ∧ (P : Subgroup (DihedralGroup 6)) ⊓ Q ≠ ⊥) ∧
    -- line G is false
    (Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 ∧
      ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 3 → H.index = 4 ∧ ¬ H.Normal) := by
  refine ⟨fun p q hp hq pq G _ hG => ?_, ?_, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos 2) hq.pos).ne')
    have := Fact.mk hp
    have := Fact.mk hq
    have hG' : Nat.card G = q * p ^ 2 := by rw [hG, mul_comm]
    have nqp : ¬ q ∣ p := fun d => (Nat.le_of_dvd hp.pos d).not_gt pq
    have nq : ¬ q ∣ p ^ 2 := fun d => nqp (hq.dvd_of_dvd_pow d)
    have npq : ¬ p ∣ q := fun d => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
    obtain ⟨d, m1⟩ := sylow_num hq hG' nq
    have pm : p % q ≠ 1 := by
      rw [Nat.mod_eq_of_lt pq]; exact hp.one_lt.ne'
    have vals : Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = p ∨
        Nat.card (Sylow q G) = p ^ 2 := by
      obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp d
      interval_cases j
      · left; simpa using e
      · right; left; simpa using e
      · right; right; exact e
    have F : Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = p ^ 2 := by
      rcases vals with a | a | a
      · exact Or.inl a
      · rw [a] at m1; exact absurd m1 pm
      · exact Or.inr a
    refine ⟨⟨d, m1, vals, pm⟩, F.imp (fun a => ⟨a, normal_of_num hq a⟩) id, fun many => ?_⟩
    have A : {x : G | orderOf x = q}.ncard = p ^ 2 * (q - 1) := by
      rw [order_count hq hG' nq, many, mul_comm]
    have B : {x : G | orderOf x ≠ q}.ncard = p ^ 2 := by
      have c := Set.ncard_add_ncard_compl {x : G | orderOf x = q}
      have e : {x : G | orderOf x = q}ᶜ = {x : G | orderOf x ≠ q} := rfl
      rw [e, A, hG] at c
      have : p ^ 2 * (q - 1) + p ^ 2 = p ^ 2 * q := by
        rw [← Nat.mul_succ]; congr 1; have := hq.pos; omega
      omega
    have E : ∀ P : Sylow p G, (P : Set G) = {x : G | orderOf x ≠ q} := by
      intro P
      have cP : Nat.card (P : Subgroup G) = p ^ 2 := by
        rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero,
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd npq]
      refine Set.eq_of_subset_of_ncard_le (fun x hx h => ?_) ?_ (Set.toFinite _)
      · have a : orderOf (⟨x, hx⟩ : (P : Subgroup G)) ∣ p ^ 2 := cP ▸ orderOf_dvd_natCard _
        rw [Subgroup.orderOf_mk, h] at a
        exact nq a
      · rw [B, ← cP]; exact le_of_eq (Nat.card_coe_set_eq _)
    have one : Nat.card (Sylow p G) = 1 := by
      have : Subsingleton (Sylow p G) :=
        ⟨fun P Q => Sylow.ext (SetLike.coe_injective ((E P).trans (E Q).symm))⟩
      obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
      exact Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨P⟩⟩
    exact ⟨A, B, E, one, normal_of_num hp one⟩
  · have c : Nat.card (DihedralGroup 6) = 2 ^ 2 * 3 := by rw [DihedralGroup.nat_card]; norm_num
    refine ⟨c, ?_⟩
    have := Fact.mk Nat.prime_two
    let z : DihedralGroup 6 := DihedralGroup.r 3
    have z1 : z ≠ 1 := by decide
    have zc : ∀ g : DihedralGroup 6, g * z * g⁻¹ = z := by decide
    have zP : ∀ P : Sylow 2 (DihedralGroup 6), z ∈ (P : Subgroup (DihedralGroup 6)) := by
      intro P
      have pz : IsPGroup 2 (zpowers z) := by
        have : Nat.card (zpowers z) = 2 ^ 1 := by
          rw [Nat.card_zpowers, pow_one]
          exact orderOf_eq_prime (by decide) z1
        exact IsPGroup.of_card this
      obtain ⟨Q, hQ⟩ := pz.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (DihedralGroup 6) Q P
      subst hg
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have : (MulAut.conj g)⁻¹ • z = z := by
        show (MulAut.conj g).symm z = z
        rw [MulEquiv.symm_apply_eq, MulAut.conj_apply, zc]
      rw [this]
      exact hQ (mem_zpowers z)
    have two : ∀ x : DihedralGroup 6, x ^ 2 = 1 → IsPGroup 2 (zpowers x) := by
      intro x hx
      rintro ⟨w, hw⟩
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hw
      refine ⟨1, Subtype.ext ?_⟩
      show (x ^ k) ^ (2 ^ 1) = 1
      rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]
    obtain ⟨P, hP⟩ := (two (DihedralGroup.sr 0) (by decide)).exists_le_sylow
    obtain ⟨Q, hQ⟩ := (two (DihedralGroup.sr 1) (by decide)).exists_le_sylow
    refine ⟨P, Q, fun e => ?_, fun e => ?_⟩
    · have a := hP (mem_zpowers _)
      have b := hQ (mem_zpowers _)
      rw [← e] at b
      have m := mul_mem a b
      have cP : Nat.card (P : Subgroup (DihedralGroup 6)) = 4 := by
        rw [P.card_eq_multiplicity, c, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
        norm_num
      have d := orderOf_dvd_natCard (⟨_, m⟩ : (P : Subgroup (DihedralGroup 6)))
      rw [Subgroup.orderOf_mk, cP] at d
      have d' := orderOf_dvd_iff_pow_eq_one.mp d
      exact absurd d' (by decide)
    · have : z ∈ (P : Subgroup (DihedralGroup 6)) ⊓ Q := ⟨zP P, zP Q⟩
      rw [e, mem_bot] at this
      exact z1 this
  · have c : Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    refine ⟨c, fun H hH => ⟨?_, fun n => ?_⟩⟩
    · have := H.card_mul_index
      rw [hH, c] at this
      omega
    · have p3 : Nat.Prime 3 := by norm_num
      have c3 : Nat.card (alternatingGroup (Fin 4)) = 3 * 4 := by rw [c]; norm_num
      obtain ⟨S, hS⟩ := (ElementsOfPrimeOrder.sylow_iff p3 (c3 ▸ dvd_mul_right _ _)
        (by rw [c]; norm_num) H).mpr hH
      have one := num_of_normal p3 S (hS ▸ n)
      have e := num_by_elements (G := alternatingGroup (Fin 4)) p3 c3 (by norm_num)
      have : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1).card = 8 := by
        decide +kernel
      omega

/-! ### Exercise 8 -/

/-- x.grp.sylow.counting-elements.08.solution -/
theorem mersenneStep (k q : ℕ) (hk : 2 ≤ k) (hq : q = 2 ^ k - 1) :
    (∀ j, 1 ≤ j → j ≤ k - 1 →
      2 ≤ 2 ^ j ∧ 2 ^ j ≤ 2 ^ (k - 1) ∧ 2 ^ (k - 1) < q ∧ 2 ^ j % q = 2 ^ j ∧ 2 ^ j % q ≠ 1) ∧
    2 ^ k = q + 1 ∧ 2 ^ k % q = 1 ∧
    (∀ j, j ≤ k → 2 ^ j % q = 1 → j = 0 ∨ j = k) ∧
    (∀ (G : Type*) [Group G], q.Prime → Nat.card G = 2 ^ k * q →
      (∀ Q : Sylow q G, Nat.card (Q : Subgroup G) = q) ∧
      (Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = 2 ^ k)) := by
  have k1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have lt : 2 ^ (k - 1) < q := by omega
  have e : 2 ^ k = q + 1 := by omega
  have top : 2 ^ k % q = 1 := by
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have mid : ∀ j, 1 ≤ j → j ≤ k - 1 →
      2 ≤ 2 ^ j ∧ 2 ^ j ≤ 2 ^ (k - 1) ∧ 2 ^ (k - 1) < q ∧ 2 ^ j % q = 2 ^ j ∧ 2 ^ j % q ≠ 1 := by
    intro j a b
    have l : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) a
    have u : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) b
    have m : 2 ^ j % q = 2 ^ j := Nat.mod_eq_of_lt (by omega)
    exact ⟨l, u, lt, m, by omega⟩
  have vals : ∀ j, j ≤ k → 2 ^ j % q = 1 → j = 0 ∨ j = k := by
    intro j a b
    by_contra h
    exact (mid j (by omega) (by omega)).2.2.2.2 b
  refine ⟨mid, e, top, vals, fun G _ prime hG => ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact (Nat.mul_pos (pow_pos two_pos _) prime.pos).ne')
  have nq : ¬ q ∣ 2 ^ k := fun d => by
    rw [Nat.dvd_iff_mod_eq_zero, top] at d; omega
  have hG' : Nat.card G = q * 2 ^ k := by rw [hG, mul_comm]
  refine ⟨sylow_card prime hG' nq, ?_⟩
  obtain ⟨d, m1⟩ := sylow_num prime hG' nq
  obtain ⟨j, hj, f⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rw [f] at m1 ⊢
  rcases vals j hj m1 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Exercise 9 -/

abbrev S4 := Equiv.Perm (Fin 4)

def dt : Fin 3 → S4 :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2]

def C4 (i : Fin 3) : Subgroup S4 := centralizer {dt i}

instance (i : Fin 3) : DecidablePred (· ∈ C4 i) := fun g =>
  decidable_of_iff (g * dt i = dt i * g) mem_centralizer_singleton_iff.symm

set_option maxRecDepth 20000 in
/-- x.grp.sylow.counting-elements.09.solution -/
theorem S4Count :
    -- steps (1) and (2)
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G), Nat.card H = 3 → Nat.card K = 3 →
      H ≠ K → H ⊓ K = ⊥) ∧
    -- steps (1) and (2) for every group of order 24
    (∀ (G : Type*) [Group G], Nat.card G = 24 →
      (∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3) ∧
      (Nat.card (Sylow 3 G) = 4 → {g : G | orderOf g = 3}.ncard = 8) ∧
      (∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 8 ∧ ((P : Set G) \ {1}).ncard = 7 ∧
        ∀ g ∈ (P : Subgroup G), g ≠ 1 → orderOf g = 2 ∨ orderOf g = 4 ∨ orderOf g = 8)) ∧
    Nat.card S4 = 24 ∧ Nat.card (Sylow 3 S4) = 4 ∧ Nat.card (Sylow 2 S4) = 3 ∧
    (∀ P : Sylow 2 S4, Nat.card (P : Subgroup S4) = 8) ∧
    -- step (3) fails
    (∀ P Q : Sylow 2 S4, P ≠ Q → Nat.card ((P : Subgroup S4) ⊓ Q : Subgroup S4) = 4 ∧
      ∀ g : S4, (g ∈ (P : Subgroup S4) ∧ g ∈ (Q : Subgroup S4)) ↔ (g = 1 ∨ ∃ i, g = dt i)) ∧
    {g : S4 | ∃ P : Sylow 2 S4, g ∈ (P : Subgroup S4)}.ncard = 16 ∧
    {g : S4 | g ≠ 1 ∧ ∃ j, orderOf g = 2 ^ j}.ncard = 15 ∧
    {g : S4 | orderOf g = 3}.ncard = 8 ∧ 1 + 8 + 15 = 24 := by
  have c24 : Nat.card S4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have p3 : Nat.Prime 3 := by norm_num
  have := Fact.mk Nat.prime_two
  have e8 : (Finset.univ.filter fun x : S4 => x ^ 3 = 1 ∧ x ≠ 1).card = 8 := by decide +kernel
  have o3 : {g : S4 | orderOf g = 3}.ncard = 8 := by rw [order_set p3, e8]
  have n3 : Nat.card (Sylow 3 S4) = 4 := by
    have e := order_count (G := S4) (p := 3) (m := 8) p3 (by rw [c24]) (by norm_num)
    omega
  have c8 : ∀ P : Sylow 2 S4, Nat.card (P : Subgroup S4) = 8 := by
    intro P
    rw [P.card_eq_multiplicity, c24, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    norm_num
  have cC : ∀ i, Nat.card (C4 i) = 8 := by
    intro i
    rw [Nat.card_eq_fintype_card]
    revert i
    decide +kernel
  have sy : ∀ i, ∃ P : Sylow 2 S4, (P : Subgroup S4) = C4 i := by
    intro i
    have pg : IsPGroup 2 (C4 i) := IsPGroup.of_card (n := 3) (by rw [cC]; norm_num)
    obtain ⟨P, hP⟩ := pg.exists_le_sylow
    exact ⟨P, (eq_of_le_of_card_ge hP (by rw [cC, c8])).symm⟩
  choose S hS using sy
  have dist : ∀ i j : Fin 3, i ≠ j → ∃ g : S4, g ∈ C4 i ∧ g ∉ C4 j := by decide +kernel
  have inj : Function.Injective S := by
    intro i j e
    by_contra h
    obtain ⟨g, a, b⟩ := dist i j h
    rw [← hS i, e, hS j] at a
    exact b a
  have n2 : Nat.card (Sylow 2 S4) = 3 := by
    have le := Nat.card_le_card_of_injective S inj
    rw [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at le
    obtain ⟨P⟩ : Nonempty (Sylow 2 S4) := inferInstance
    have hi : (P : Subgroup S4).index = 3 := by
      have := (P : Subgroup S4).card_mul_index
      rw [c8, c24] at this
      omega
    have d := hi ▸ P.card_dvd_index
    have := Nat.le_of_dvd (by norm_num) d
    omega
  have surj : Function.Surjective S :=
    ((Nat.bijective_iff_injective_and_card S).mpr ⟨inj, by rw [n2, Nat.card_fin]⟩).2
  have meet : ∀ i j : Fin 3, i ≠ j → ∀ g : S4,
      (g ∈ C4 i ∧ g ∈ C4 j) ↔ (g = 1 ∨ ∃ i, g = dt i) := by decide +kernel
  have mcard : (Finset.univ.filter fun g : S4 => g = 1 ∨ ∃ i, g = dt i).card = 4 := by
    decide +kernel
  have inter : ∀ P Q : Sylow 2 S4, P ≠ Q →
      Nat.card ((P : Subgroup S4) ⊓ Q : Subgroup S4) = 4 ∧
      ∀ g : S4, (g ∈ (P : Subgroup S4) ∧ g ∈ (Q : Subgroup S4)) ↔ (g = 1 ∨ ∃ i, g = dt i) := by
    intro P Q ne
    obtain ⟨i, rfl⟩ := surj P
    obtain ⟨j, rfl⟩ := surj Q
    have h : i ≠ j := fun e => ne (e ▸ rfl)
    have m : ∀ g : S4, (g ∈ (S i : Subgroup S4) ∧ g ∈ (S j : Subgroup S4)) ↔
        (g = 1 ∨ ∃ i, g = dt i) := by
      intro g
      rw [hS, hS]
      exact meet i j h g
    refine ⟨?_, m⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun g : S4 => g = 1 ∨ ∃ i, g = dt i) (fun g => Subgroup.mem_inf.trans (m g))),
      Nat.card_eq_fintype_card, Fintype.card_subtype, mcard]
  have un : {g : S4 | ∃ P : Sylow 2 S4, g ∈ (P : Subgroup S4)}.ncard = 16 := by
    have e : {g : S4 | ∃ P : Sylow 2 S4, g ∈ (P : Subgroup S4)} =
        ((Finset.univ.filter fun g : S4 => ∃ i, g ∈ C4 i) : Set S4) := by
      ext g
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨P, h⟩
        obtain ⟨i, rfl⟩ := surj P
        exact ⟨i, hS i ▸ h⟩
      · rintro ⟨i, h⟩
        exact ⟨S i, (hS i).symm ▸ h⟩
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  have tw : {g : S4 | g ≠ 1 ∧ ∃ j, orderOf g = 2 ^ j}.ncard = 15 := by
    have e : {g : S4 | g ≠ 1 ∧ ∃ j, orderOf g = 2 ^ j} =
        ((Finset.univ.filter fun g : S4 => g ≠ 1 ∧ g ^ 8 = 1) : Set S4) := by
      ext g
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
      · rintro ⟨j, hj⟩
        have d : orderOf g ∣ 24 := c24 ▸ orderOf_dvd_natCard g
        rw [hj] at d
        have : j ≤ 3 := by
          have c : Nat.Coprime (2 ^ j) 3 := Nat.Coprime.pow_left _ (by norm_num)
          have : 2 ^ j ∣ 2 ^ 3 := c.dvd_of_dvd_mul_right (by simpa using d)
          exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this
        exact orderOf_dvd_iff_pow_eq_one.mp (hj ▸ pow_dvd_pow 2 this)
      · have d : orderOf g ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one h
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
        exact ⟨j, hj⟩
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  have gen : ∀ (G : Type _) [Group G], Nat.card G = 24 →
      (∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3) ∧
      (Nat.card (Sylow 3 G) = 4 → {g : G | orderOf g = 3}.ncard = 8) ∧
      (∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 8 ∧ ((P : Set G) \ {1}).ncard = 7 ∧
        ∀ g ∈ (P : Subgroup G), g ≠ 1 → orderOf g = 2 ∨ orderOf g = 4 ∨ orderOf g = 8) := by
    intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h3 : Nat.card G = 3 * 8 := by rw [hG]
    refine ⟨fun P => sylow_card p3 h3 (by norm_num) P, fun four => ?_, fun P => ?_⟩
    · rw [order_count p3 h3 (by norm_num), four]
    have cP : Nat.card (P : Subgroup G) = 8 := by
      rw [P.card_eq_multiplicity, hG, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
      norm_num
    refine ⟨cP, ?_, fun g hg ne => ?_⟩
    · have c : (P : Set G).ncard = 8 := (Nat.card_coe_set_eq _).symm.trans cP
      rw [Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (P : Set G) from P.one_mem), c]
    · have d : orderOf (⟨g, hg⟩ : (P : Subgroup G)) ∣ 2 ^ 3 := by
        rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← cP]; exact orderOf_dvd_natCard _
      rw [Subgroup.orderOf_mk] at d
      obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      have n1 : orderOf g ≠ 1 := fun h => ne (orderOf_eq_one_iff.mp h)
      interval_cases j
      · exact absurd (by simpa using e) n1
      · exact Or.inl (by simpa using e)
      · exact Or.inr (Or.inl (by simpa using e))
      · exact Or.inr (Or.inr (by simpa using e))
  exact ⟨fun G _ _ H K hH hK ne => ElementsOfPrimeOrder.meet p3 hH hK ne, gen, c24, n3, n2, c8,
    inter, un, tw, o3, rfl⟩

/-! ### Exercise 10 -/

abbrev C7S3 := Multiplicative (ZMod 7) × Equiv.Perm (Fin 3)

set_option maxRecDepth 40000 in
/-- x.grp.sylow.counting-elements.10.solution -/
theorem order42 :
    -- (a)
    (Nat.card AGL7 = 42 ∧ Nat.card (Sylow 3 AGL7) = 7) ∧
    (Nat.card W42 = 42 ∧ Nat.card (Sylow 3 W42) = 7) ∧
    -- (b)
    (Nat.card C7S3 = 42 ∧ Nat.card (Sylow 2 C7S3) = 3 ∧
      ∀ x : C7S3, orderOf x = 2 ↔ x.1 = 1 ∧ ∃ a b : Fin 3, a ≠ b ∧ x.2 = Equiv.swap a b) ∧
    -- (c)
    (∀ (G : Type*) [Group G], Nat.card G = 42 → Nat.card (Sylow 7 G) = 1) ∧
    -- the values of n₂
    (∀ (G : Type*) [Group G], Nat.card G = 42 → Nat.card (Sylow 2 G) ∣ 21) ∧
    (Nat.card (Multiplicative (ZMod 42)) = 42 ∧
      Nat.card (Sylow 2 (Multiplicative (ZMod 42))) = 1) ∧
    Nat.card (Sylow 2 W42) = 1 ∧
    (Nat.card (Multiplicative (ZMod 3) × DihedralGroup 7) = 42 ∧
      Nat.card (Sylow 2 (Multiplicative (ZMod 3) × DihedralGroup 7)) = 7) ∧
    Nat.card (Sylow 2 AGL7) = 7 ∧
    (Nat.card (DihedralGroup 21) = 42 ∧ Nat.card (Sylow 2 (DihedralGroup 21)) = 21) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have two : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ), Nat.card G = 42 →
      (Finset.univ.filter fun x : G => x ^ 2 = 1 ∧ x ≠ 1).card = n → Nat.card (Sylow 2 G) = n := by
    intro G _ _ _ n c h
    have e := num_by_elements (G := G) (m := 21) p2 c (by norm_num)
    omega
  have a3 : Nat.card (Sylow 3 AGL7) = 7 := by
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (⊤ : Subgroup (ZMod 7)ˣ)) 3 (by
      rw [card_top, Nat.card_eq_fintype_card, ZMod.card_units]; norm_num)
    have h : Nat.card AGL7 = 3 * 14 := by rw [card_AGL7]
    have le := Aff.many (K := ZMod 7) p3 (zpowers u) (by rw [Nat.card_zpowers, hu]) h (by norm_num)
    rw [Nat.card_zmod] at le
    obtain ⟨d, m1⟩ := sylow_num p3 h (by norm_num)
    exact of_divisors (P := fun d => 7 ≤ d → d = 7) (by norm_num) d m1 (by decide) le
  have c73 : Nat.card C7S3 = 42 := by
    rw [Nat.card_prod, card_C, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have cD : Nat.card (Multiplicative (ZMod 3) × DihedralGroup 7) = 42 := by
    rw [Nat.card_prod, card_C, DihedralGroup.nat_card]
  have cD21 : Nat.card (DihedralGroup 21) = 42 := by rw [DihedralGroup.nat_card]
  refine ⟨⟨card_AGL7, a3⟩, ⟨card_W42, three_W42⟩, ⟨c73, two C7S3 3 c73 (by decide +kernel), ?_⟩,
    ?_, ?_, ⟨card_C 42, two _ 1 (card_C 42) (by decide +kernel)⟩, two_W42,
    ⟨cD, two _ 7 cD (by decide +kernel)⟩, two AGL7 7 card_AGL7 (by decide +kernel),
    cD21, two _ 21 cD21 (by decide +kernel)⟩
  · intro x
    have : Fact (Nat.Prime 2) := ⟨p2⟩
    rw [orderOf_eq_prime_iff]
    revert x
    decide +kernel
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨d, m1⟩ := sylow_num (G := G) (m := 6) p7 (by rw [hG]) (by norm_num)
    exact of_divisors (P := fun d => d = 1) (by norm_num) d m1 (by decide)
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact (sylow_num (G := G) (m := 21) p2 (by rw [hG]) (by norm_num)).1

/-! ### Exercise 11 -/

set_option maxRecDepth 20000 in
/-- x.grp.sylow.counting-elements.11.solution -/
theorem A4NoSix :
    {x : alternatingGroup (Fin 4) | orderOf x = 3}.ncard = 8 ∧
    (∀ x : alternatingGroup (Fin 4), orderOf x = 3 ↔ (x : Equiv.Perm (Fin 4)).IsThreeCycle) ∧
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6 := by
  have p3 : Nat.Prime 3 := by norm_num
  have : Fact (Nat.Prime 3) := ⟨p3⟩
  refine ⟨?_, fun x => ?_, ?_⟩
  · rw [order_set p3]
    decide +kernel
  · rw [orderOf_eq_prime_iff, ← card_supportFinset_eq_three_iff]
    revert x
    decide +kernel
  · rintro ⟨H, hH⟩
    have c : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [hH, c] at this
      omega
    have sub : {x : alternatingGroup (Fin 4) | x ^ 3 = 1} ⊆ (H : Set _) := by
      intro x hx
      have e : (x ^ 2) ^ 2 = x := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hx, one_mul, pow_one]
      rw [← e]
      exact sq_mem_of_index_two hi _
    have nine : {x : alternatingGroup (Fin 4) | x ^ 3 = 1}.ncard = 9 := by
      have e : {x : alternatingGroup (Fin 4) | x ^ 3 = 1} =
          ((Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1) : Set _) := by
        ext; simp
      rw [e, Set.ncard_coe_finset]
      decide +kernel
    have le := Set.ncard_le_ncard sub (Set.toFinite _)
    have h6 : (H : Set (alternatingGroup (Fin 4))).ncard = 6 := by
      rw [← hH]; exact (Nat.card_coe_set_eq _).symm
    omega

/-! ### Exercise 12 -/

abbrev W351 := F39 × Multiplicative (ZMod 9)

/-- x.grp.sylow.counting-elements.12.solution -/
theorem order351 :
    -- (c)
    (∀ (G : Type*) [Group G], Nat.card G = 351 →
      (∀ S : Sylow 13 G, (S : Subgroup G).Normal) ∨ (∀ S : Sylow 3 G, (S : Subgroup G).Normal)) ∧
    -- (a)
    ((∃ A : Subgroup (GaloisField 3 3)ˣ, Nat.card A = 13) ∧
      ∀ A : Subgroup (GaloisField 3 3)ˣ, Nat.card A = 13 →
        Nat.card (Aff A) = 351 ∧ Nat.card (Sylow 13 (Aff A)) = 27 ∧
        ∀ S : Sylow 13 (Aff A), ¬ (S : Subgroup (Aff A)).Normal) ∧
    -- (b)
    (Nat.card F39 = 39 ∧ Nat.card (Sylow 3 F39) = 13 ∧
      Nat.card W351 = 351 ∧ Nat.card (Sylow 3 W351) = 13 ∧
      (∀ S : Sylow 3 F39, ∃ R : Sylow 3 W351,
        (R : Subgroup W351) = (S : Subgroup F39).prod ⊤) ∧
      (∀ R : Sylow 3 W351, ∃ S : Sylow 3 F39, (R : Subgroup W351) = (S : Subgroup F39).prod ⊤) ∧
      ∀ S : Sylow 3 W351, ¬ (S : Subgroup W351).Normal) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have : Fact (Nat.Prime 3) := ⟨p3⟩
  have notn : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → Nat.card (Sylow p G) ≠ 1 →
      ∀ S : Sylow p G, ¬ (S : Subgroup G).Normal :=
    fun G _ _ p hp h S n => h (num_of_normal hp S n)
  refine ⟨?_, ?_, ?_⟩
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h13 : Nat.card G = 13 * 27 := by rw [hG]
    obtain ⟨d, m1⟩ := sylow_num p13 h13 (by norm_num)
    have v : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 27 :=
      of_divisors (P := fun d => d = 1 ∨ d = 27) (by norm_num) d m1 (by decide)
    rcases v with v | v
    · exact Or.inl (normal_of_num p13 v)
    · right
      have c := order_count p13 h13 (by norm_num)
      rw [v] at c
      have sub : {x : G | orderOf x = 13} ⊆ {x : G | ¬ ∃ j, orderOf x = 3 ^ j} := by
        rintro x hx ⟨j, hj⟩
        rw [Set.mem_setOf_eq] at hx
        rw [hx] at hj
        have : (13 : ℕ) ∣ 3 ^ j := by rw [← hj]
        have := p13.dvd_of_dvd_pow this
        norm_num at this
      have le := Set.ncard_le_ncard sub (Set.toFinite _)
      have nr := ForcedOrders.no_room (G := G) (p := 3) (a := 3) (m := 13) p3 (by norm_num)
        (by rw [hG]; norm_num) (by norm_num) (by rw [hG]; omega)
      exact normal_of_num p3 nr.1
  · have cK : Nat.card (GaloisField 3 3) = 27 := by
      rw [GaloisField.card 3 3 (by norm_num)]; norm_num
    have cU : Nat.card (GaloisField 3 3)ˣ = 26 := by rw [Nat.card_units, cK]
    have : Fact (Nat.Prime 13) := ⟨p13⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 3 3)ˣ) 13 (by
      rw [cU]; norm_num)
    refine ⟨⟨zpowers u, by rw [Nat.card_zpowers, hu]⟩, fun A cA => ?_⟩
    have c : Nat.card (Aff A) = 351 := by rw [Aff.card, cA, cK]
    have h : Nat.card (Aff A) = 13 * 27 := by rw [c]
    have le := Aff.many (A := A) p13 ⊤ (by rw [card_top, cA]) h (by norm_num)
    rw [cK] at le
    obtain ⟨d, m1⟩ := sylow_num p13 h (by norm_num)
    have n : Nat.card (Sylow 13 (Aff A)) = 27 :=
      of_divisors (P := fun d => 27 ≤ d → d = 27) (by norm_num) d m1 (by decide) le
    exact ⟨c, n, notn _ 13 p13 (by omega)⟩
  · have c : Nat.card W351 = 351 := by rw [Nat.card_prod, card_F39, card_C]
    have h39 : Nat.card F39 = 3 * 13 := by rw [card_F39]
    have le := Aff.many (K := ZMod 13) (A := cube 13) p3 ⊤ (by rw [card_top, card_cube13]) h39
      (by norm_num)
    rw [Nat.card_zmod] at le
    obtain ⟨d, m1⟩ := sylow_num p3 h39 (by norm_num)
    have n39 : Nat.card (Sylow 3 F39) = 13 :=
      of_divisors (P := fun d => 13 ≤ d → d = 13) (by norm_num) d m1 (by decide) le
    have prodS : ∀ R : Sylow 3 W351, ∃ S : Sylow 3 F39,
        (R : Subgroup W351) = (S : Subgroup F39).prod ⊤ := by
      intro R
      obtain ⟨P, Q, e⟩ := ProductOfTwoGroups.exists_eq_prod R
      have pg : IsPGroup 3 (⊤ : Subgroup (Multiplicative (ZMod 9))) :=
        IsPGroup.of_card (n := 2) (by rw [card_top, card_C]; norm_num)
      have : (Q : Subgroup (Multiplicative (ZMod 9))) = ⊤ := (Q.is_maximal'.eq_of_ge pg le_top).symm
      exact ⟨P, by rw [e, this]⟩
    have c27 : ∀ R : Sylow 3 W351, Nat.card (R : Subgroup W351) = 27 := by
      intro R
      rw [R.card_eq_multiplicity, c, show (351 : ℕ) = 3 ^ 3 * 13 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        p3.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 13)]
      norm_num
    have ex : ∀ S : Sylow 3 F39, ∃ R : Sylow 3 W351,
        (R : Subgroup W351) = (S : Subgroup F39).prod ⊤ := by
      intro S
      have cS : Nat.card ((S : Subgroup F39).prod (⊤ : Subgroup (Multiplicative (ZMod 9)))) = 27 := by
        rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod,
          sylow_card p3 h39 (by norm_num), card_top, card_C]
      have pg : IsPGroup 3 ((S : Subgroup F39).prod (⊤ : Subgroup (Multiplicative (ZMod 9)))) :=
        IsPGroup.of_card (n := 3) (by rw [cS]; norm_num)
      obtain ⟨R, hR⟩ := pg.exists_le_sylow
      exact ⟨R, (eq_of_le_of_card_ge hR (by rw [c27, cS])).symm⟩
    choose f hf using ex
    have bij : Function.Bijective f := by
      constructor
      · intro S T e
        have : (S : Subgroup F39).prod (⊤ : Subgroup (Multiplicative (ZMod 9))) =
            (T : Subgroup F39).prod ⊤ := by rw [← hf S, ← hf T, e]
        have := congrArg (Subgroup.map (MonoidHom.fst F39 (Multiplicative (ZMod 9)))) this
        rw [ProductOfTwoGroups.map_fst_prod, ProductOfTwoGroups.map_fst_prod] at this
        exact Sylow.ext this
      · intro R
        obtain ⟨S, hS⟩ := prodS R
        exact ⟨S, Sylow.ext ((hf S).trans hS.symm)⟩
    have n : Nat.card (Sylow 3 W351) = 13 := by
      rw [← Nat.card_congr (Equiv.ofBijective f bij), n39]
    exact ⟨card_F39, n39, c, n, fun S => ⟨f S, hf S⟩, prodS, notn _ 3 p3 (by omega)⟩

/-! ### Exercise 13 -/

/-- x.grp.sylow.counting-elements.13.solution -/
theorem order132 (G : Type*) [Group G] (hG : Nat.card G = 132) : ¬ IsSimpleGroup G := by
  intro simple
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨p2⟩
  have : Fact (Nat.Prime 3) := ⟨p3⟩
  have : Fact (Nat.Prime 11) := ⟨p11⟩
  have h11 : Nat.card G = 11 * 12 := by rw [hG]
  have h3 : Nat.card G = 3 * 44 := by rw [hG]
  have n11 : Nat.card (Sylow 11 G) ≠ 1 := by
    intro one
    obtain ⟨N, hN, cN⟩ := exists_normal_of_num p11 h11 (by norm_num) one
    exact not_simple_of N hN (by omega) (by omega) simple
  have n3 : Nat.card (Sylow 3 G) ≠ 1 := by
    intro one
    obtain ⟨N, hN, cN⟩ := exists_normal_of_num p3 h3 (by norm_num) one
    exact not_simple_of N hN (by omega) (by omega) simple
  obtain ⟨d11, m11⟩ := sylow_num p11 h11 (by norm_num)
  obtain ⟨d3, m3⟩ := sylow_num p3 h3 (by norm_num)
  have v11 : Nat.card (Sylow 11 G) = 12 :=
    of_divisors (P := fun d => d ≠ 1 → d = 12) (by norm_num) d11 m11 (by decide) n11
  have v3 : Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 22 :=
    of_divisors (P := fun d => d ≠ 1 → d = 4 ∨ d = 22) (by norm_num) d3 m3 (by decide) n3
  have c11 := order_count p11 h11 (by norm_num)
  have c3 := order_count p3 h3 (by norm_num)
  rw [v11] at c11
  have dis : Disjoint {x : G | orderOf x = 11} {x : G | orderOf x = 3} := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_setOf_eq] at hx hy
    omega
  have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
  have le := Set.ncard_le_card ({x : G | orderOf x = 11} ∪ {x : G | orderOf x = 3})
  have v : Nat.card (Sylow 3 G) = 4 := by omega
  rw [v] at c3
  have sub : {x : G | orderOf x = 11} ∪ {x : G | orderOf x = 3} ⊆
      {x : G | ¬ ∃ j, orderOf x = 2 ^ j} := by
    rintro x hx ⟨j, hj⟩
    rcases hx with hx | hx <;> rw [Set.mem_setOf_eq] at hx <;> rw [hx] at hj
    · have : (11 : ℕ) ∣ 2 ^ j := by rw [← hj]
      have := p11.dvd_of_dvd_pow this
      norm_num at this
    · have : (3 : ℕ) ∣ 2 ^ j := by rw [← hj]
      have := p3.dvd_of_dvd_pow this
      norm_num at this
  have le2 := Set.ncard_le_ncard sub (Set.toFinite _)
  have nr := ForcedOrders.no_room (G := G) (p := 2) (a := 2) (m := 33) p2 (by norm_num)
    (by rw [hG]; norm_num) (by norm_num) (by rw [hG]; omega)
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have cP : Nat.card (P : Subgroup G) = 4 := by
    rw [P.card_eq_multiplicity, hG, show (132 : ℕ) = 2 ^ 2 * 33 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      p2.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 33)]
    norm_num
  exact not_simple_of (P : Subgroup G) (normal_of_num p2 nr.1 P) (by omega) (by omega) simple

/-! ### Exercise 14 -/

lemma abelian_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q) (nd : ¬ p ∣ q - 1)
    (G : Type*) [Group G] (hG : Nat.card G = p ^ 2 * q) : ∀ a b : G, a * b = b * a := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos 2) hq.pos).ne')
  have := Fact.mk hp
  have := Fact.mk hq
  have podd : p ≠ 2 := by
    rintro rfl
    have := hq.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := this
    exact nd ⟨k, by omega⟩
  have hG' : Nat.card G = q * p ^ 2 := by rw [hG, mul_comm]
  have nqp : ¬ q ∣ p := fun d => (Nat.le_of_dvd hp.pos d).not_gt pq
  have nq : ¬ q ∣ p ^ 2 := fun d => nqp (hq.dvd_of_dvd_pow d)
  have npq : ¬ p ∣ q := fun d => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
  have oneq : Nat.card (Sylow q G) = 1 := by
    obtain ⟨d, m1⟩ := sylow_num hq hG' nq
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp d
    rw [e] at m1 ⊢
    interval_cases j
    · simp
    · rw [pow_one, Nat.mod_eq_of_lt pq] at m1
      exact absurd m1 hp.one_lt.ne'
    · exfalso
      have h1 : q ∣ p ^ 2 - 1 := by
        rw [← m1]; exact Nat.dvd_sub_mod _
      have f : p ^ 2 - 1 = (p + 1) * (p - 1) := by
        simpa using Nat.sq_sub_sq p 1
      rw [f] at h1
      rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
      · have le := Nat.le_of_dvd (by omega) h
        have : q = p + 1 := by omega
        have := hp.odd_of_ne_two podd
        obtain ⟨k, hk⟩ := this
        have := hq.odd_of_ne_two (by have := hp.two_le; omega)
        obtain ⟨l, hl⟩ := this
        omega
      · have := hp.two_le
        have := Nat.le_of_dvd (by omega) h
        omega
  have onep : Nat.card (Sylow p G) = 1 := by
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have cP : Nat.card (P : Subgroup G) = p ^ 2 := by
      rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero,
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd npq]
    have hi : (P : Subgroup G).index = q := by
      have := (P : Subgroup G).card_mul_index
      rw [cP, hG] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
    have d := hi ▸ P.card_dvd_index
    have m1 := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hp.one_lt.ne'] at m1
    rcases (Nat.dvd_prime hq).mp d with h | h
    · exact h
    · rw [h] at m1
      exfalso
      apply nd
      rw [← m1]
      exact Nat.dvd_sub_mod _
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  have nP := normal_of_num hp onep P
  have nQ := normal_of_num hq oneq Q
  have cP : Nat.card (P : Subgroup G) = p ^ 2 := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd npq]
  have cQ := sylow_card hq hG' nq Q
  have cop : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr pq.ne)
  have dis : Disjoint (P : Subgroup G) (Q : Subgroup G) := by
    refine disjoint_iff.mpr (card_eq_one.mp ?_)
    have a := card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ Q ≤ P)
    have b := card_dvd_of_le (inf_le_right : (P : Subgroup G) ⊓ Q ≤ Q)
    rw [cP] at a
    rw [cQ] at b
    exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd a b)
  have top : (P : Subgroup G) ⊔ Q = ⊤ :=
    (Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [cP, cQ, hG]) dis).sup_eq_top
  have comm : ∀ x y : G, x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G) →
      y ∈ (P : Subgroup G) ∨ y ∈ (Q : Subgroup G) → Commute x y := by
    letI := IsPGroup.commGroupOfCardEqPrimeSq (p := p) cP
    have : IsCyclic (Q : Subgroup G) := isCyclic_of_prime_card (p := q) cQ
    letI := IsCyclic.commGroup (α := (Q : Subgroup G))
    rintro x y (hx | hx) (hy | hy)
    · exact congrArg Subtype.val (mul_comm (G := (P : Subgroup G)) ⟨x, hx⟩ ⟨y, hy⟩)
    · exact commute_of_normal_of_disjoint _ _ nP nQ dis _ _ hx hy
    · exact (commute_of_normal_of_disjoint _ _ nP nQ dis _ _ hy hx).symm
    · exact congrArg Subtype.val (mul_comm (G := (Q : Subgroup G)) ⟨x, hx⟩ ⟨y, hy⟩)
  have cl : closure (((P : Subgroup G) : Set G) ∪ ((Q : Subgroup G) : Set G)) = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, top]
  have gen : ∀ x : G, x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G) → x ∈ center G := by
    intro x hx
    rw [mem_center_iff]
    intro g
    have : g ∈ centralizer {x} := by
      have le : closure (((P : Subgroup G) : Set G) ∪ ((Q : Subgroup G) : Set G)) ≤ centralizer {x} := by
        rw [Subgroup.closure_le]
        intro y hy
        exact mem_centralizer_singleton_iff.mpr (comm y x hy hx).eq
      exact le (cl ▸ mem_top g)
    exact mem_centralizer_singleton_iff.mp this
  have all : (⊤ : Subgroup G) ≤ center G := by
    rw [← cl, Subgroup.closure_le]
    exact fun y hy => gen y hy
  intro a b
  exact (mem_center_iff.mp (all (mem_top a)) b).symm

abbrev W63 := F21 × Multiplicative (ZMod 3)

/-- x.grp.sylow.counting-elements.14.solution -/
theorem orderP2Q :
    (∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ p ∣ q - 1 → ∀ (G : Type*) [Group G],
      Nat.card G = p ^ 2 * q → ∀ a b : G, a * b = b * a) ∧
    (45 = 3 ^ 2 * 5 ∧ ¬ 3 ∣ 5 - 1) ∧ (99 = 3 ^ 2 * 11 ∧ ¬ 3 ∣ 11 - 1) ∧
    (175 = 5 ^ 2 * 7 ∧ ¬ 5 ∣ 7 - 1) ∧ (63 = 3 ^ 2 * 7 ∧ 3 ∣ 7 - 1) ∧
    (Nat.card W63 = 63 ∧ ∃ a b : W63, a * b ≠ b * a) := by
  refine ⟨fun p q hp hq pq nd G _ hG => abelian_p2q hp hq pq nd G hG, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [Nat.card_prod, card_F21, card_C]
  · decide +kernel

end Arche.Lessons.Sol.L5.C2
