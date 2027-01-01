import Arche.Developments.SylowOrderPqHowManyGroups.Check02
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic

/-! Counting subgroups and elements of prime order, and the groups of order `p * q`: material used by
several certificates of the cluster on Sylow subgroups. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.SharedS06

open Subgroup
open Arche.Developments.SylowOrderPqHowManyGroups (Check02.aff Check02.mk Check02.card_aff
  Check02.not_comm_aff)
open scoped SemidirectProduct

/-! ### Subgroups and elements of prime order -/

section Counting

variable {G : Type*} [Group G] [Finite G] {l m : ℕ}

/-- If the prime `l` divides the order exactly once, a Sylow `l`-subgroup has order `l`. -/
lemma sylowCard (hl : l.Prime) (hG : Nat.card G = l * m) (hm : ¬ l ∣ m) (S : Sylow l G) :
    Nat.card S = l := by
  have := Fact.mk hl
  have h0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero l)
  rw [S.card_eq_multiplicity, hG, Nat.factorization_mul hl.ne_zero h0, add_apply,
    hl.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm, add_zero, pow_one]

omit [Finite G] in
/-- Then every subgroup of order `l` is a Sylow subgroup. -/
lemma asSylow (hl : l.Prime) (hG : Nat.card G = l * m) (hm : ¬ l ∣ m) (H : Subgroup G)
    (hH : Nat.card H = l) : ∃ S : Sylow l G, S.toSubgroup = H := by
  have := Fact.mk hl
  have hi : H.index = m := by
    have := H.card_mul_index
    rw [hH, hG] at this
    exact Nat.eq_of_mul_eq_mul_left hl.pos this
  exact ⟨(IsPGroup.of_card (n := 1) (by simpa using hH)).toSylow (by rwa [hi]), rfl⟩

/-- So the Sylow `l`-subgroups are the subgroups of order `l`. -/
lemma sylowCount (hl : l.Prime) (hG : Nat.card G = l * m) (hm : ¬ l ∣ m) :
    Nat.card (Sylow l G) = Nat.card {H : Subgroup G // Nat.card H = l} :=
  Nat.card_congr (Equiv.ofBijective
    (fun S : Sylow l G => (⟨S.toSubgroup, sylowCard hl hG hm S⟩ :
      {H : Subgroup G // Nat.card H = l}))
    ⟨fun _ _ h => Sylow.ext (congrArg Subtype.val h), fun H => by
      obtain ⟨S, hS⟩ := asSylow hl hG hm H.1 H.2
      exact ⟨S, Subtype.ext hS⟩⟩)

/-- The number of subgroups divides `m` and is `1` modulo `l`. -/
lemma counting (hl : l.Prime) (hG : Nat.card G = l * m) (hm : ¬ l ∣ m) :
    Nat.card {H : Subgroup G // Nat.card H = l} ∣ m ∧
      Nat.card {H : Subgroup G // Nat.card H = l} ≡ 1 [MOD l] := by
  have := Fact.mk hl
  rw [← sylowCount hl hG hm]
  refine ⟨?_, card_sylow_modEq_one l G⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow l G))
  have h := S.toSubgroup.card_mul_index
  rw [show Nat.card S.toSubgroup = l from sylowCard hl hG hm S, hG] at h
  exact Nat.eq_of_mul_eq_mul_left hl.pos h ▸ S.card_dvd_index

/-- If there is one subgroup of order `l`, it is normal. -/
lemma normalOfOne (hl : l.Prime) (hG : Nat.card G = l * m) (hm : ¬ l ∣ m)
    (h : Nat.card {H : Subgroup G // Nat.card H = l} = 1) (H : Subgroup G)
    (hH : Nat.card H = l) : H.Normal := by
  rw [← sylowCount hl hG hm] at h
  have := (Nat.card_eq_one_iff_unique.mp h).1
  obtain ⟨S, rfl⟩ := asSylow hl hG hm H hH
  exact S.normal_of_subsingleton

/-- Let the order of the group be `l * m` with a prime `l` that does not divide `m`. If a subgroup of order `l` is
normal, it is the only one. -/
lemma oneOfNormal (hl : l.Prime) (hG : Nat.card G = l * m) (hm : ¬ l ∣ m) (H : Subgroup G)
    (hH : Nat.card H = l) (hn : H.Normal) :
    Nat.card {H : Subgroup G // Nat.card H = l} = 1 := by
  have := Fact.mk hl
  obtain ⟨S, rfl⟩ := asSylow hl hG hm H hH
  rw [← sylowCount hl hG hm]
  have := S.unique_of_normal hn
  exact Nat.card_unique

/-- If `m < l`, there is one subgroup of order `l`. -/
lemma oneOfLt (hl : l.Prime) (h0 : 0 < m) (hlt : m < l) (hG : Nat.card G = l * m) :
    Nat.card {H : Subgroup G // Nat.card H = l} = 1 := by
  obtain ⟨h1, h2⟩ := counting hl hG (Nat.not_dvd_of_pos_of_lt h0 hlt)
  have h3 := Nat.le_of_dvd h0 h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl.one_lt] at h2

/-- Each subgroup of prime order `l` has `l - 1` elements of order `l`, and an element of order `l`
lies in one of them. -/
lemma elementCount (hl : l.Prime) : Nat.card {g : G // orderOf g = l} =
    Nat.card {H : Subgroup G // Nat.card H = l} * (l - 1) := by
  let f : {g : G // orderOf g = l} → {H : Subgroup G // Nat.card H = l} :=
    fun g => ⟨zpowers g.1, by rw [Nat.card_zpowers, g.2]⟩
  have fibre (H : {H : Subgroup G // Nat.card H = l}) : Nat.card {g // f g = H} = l - 1 := by
    have e : Nat.card {g // f g = H} = ((H.1 : Set G) \ {1}).ncard := by
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_congr (Equiv.ofBijective
        (fun g => (⟨g.1.1, ?_, ?_⟩ : ((H.1 : Set G) \ {1} : Set G))) ⟨?_, ?_⟩)
      · have h : zpowers g.1.1 = H.1 := congrArg Subtype.val g.2
        exact h ▸ mem_zpowers g.1.1
      · intro h
        have h1 := g.1.2
        rw [Set.mem_singleton_iff.mp h, orderOf_one] at h1
        exact hl.one_lt.ne h1
      · exact fun g g' h => Subtype.ext (Subtype.ext
          (congrArg (fun x : ((H.1 : Set G) \ {1} : Set G) => (x : G)) h))
      · rintro ⟨g, hg, h1⟩
        have hd : orderOf g ∣ l := by
          have := orderOf_dvd_natCard (⟨g, hg⟩ : H.1)
          rwa [H.2, orderOf_mk] at this
        have ho : orderOf g = l :=
          ((Nat.dvd_prime hl).mp hd).resolve_left fun h => h1 (orderOf_eq_one_iff.mp h)
        refine ⟨⟨⟨g, ho⟩, Subtype.ext ?_⟩, rfl⟩
        exact eq_of_le_of_card_ge (zpowers_le.mpr hg) (by rw [Nat.card_zpowers, ho, H.2])
    rw [e, Set.ncard_sdiff_singleton_of_mem H.1.one_mem, ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) H.2
  have := Fintype.ofFinite {H : Subgroup G // Nat.card H = l}
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_congr rfl
    fun H _ => fibre H, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

end Counting

/-! ### Groups of order `p * q` -/

/-- The cyclic group of order `n`, for `n > 0`. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

lemma cardC (n : ℕ) : Nat.card (C n) = n := Nat.card_zmod n

/-- Some two elements do not commute. -/
def NonAbelian (G : Type*) [Group G] : Prop := ∃ a b : G, a * b ≠ b * a

/-- The relations `a ^ q = e`, `b ^ p = e`, `b a b⁻¹ = a ^ t`, with `0` for `a` and `1` for `b`. -/
def relations (p q : ℕ) (t : ℤ) : Set (FreeGroup (Fin 2)) :=
  {.of 0 ^ q, .of 1 ^ p, .of 1 * .of 0 * (.of 1)⁻¹ * (.of 0 ^ t)⁻¹}

/-- The presented group `G_t = ⟨a, b | a ^ q = e, b ^ p = e, b a b⁻¹ = a ^ t⟩`. -/
abbrev Pres (p q : ℕ) (t : ℤ) : Type := PresentedGroup (relations p q t)

lemma NonAbelian.not_cyclic {G : Type*} [Group G] (h : NonAbelian G) : ¬ IsCyclic G := by
  intro hc
  obtain ⟨a, b, hab⟩ := h
  exact hab (IsCyclic.commGroup.mul_comm a b)

lemma NonAbelian.of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : NonAbelian G) :
    NonAbelian H := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨e a, e b, fun h1 => hab (e.injective (by rw [map_mul, map_mul, h1]))⟩

section Pq

variable {p q : ℕ}

/-- Powers of an element of order `q` depend on the exponent modulo `q`. -/
lemma power_eq {G : Type*} [Group G] {a : G} (ha : orderOf a = q) (x y : ℤ) :
    a ^ x = a ^ y ↔ (x : ZMod q) = y := by
  rw [zpow_eq_zpow_iff_modEq, ha, ZMod.intCast_eq_intCast_iff]

/-- Conjugating `j` times by `b` raises the exponent to the power `j`. -/
lemma conjTimes {G : Type*} [Group G] {a b : G} {t : ℤ} (h : b * a * b⁻¹ = a ^ t) (j : ℕ) :
    b ^ j * a * (b ^ j)⁻¹ = a ^ t ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc b ^ (j + 1) * a * (b ^ (j + 1))⁻¹ = b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ := by
          rw [pow_succ']; group
      _ = a ^ t ^ (j + 1) := by rw [ih, ← conj_zpow, h, ← zpow_mul, pow_succ']

/-- The normal form: two generators that obey the relations give at most `p * q` products
`a ^ i b ^ j`, and these are all the elements. -/
lemma bound {G : Type*} [Group G] {a b : G} {t : ℤ} (hp : 0 < p) (hq : 0 < q) (ha : a ^ q = 1)
    (hb : b ^ p = 1) (h : b * a * b⁻¹ = a ^ t) (hgen : closure {a, b} = ⊤) :
    Finite G ∧ Nat.card G ≤ p * q := by
  have fa : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq, ha⟩
  have fb : IsOfFinOrder b := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, hb⟩
  have finA : Finite (zpowers a) := fa.finite_zpowers
  have : Finite (zpowers b) := fb.finite_zpowers
  have hn : (zpowers a).Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hgen, closure_le]
    rintro x (rfl | rfl)
    · exact le_normalizer (mem_zpowers x)
    · have : Finite ((zpowers a : Subgroup G) : Set G) := finA
      refine mem_normalizer_fintype ?_
      rintro _ ⟨n, rfl⟩
      change x * a ^ n * x⁻¹ ∈ zpowers a
      rw [← conj_zpow, h]
      exact zpow_mem (zpow_mem (mem_zpowers a) _) _
  have htop : zpowers a ⊔ zpowers b = ⊤ := by
    rw [eq_top_iff, ← hgen, closure_le]
    rintro x (rfl | rfl)
    · exact (le_sup_left : zpowers x ≤ _) (mem_zpowers x)
    · exact (le_sup_right : zpowers x ≤ _) (mem_zpowers x)
  have hs : Function.Surjective (fun x : zpowers a × zpowers b => (x.1 : G) * x.2) := by
    intro g
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup_of_normal_left.mp (htop ▸ mem_top g)
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  refine ⟨Finite.of_surjective _ hs, (Nat.card_le_card_of_surjective _ hs).trans ?_⟩
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, mul_comm]
  exact Nat.mul_le_mul (Nat.le_of_dvd hp (orderOf_dvd_of_pow_eq_one hb))
    (Nat.le_of_dvd hq (orderOf_dvd_of_pow_eq_one ha))

/-- A group of order `p * q` with elements `a`, `b` of orders `q`, `p` and the relation
`b a b⁻¹ = a ^ t` is the presented group: that group maps onto it and is not larger. -/
lemma recognise {G : Type*} [Group G] (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p * q) {a b : G} {t : ℤ} (ha : orderOf a = q) (hb : orderOf b = p)
    (h : b * a * b⁻¹ = a ^ t) :
    ∃ e : Pres p q t ≃* G, e (.of 0) = a ∧ e (.of 1) = b := by
  have hr : ∀ r ∈ relations p q t, FreeGroup.lift ![a, b] r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simpa [ha] using pow_orderOf_eq_one a
    · simpa [hb] using pow_orderOf_eq_one b
    · simpa [mul_inv_eq_one] using h
  let f : Pres p q t →* G := PresentedGroup.toGroup hr
  have h0 : f (.of 0) = a := PresentedGroup.toGroup.of hr
  have h1 : f (.of 1) = b := PresentedGroup.toGroup.of hr
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  have hs : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    refine eq_top_of_card_eq _ (Nat.dvd_antisymm (card_subgroup_dvd_card _) ?_)
    rw [hG]
    refine ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd ?_ ?_
    · have := Subgroup.orderOf_dvd_natCard f.range (x := f (.of 1)) ⟨_, rfl⟩
      rwa [h1, hb] at this
    · have := Subgroup.orderOf_dvd_natCard f.range (x := f (.of 0)) ⟨_, rfl⟩
      rwa [h0, ha] at this
  have hgen : closure {(.of 0 : Pres p q t), .of 1} = ⊤ := by
    rw [← PresentedGroup.closure_range_of (relations p q t)]
    congr 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  obtain ⟨hf, hle⟩ := bound (a := (.of 0 : Pres p q t)) (b := .of 1) (t := t) hp.pos hq.pos
    (PresentedGroup.one_of_mem (rels := relations p q t) (.inl rfl))
    (PresentedGroup.one_of_mem (rels := relations p q t) (.inr (.inl rfl)))
    (mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := relations p q t) (.inr (.inr rfl))))
    hgen
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hs, le_antisymm (hle.trans hG.ge) (Nat.card_le_card_of_surjective f hs)⟩), h0, h1⟩

/-- In a group of order `p * q`, with different primes `p` and `q`, commuting elements of orders `q` and `p` make
the group cyclic. -/
lemma cyclicOfCommute {G : Type*} [Group G] (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p * q) {a b : G} (ha : orderOf a = q) (hb : orderOf b = p)
    (h : Commute a b) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  refine isCyclic_of_orderOf_eq_card (a * b) ?_
  rw [h.orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [ha, hb]; exact (Nat.coprime_primes hq hp).mpr hne.symm), ha, hb, hG, mul_comm]

/-- For primes `p < q`, a group of order `p * q` has elements of orders `q` and `p`, and the subgroup of order `q` is
normal; if the group is not abelian, conjugation by `b` raises `a` to a power `s` whose order modulo
`q` is `p`. -/
lemma relation {G : Type*} [Group G] (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q) :
    ∃ (a b : G) (s : ℤ), orderOf a = q ∧ orderOf b = p ∧ b * a * b⁻¹ = a ^ s ∧
      (¬ IsCyclic G → orderOf (s : ZMod q) = p) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ dvd_mul_left _ _)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_right _ _)
  have hG' : Nat.card G = q * p := by rw [hG, mul_comm]
  have hn := normalOfOne hq hG' (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
    (oneOfLt hq hp.pos hpq hG') (zpowers a) (by rw [Nat.card_zpowers, ha])
  obtain ⟨s, hs⟩ := mem_zpowers_iff.mp (hn.conj_mem a (mem_zpowers a) b)
  refine ⟨a, b, s, ha, hb, hs.symm, fun hc => orderOf_eq_prime ?_ fun h1 => hc ?_⟩
  · have h1 := conjTimes hs.symm p
    rw [← hb, pow_orderOf_eq_one, hb] at h1
    have h2 : a ^ s ^ p = a ^ (1 : ℤ) := by rw [← h1]; simp
    have h3 := (power_eq ha _ _).mp h2
    push_cast at h3
    exact h3
  · refine cyclicOfCommute hp hq hpq.ne hG ha hb ?_
    have h2 : a ^ s = a ^ (1 : ℤ) := (power_eq ha _ _).mpr (by rw [h1]; simp)
    rw [hs, zpow_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2.symm

/-- The counts in a group of order `p * q` that is not cyclic. -/
lemma counts {G : Type*} [Group G] (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q) (hc : ¬ IsCyclic G) :
    Nat.card {H : Subgroup G // Nat.card H = q} = 1 ∧
    (∀ H : Subgroup G, Nat.card H = q → H.Normal) ∧
    Nat.card {H : Subgroup G // Nat.card H = p} = q ∧
    Nat.card {g : G // orderOf g = q} = q - 1 ∧
    Nat.card {g : G // orderOf g = p} = q * (p - 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  have hG' : Nat.card G = q * p := by rw [hG, mul_comm]
  have hdq : ¬ q ∣ p := Nat.not_dvd_of_pos_of_lt hp.pos hpq
  have hdp : ¬ p ∣ q := fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have h1 := oneOfLt hq hp.pos hpq hG'
  have hn := normalOfOne hq hG' hdq h1
  have h2 : Nat.card {H : Subgroup G // Nat.card H = p} = q := by
    refine ((Nat.dvd_prime hq).mp (counting hp hG hdp).1).resolve_left fun h => hc ?_
    obtain ⟨a, b, -, ha, hb, -⟩ := relation hp hq hpq hG
    have ca : Nat.card (zpowers a) = q := by rw [Nat.card_zpowers, ha]
    have cb : Nat.card (zpowers b) = p := by rw [Nat.card_zpowers, hb]
    exact cyclicOfCommute hp hq hpq.ne hG ha hb (commute_of_normal_of_disjoint _ _ (hn _ ca)
      (normalOfOne hp hG hdp h _ cb)
      (disjoint_of_coprime_natCard (by rw [ca, cb]; exact (Nat.coprime_primes hq hp).mpr hpq.ne'))
      a b (mem_zpowers a) (mem_zpowers b))
  exact ⟨h1, hn, h2, by rw [elementCount hq, h1, one_mul], by rw [elementCount hp, h2]⟩

/-! ### The models -/

/-- If `p` divides `q - 1`, there is an integer of order `p` modulo `q`. -/
lemma existsRoot (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q - 1) :
    ∃ t : ℤ, orderOf (t : ZMod q) = p := by
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod q)ˣ) p
    (by rwa [Nat.card_eq_fintype_card, ZMod.card_units])
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (u : ZMod q)
  exact ⟨t, by rw [ht, orderOf_units, hu]⟩

/-- An integer of order `p` modulo `q` exists only if `p` divides `q - 1`. -/
lemma rootDvd (hp : p.Prime) (hq : q.Prime) {t : ZMod q} (ht : orderOf t = p) : p ∣ q - 1 := by
  have := Fact.mk hq
  have h0 : t ≠ 0 := by
    rintro rfl
    have := pow_orderOf_eq_one (0 : ZMod q)
    rw [ht, zero_pow hp.ne_zero] at this
    exact zero_ne_one this
  exact ht ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)

/-- If `p` divides `q - 1`, then `Aff_p(q)`, the maps `x ↦ c x + d` on `ℤ/q` with `c ^ p = 1`, has order `p * q`
and is not abelian. -/
lemma affine (hp : p.Prime) (hq : q.Prime) [Fact q.Prime] (hd : p ∣ q - 1) :
    Nat.card (Check02.aff q p) = p * q ∧ NonAbelian (Check02.aff q p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · have h := IsCyclic.card_powMonoidHom_ker (G := (ZMod q)ˣ) p
    rw [Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units, Nat.gcd_eq_right hd] at h
    rw [Check02.card_aff]
    congr 1
    conv_rhs => rw [← h]
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun u : (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ).ker =>
        (⟨((u : (ZMod q)ˣ) : ZMod q), by
          have h1 : (u : (ZMod q)ˣ) ^ p = 1 := u.2
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]⟩ : {c : ZMod q // c ^ p = 1}))
      ⟨fun u v h => Subtype.ext (Units.ext (congrArg Subtype.val h)), fun c => ?_⟩)
    have h1 : (Units.ofPowEqOne c.1 p c.2 hp.ne_zero) ^ p = 1 := Units.pow_ofPowEqOne _ _
    exact ⟨⟨Units.ofPowEqOne c.1 p c.2 hp.ne_zero, h1⟩, Subtype.ext rfl⟩
  · obtain ⟨t, ht⟩ := existsRoot hp hq hd
    refine Check02.not_comm_aff q p (t : ZMod q) (by rw [← ht]; exact pow_orderOf_eq_one _) ?_
    intro h
    rw [h, orderOf_one] at ht
    exact hp.one_lt.ne ht

/-- For `t` of order `p` modulo `q` the presented group is `Aff_p(q)`, with `a` the map `x ↦ x + 1`
and `b` the map `x ↦ t x`. So it has order `p * q` and is not abelian, and `a` and `b` have orders
`q` and `p`. -/
lemma presented (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {t : ℤ}
    (ht : orderOf (t : ZMod q) = p) :
    Nat.card (Pres p q t) = p * q ∧ NonAbelian (Pres p q t) ∧
      orderOf (.of 0 : Pres p q t) = q ∧ orderOf (.of 1 : Pres p q t) = p := by
  have := Fact.mk hp
  have := Fact.mk hq
  have : NeZero p := ⟨hp.ne_zero⟩
  have htp : (t : ZMod q) ^ p = 1 := by rw [← ht]; exact pow_orderOf_eq_one _
  obtain ⟨hcard, hna⟩ := affine hp hq (rootDvd hp hq ht)
  let a : Check02.aff q p := Check02.mk q p 1 1 (one_pow p)
  let b : Check02.aff q p := Check02.mk q p t 0 htp
  have ext {f g : Check02.aff q p}
      (h : ∀ x, (f : Equiv.Perm (ZMod q)) x = (g : Equiv.Perm (ZMod q)) x) : f = g :=
    Subtype.ext (Equiv.ext h)
  have apow (n : ℕ) (x : ZMod q) : ((a ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) x = x + n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change ((a ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) (1 * x + 1) = _
      rw [ih]; push_cast; ring
  have bpow (n : ℕ) (x : ZMod q) :
      ((b ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) x = (t : ZMod q) ^ n * x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change ((b ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) (t * x + 0) = _
      rw [ih]; ring
  have ha : orderOf a = q := by
    refine orderOf_eq_prime (ext fun x => by rw [apow]; simp) fun h => ?_
    have h1 := apow 1 0
    rw [pow_one, h] at h1
    simp at h1
  have hb : orderOf b = p := by
    refine orderOf_eq_prime (ext fun x => by rw [bpow, htp]; simp) fun h => ?_
    have h1 := bpow 1 1
    rw [pow_one, h] at h1
    have h2 : (t : ZMod q) = 1 := by simpa using h1.symm
    rw [h2, orderOf_one] at ht
    exact hp.one_lt.ne ht
  have hrel : b * a * b⁻¹ = a ^ t := by
    have h1 : a ^ t = a ^ ((t : ZMod q).val) := by
      rw [← zpow_natCast]
      exact (power_eq ha _ _).mpr (by simp)
    rw [h1, mul_inv_eq_iff_eq_mul]
    refine ext fun x => ?_
    change (t : ZMod q) * (1 * x + 1) + 0 =
      ((a ^ (t : ZMod q).val : Check02.aff q p) : Equiv.Perm (ZMod q)) (t * x + 0)
    rw [apow, ZMod.natCast_zmod_val]; ring
  obtain ⟨e, h0, h1⟩ := recognise hp hq hpq.ne hcard ha hb hrel
  exact ⟨(Nat.card_congr e.toEquiv).trans hcard, hna.of_equiv e.symm,
    by rw [← e.orderOf_eq, h0, ha], by rw [← e.orderOf_eq, h1, hb]⟩

/-- A semidirect product for a non-trivial action is not abelian: choose `y` and `x` such that `y`
moves `x`, and compare `(e, y)(x, e)` with `(x, e)(e, y)`. -/
lemma semidirect {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) (h : φ ≠ 1) :
    NonAbelian (N ⋊[φ] H) := by
  by_contra hc
  simp only [NonAbelian, not_exists, not_not] at hc
  refine h (MonoidHom.ext fun y => MulEquiv.ext fun x => ?_)
  have := congrArg SemidirectProduct.left (hc (SemidirectProduct.inr y) (SemidirectProduct.inl x))
  simpa using this

/-- `C_q` has `q - 1` automorphisms. -/
lemma autCard [Fact q.Prime] : Nat.card (MulAut (C q)) = q - 1 := by
  rw [IsCyclic.card_mulAut, cardC, Nat.totient_prime Fact.out]

/-- If `p` divides `q - 1`, there is an injective action of `C_p` on `C_q`: send a generator to an
automorphism of order `p`. -/
lemma action [Fact p.Prime] [Fact q.Prime] (hd : p ∣ q - 1) :
    ∃ φ : C p →* MulAut (C q), φ ≠ 1 := by
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := MulAut (C q)) p (by rwa [autCard])
  have hg (x : C p) : x ∈ zpowers (Multiplicative.ofAdd (1 : ZMod p)) := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x.toAdd
    refine ⟨n, ?_⟩
    change Multiplicative.ofAdd (n • (1 : ZMod p)) = x
    rw [zsmul_one, hn]; rfl
  have ho : orderOf u ∣ orderOf (Multiplicative.ofAdd (1 : ZMod p)) := by
    rw [hu]; exact (ZMod.addOrderOf_one p).symm.dvd
  refine ⟨monoidHomOfForallMemZpowers hg ho, fun h => ?_⟩
  have h1 := monoidHomOfForallMemZpowers_apply_gen hg ho
  rw [h] at h1
  rw [← h1, MonoidHom.one_apply, orderOf_one] at hu
  exact (Fact.out : p.Prime).one_lt.ne hu

end Pq

/-! ### The statement of the classification -/

/-- The statement of `grp.sylow.order-pq` for the primes `p < q`. -/
def Classification.{u} (p q : ℕ) [Fact q.Prime] : Prop :=
  -- the cyclic group
  (Nat.card (C (p * q)) = p * q ∧ IsCyclic (C (p * q))) ∧
  -- 1
  (¬ p ∣ q - 1 → ∀ (G : Type u) [Group G], Nat.card G = p * q →
    IsCyclic G ∧ Nonempty (G ≃* C (p * q))) ∧
  -- 2
  (p ∣ q - 1 → ∃ (N : Type) (_ : Group N),
    (Nat.card N = p * q ∧ NonAbelian N ∧ IsEmpty (C (p * q) ≃* N)) ∧
    (∀ (G : Type u) [Group G], Nat.card G = p * q →
      Nonempty (G ≃* C (p * q)) ∨ Nonempty (G ≃* N)) ∧
    -- the descriptions
    ((∃ t : ℤ, orderOf (t : ZMod q) = p) ∧
      ∀ t : ℤ, orderOf (t : ZMod q) = p → Nonempty (N ≃* Pres p q t)) ∧
    Nonempty (N ≃* Check02.aff q p) ∧
    ((∃ φ : C p →* MulAut (C q), φ ≠ 1) ∧
      ∀ φ : C p →* MulAut (C q), φ ≠ 1 → Nonempty (N ≃* C q ⋊[φ] C p)) ∧
    -- the counts
    Nat.card {H : Subgroup N // Nat.card H = q} = 1 ∧
    (∀ H : Subgroup N, Nat.card H = q → H.Normal) ∧
    Nat.card {H : Subgroup N // Nat.card H = p} = q ∧
    Nat.card {g : N // orderOf g = q} = q - 1 ∧
    Nat.card {g : N // orderOf g = p} = q * (p - 1))

/-- The last step, common to both proofs. Once every group of order `p * q` is cyclic or isomorphic to
one non-abelian group `N`, each model that is not abelian and has order `p * q` is isomorphic to `N`,
and the counts are those of a group that is not cyclic. -/
theorem assemble.{u} {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h1 : ¬ p ∣ q - 1 → ∀ (G : Type u) [Group G], Nat.card G = p * q → IsCyclic G)
    (h2 : p ∣ q - 1 → (∃ φ : C p →* MulAut (C q), φ ≠ 1) ∧ ∃ (N : Type) (_ : Group N),
      Nat.card N = p * q ∧ NonAbelian N ∧
      (∀ (G : Type u) [Group G], Nat.card G = p * q → IsCyclic G ∨ Nonempty (G ≃* N)) ∧
      ∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G ∨ Nonempty (G ≃* N)) :
    Classification.{u} p q := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hC : Nat.card (C (p * q)) = p * q := Nat.card_zmod _
  have hiso {G : Type u} [Group G] (hG : Nat.card G = p * q) (hc : IsCyclic G) :
      Nonempty (G ≃* C (p * q)) := ⟨mulEquivOfCyclicCardEq (hG.trans hC.symm)⟩
  refine ⟨⟨hC, inferInstance⟩, fun hd G _ hG => ⟨h1 hd G hG, hiso hG (h1 hd G hG)⟩, fun hd => ?_⟩
  obtain ⟨hφ, N, _, hN, hna, hall, hall0⟩ := h2 hd
  have model (G : Type) [Group G] (hG : Nat.card G = p * q) (h : NonAbelian G) :
      Nonempty (N ≃* G) :=
    ((hall0 G hG).resolve_left h.not_cyclic).map MulEquiv.symm
  refine ⟨N, _, ⟨hN, hna, ⟨fun e => (hna.of_equiv e.symm).not_cyclic inferInstance⟩⟩,
    fun G _ hG => (hall G hG).imp_left (hiso hG), ⟨existsRoot hp hq hd, fun t ht => ?_⟩, ?_,
    ⟨hφ, fun φ h => ?_⟩, counts hp hq hpq hN hna.not_cyclic⟩
  · exact model _ (presented hp hq hpq ht).1 (presented hp hq hpq ht).2.1
  · exact model _ (affine hp hq hd).1 (affine hp hq hd).2
  · refine model _ ?_ (semidirect φ h)
    rw [SemidirectProduct.card, cardC, cardC, mul_comm]

end Arche.Lessons.Catalogue.Sylow.SharedS06
