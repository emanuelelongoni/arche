import Arche.Lessons.Catalogue.Sylow.SharedS06
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Transfer

/-! Groups of order `p * q * r` for primes `p < q < r`: the subgroup of order `r` is normal, and so is
its product with each Sylow `q`-subgroup. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.OrderPQR

open Subgroup Pointwise
open Arche.Lessons.Catalogue.Sylow.SharedS06

/-- The statement of `grp.sylow.order-pqr` for a group `G` and the primes `p < q < r`. -/
def Statement (G : Type*) [Group G] (q r : ℕ) : Prop :=
  -- 1
  Nat.card (Sylow r G) = 1 ∧
  (∀ R : Subgroup G, Nat.card R = r → R.Normal) ∧
  -- 2
  (∀ (Q : Sylow q G) (R : Subgroup G), Nat.card R = r →
    ∃ N : Subgroup G, (N : Set G) = (Q : Set G) * (R : Set G) ∧ N.Normal ∧ Nat.card N = q * r) ∧
  -- in particular
  ¬ IsSimpleGroup G

variable {G : Type*} [Group G] [Finite G] {p q r : ℕ}

/-- The primes `p`, `q`, `r` divide `p * q * r` exactly once. -/
lemma once (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    ¬ p ∣ q * r ∧ ¬ q ∣ p * r ∧ ¬ r ∣ p * q := by
  have key {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a ≠ b) : ¬ a ∣ b :=
    fun h1 => h ((Nat.prime_dvd_prime_iff_eq ha hb).mp h1)
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.dvd_mul]; exact not_or.mpr ⟨key hp hq (by omega), key hp hr (by omega)⟩
  · rw [hq.dvd_mul]; exact not_or.mpr ⟨key hq hp (by omega), key hq hr (by omega)⟩
  · rw [hr.dvd_mul]; exact not_or.mpr ⟨key hr hp (by omega), key hr hq (by omega)⟩

/-- The smallest prime divisor of `p * q * r` is `p`. -/
lemma smallest (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    (p * q * r).minFac = p := by
  have h1 : p * q * r ≠ 1 := by
    intro h
    exact hr.one_lt.ne' (Nat.eq_one_of_mul_eq_one_left h)
  have h2 := Nat.minFac_prime h1
  have h3 := Nat.minFac_dvd (p * q * r)
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (Dvd.intro _ (mul_assoc p q r).symm)) ?_
  rw [h2.dvd_mul, h2.dvd_mul, Nat.prime_dvd_prime_iff_eq h2 hp, Nat.prime_dvd_prime_iff_eq h2 hq,
    Nat.prime_dvd_prime_iff_eq h2 hr] at h3
  omega

/-- A normal subgroup `M` of order `r * s` with `0 < s < r` has one subgroup of order `r`. It is
characteristic in `M`, so it is normal in `G`. -/
lemma normalFrom {s : ℕ} (hr : r.Prime) (hs : 0 < s) (hsr : s < r) (M : Subgroup G) (hM : M.Normal)
    (hc : Nat.card M = r * s) : ∃ R ≤ M, Nat.card R = r ∧ R.Normal := by
  have := Fact.mk hr
  have hd : ¬ r ∣ s := Nat.not_dvd_of_pos_of_lt hs hsr
  have h1 : Nat.card (Sylow r M) = 1 := by rw [sylowCount hr hc hd, oneOfLt hr hs hsr hc]
  have := (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow r M))
  have : S.toSubgroup.Characteristic := S.characteristic_of_subsingleton
  refine ⟨S.toSubgroup.map M.subtype, map_subtype_le _, ?_,
    ConjAct.normal_of_characteristic_of_normal⟩
  rw [card_map_of_injective M.subtype_injective]
  exact sylowCard hr hc hd S

/-- A Sylow `q`-subgroup times a normal subgroup of order `r` has order `q * r`. -/
lemma product (hq : q.Prime) (hr : r.Prime) (hqr : q < r) {m : ℕ} (hG : Nat.card G = q * m)
    (hm : ¬ q ∣ m) (Q : Sylow q G) (R : Subgroup G) (hR : Nat.card R = r) (hn : R.Normal) :
    ((Q.toSubgroup ⊔ R : Subgroup G) : Set G) = (Q : Set G) * (R : Set G) ∧
      Nat.card (Q.toSubgroup ⊔ R : Subgroup G) = q * r := by
  have hQ : Nat.card Q.toSubgroup = q := sylowCard hq hG hm Q
  have hset : ((Q.toSubgroup ⊔ R : Subgroup G) : Set G) = (Q.toSubgroup : Set G) * (R : Set G) :=
    mul_normal _ _
  refine ⟨hset, ?_⟩
  have hdis : Disjoint Q.toSubgroup R := disjoint_of_coprime_natCard
    (by rw [hQ, hR]; exact (Nat.coprime_primes hq hr).mpr hqr.ne)
  have hb : Function.Bijective (fun x : Q.toSubgroup × R =>
      (⟨x.1 * x.2, mul_mem_sup x.1.2 x.2.2⟩ : (Q.toSubgroup ⊔ R : Subgroup G))) := by
    constructor
    · exact fun x y h => mul_injective_of_disjoint hdis (congrArg Subtype.val h)
    · rintro ⟨g, hg⟩
      obtain ⟨x, hx, y, hy, h⟩ : g ∈ (Q.toSubgroup : Set G) * (R : Set G) := hset ▸ hg
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext h⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, hQ, hR]

/-- What remains once a normal subgroup `R` of order `r` is known. -/
lemma conclude (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hG : Nat.card G = p * q * r) (R : Subgroup G) (hR : Nat.card R = r) (hn : R.Normal)
    (h : ∀ (Q : Sylow q G), (Q.toSubgroup ⊔ R).Normal) : Statement G q r := by
  obtain ⟨-, hdq, hdr⟩ := once hp hq hr hpq hqr
  have hGr : Nat.card G = r * (p * q) := by rw [hG]; ring
  have hGq : Nat.card G = q * (p * r) := by rw [hG]; ring
  have h1 := oneOfNormal hr hGr hdr R hR hn
  have hall := normalOfOne hr hGr hdr h1
  refine ⟨by rw [sylowCount hr hGr hdr, h1], hall, fun Q R' hR' => ?_, fun hs => ?_⟩
  · have e : R' = R := by
      have := (Nat.card_eq_one_iff_unique.mp h1).1
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨R', hR'⟩ : {H : Subgroup G // Nat.card H = r}) ⟨R, hR⟩)
    subst e
    obtain ⟨h2, h3⟩ := product hq hr hqr hGq hdq Q R' hR hn
    exact ⟨_, h2, h Q, h3⟩
  · rcases hn.eq_bot_or_eq_top with h2 | h2
    · rw [h2, card_bot] at hR
      exact hr.one_lt.ne hR
    · rw [h2, card_top, hG] at hR
      have h3 : 1 < p * q := one_lt_mul'' hp.one_lt hq.one_lt
      have := Nat.mul_lt_mul_of_pos_right h3 hr.pos
      omega

/-- Step 2 of the first proof: if each of the three primes had several Sylow subgroups, there would be
too many elements of prime order. -/
lemma someNormal (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hG : Nat.card G = p * q * r) :
    Nat.card {H : Subgroup G // Nat.card H = p} = 1 ∨
      Nat.card {H : Subgroup G // Nat.card H = q} = 1 ∨
      Nat.card {H : Subgroup G // Nat.card H = r} = 1 := by
  obtain ⟨hdp, hdq, hdr⟩ := once hp hq hr hpq hqr
  obtain ⟨dp, -⟩ := counting (G := G) hp (by rw [hG]; ring) hdp
  obtain ⟨dq, mq⟩ := counting (G := G) hq (by rw [hG]; ring) hdq
  obtain ⟨dr, mr⟩ := counting (G := G) hr (by rw [hG]; ring) hdr
  have ep := elementCount (G := G) hp
  have eq := elementCount (G := G) hq
  have er := elementCount (G := G) hr
  generalize Nat.card {H : Subgroup G // Nat.card H = p} = np at *
  generalize Nat.card {H : Subgroup G // Nat.card H = q} = nq at *
  generalize Nat.card {H : Subgroup G // Nat.card H = r} = nr at *
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  have h2p := hp.two_le
  -- the allowed values
  have small {a l : ℕ} (h0 : 1 < a) (hl : a < l) : ¬ a ≡ 1 [MOD l] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega)]; omega
  have vr : nr = p * q := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := (Nat.dvd_mul.mp dr).elim fun x ⟨y, hx, hy, hxy⟩ =>
      (⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ : ∃ (x : {x // x ∣ p}) (y : {y // y ∣ q}), x.1 * y.1 = nr)
    subst hxy
    rcases (Nat.dvd_prime hp).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
    · simp at h3
    · exact absurd (by simpa using mr) (small (by omega) hqr)
    · exact absurd (by simpa using mr) (small (by omega) (hpq.trans hqr))
    · rfl
  have vq : r ≤ nq := by
    have h0 : 0 < nq := Nat.pos_of_dvd_of_pos dq (Nat.mul_pos hp.pos hr.pos)
    by_cases hd : r ∣ nq
    · exact Nat.le_of_dvd h0 hd
    · have h4 := ((hr.coprime_iff_not_dvd.mpr hd).symm).dvd_of_dvd_mul_right dq
      rcases (Nat.dvd_prime hp).mp h4 with rfl | rfl
      · exact absurd rfl h2
      · exact absurd mq (small (by omega) hpq)
  have vp : q ≤ np := by
    have h0 : 0 < np := Nat.pos_of_dvd_of_pos dp (Nat.mul_pos hq.pos hr.pos)
    by_cases hd : q ∣ np
    · exact Nat.le_of_dvd h0 hd
    · have h4 := ((hq.coprime_iff_not_dvd.mpr hd).symm).dvd_of_dvd_mul_left dp
      rcases (Nat.dvd_prime hr).mp h4 with rfl | rfl
      · exact absurd rfl h1
      · exact hqr.le
  -- `e` and the elements of the three prime orders are different elements
  have total : 1 + (p * q * (r - 1) + (r * (q - 1) + q * (p - 1))) ≤ Nat.card G := by
    let f : Unit ⊕ {g : G // orderOf g = r} ⊕ {g : G // orderOf g = q} ⊕ {g : G // orderOf g = p} →
      G := Sum.elim (fun _ => 1) (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))
    have hf : Function.Injective f := by
      have ho : ∀ x, orderOf (f x) = Sum.elim (fun _ => 1)
          (Sum.elim (fun _ => r) (Sum.elim (fun _ => q) (fun _ => p))) x := by
        rintro (x | x | x | x)
        · exact orderOf_one
        all_goals exact x.2
      intro x y hxy
      have h4 := ho x
      rw [hxy, ho y] at h4
      rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h4 <;> try omega
      · rfl
      all_goals
        have h5 : x = y := Subtype.ext hxy
        rw [h5]
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, ep, eq, er, vr, Nat.card_unique] at this
    have i1 := Nat.mul_le_mul_right (q - 1) vq
    have i2 := Nat.mul_le_mul_right (p - 1) vp
    omega
  rw [hG] at total
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at total
  have : 0 < b * c := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- Step 3 of the first proof: from a normal subgroup `N` of order `s`, where `s` and `t` are the two
smaller primes, to a normal subgroup of order `r`. -/
lemma throughQuotient {s t : ℕ} (hr : r.Prime) (hs : 0 < s) (ht : 0 < t) (hsr : s < r) (htr : t < r)
    (hG : Nat.card G = s * (r * t)) (N : Subgroup G) (hN : Nat.card N = s) (hn : N.Normal) :
    ∃ R : Subgroup G, Nat.card R = r ∧ R.Normal := by
  have := Fact.mk hr
  have hquot : Nat.card (G ⧸ N) = r * t := by
    have := N.card_mul_index
    rw [hN, hG] at this
    exact Nat.eq_of_mul_eq_mul_left hs this
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow r (G ⧸ N)))
  have hS : Nat.card S.toSubgroup = r :=
    sylowCard hr hquot (Nat.not_dvd_of_pos_of_lt ht htr) S
  have hSn : S.toSubgroup.Normal := normalOfOne hr hquot (Nat.not_dvd_of_pos_of_lt ht htr)
    (oneOfLt hr ht htr hquot) _ hS
  -- the full preimage
  have hM : Nat.card (S.toSubgroup.comap (QuotientGroup.mk' N)) = r * s := by
    have h1 := (S.toSubgroup.comap (QuotientGroup.mk' N)).card_mul_index
    have h2 := S.toSubgroup.card_mul_index
    rw [hS, hquot] at h2
    rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),
      Nat.eq_of_mul_eq_mul_left hr.pos h2, hG] at h1
    refine Nat.eq_of_mul_eq_mul_right ht ?_
    rw [h1]; ring
  obtain ⟨R, -, h1, h2⟩ := normalFrom hr hs hsr _ (hSn.comap _) hM
  exact ⟨R, h1, h2⟩

omit [Finite G] in
/-- Atom: `grp.sylow.order-pqr.proof-count-elements`. In a group of order `p * q * r` with primes
`p < q < r` the subgroup `R` of order `r` is normal, and `Q R` is normal of order `q * r` for every
Sylow `q`-subgroup `Q`; the group is not simple. -/
theorem byCounting (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hG : Nat.card G = p * q * r) : Statement G q r := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos).ne')
  obtain ⟨hdp, hdq, hdr⟩ := once hp hq hr hpq hqr
  have hGp : Nat.card G = p * (q * r) := by rw [hG]; ring
  have hGq : Nat.card G = q * (p * r) := by rw [hG]; ring
  have hGr : Nat.card G = r * (p * q) := by rw [hG]; ring
  have get {l : ℕ} (hl : l.Prime) (h : l ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = l := by
    have := Fact.mk hl
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) l h
    exact ⟨zpowers g, by rw [Nat.card_zpowers, hg]⟩
  obtain ⟨R, hR, hn⟩ : ∃ R : Subgroup G, Nat.card R = r ∧ R.Normal := by
    rcases someNormal hp hq hr hpq hqr hG with h | h | h
    · obtain ⟨P, hP⟩ := get hp (hGp ▸ dvd_mul_right _ _)
      exact throughQuotient hr hp.pos hq.pos (hpq.trans hqr) hqr (by rw [hG]; ring) P hP
        (normalOfOne hp hGp hdp h P hP)
    · obtain ⟨Q, hQ⟩ := get hq (hGq ▸ dvd_mul_right _ _)
      exact throughQuotient hr hq.pos hp.pos hqr (hpq.trans hqr) (by rw [hG]; ring) Q hQ
        (normalOfOne hq hGq hdq h Q hQ)
    · obtain ⟨R, hR⟩ := get hr (hGr ▸ dvd_mul_right _ _)
      exact ⟨R, hR, normalOfOne hr hGr hdr h R hR⟩
  refine conclude hp hq hr hpq hqr hG R hR hn fun Q => ?_
  -- the index is `p`, the smallest prime divisor of the order
  have hi : (Q.toSubgroup ⊔ R).index = p := by
    have h1 := (Q.toSubgroup ⊔ R).card_mul_index
    rw [(product hq hr hqr hGq hdq Q R hR hn).2, hG] at h1
    refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos) (h1.trans (by ring))
  refine normal_of_index_eq_minFac_card (hi.trans ?_)
  rw [hG, smallest hp hq hr hpq hqr]

omit [Finite G] in
/-- Atom: `grp.sylow.order-pqr.proof-normal-complement`. The same statement, from a normal complement
of a Sylow `p`-subgroup. -/
theorem byComplement (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hG : Nat.card G = p * q * r) : Statement G q r := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos).ne')
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨hdp, hdq, -⟩ := once hp hq hr hpq hqr
  have hGp : Nat.card G = p * (q * r) := by rw [hG]; ring
  have hGq : Nat.card G = q * (p * r) := by rw [hG]; ring
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have cP : Nat.card P.toSubgroup = p := sylowCard hp hGp hdp P
  have hP : IsCyclic P := isCyclic_of_prime_card cP
  -- `P` lies in the centre of its normaliser, so it has a normal complement `K`
  have hNC := hP.normalizer_le_centralizer (by rw [hG, smallest hp hq hr hpq hqr])
  obtain ⟨K, hKn, hK⟩ : ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' P.toSubgroup :=
    ⟨_, MonoidHom.normal_ker _, MonoidHom.ker_transferSylow_isComplement' P hNC⟩
  have cK : Nat.card K = r * q := by
    have h1 := hK.card_mul_card
    rw [cP, hGp, mul_comm p] at h1
    rw [Nat.eq_of_mul_eq_mul_right hp.pos h1, mul_comm]
  obtain ⟨R, hRK, hR, hn⟩ := normalFrom hr hq.pos hqr K hKn cK
  refine conclude hp hq hr hpq hqr hG R hR hn fun Q => ?_
  -- `K` contains one Sylow `q`-subgroup of `G`, hence all its conjugates
  have hQK : Q.toSubgroup ≤ K := by
    obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow q K))
    have cT : Nat.card (T.toSubgroup.map K.subtype) = q := by
      rw [card_map_of_injective K.subtype_injective]
      exact sylowCard hq (by rw [cK, mul_comm])
        (fun h => hqr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)) T
    obtain ⟨Q', hQ'⟩ := asSylow hq hGq hdq _ cT
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q' Q
    rw [Sylow.coe_subgroup_smul, hQ']
    exact (pointwise_smul_le_pointwise_smul_iff.mpr (map_subtype_le _)).trans
      (Normal.conj_smul_eq_self g K).le
  have e : Q.toSubgroup ⊔ R = K := eq_of_le_of_card_ge (sup_le hQK hRK)
    (by rw [cK, (product hq hr hqr hGq hdq Q R hR hn).2, mul_comm])
  exact e ▸ hKn

end Arche.Lessons.Catalogue.Sylow.OrderPQR
