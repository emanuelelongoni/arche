import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Developments.SylowOrderPqHowManyGroups.Claim01

open Subgroup Pointwise

variable {G : Type*} [Group G] {p q : ℕ}

/-- A subgroup of prime order `r` in a group of order `r * m`, where `r` does not divide `m`, is a
Sylow `r`-subgroup, and the number of Sylow `r`-subgroups divides `m`. -/
lemma sylow_of_card [Finite G] {r m : ℕ} (hr : r.Prime) (hG : Nat.card G = r * m) (hm : ¬ r ∣ m)
    (H : Subgroup G) (hH : Nat.card H = r) :
    (∃ S : Sylow r G, S.toSubgroup = H) ∧ Nat.card (Sylow r G) ∣ m := by
  have := Fact.mk hr
  have hi : H.index = m := by
    have := H.card_mul_index
    rw [hH, hG] at this
    exact Nat.eq_of_mul_eq_mul_left hr.pos this
  let S : Sylow r G := (IsPGroup.of_card (n := 1) (by simpa using hH)).toSylow (by rwa [hi])
  exact ⟨⟨S, rfl⟩, by simpa [S, hi] using S.card_dvd_index⟩

/-- In a group of order `p * q`, `p < q`, there is only one subgroup of order `q`, and it is
normal: the number of them divides `p` and is `1` modulo `q`. -/
lemma unique_q [Finite G] (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    (H : Subgroup G) (hH : Nat.card H = q) :
    H.Normal ∧ ∀ K : Subgroup G, Nat.card K = q → K = H := by
  have := Fact.mk hq
  have hd : ¬ q ∣ p := fun h => absurd (Nat.le_of_dvd hp.pos h) (by omega)
  have hG' : Nat.card G = q * p := by rw [hG, mul_comm]
  obtain ⟨⟨S, hS⟩, hn⟩ := sylow_of_card hq hG' hd H hH
  have h1 : Nat.card (Sylow q G) = 1 := by
    have h2 := card_sylow_modEq_one q G
    have h3 := Nat.le_of_dvd hp.pos hn
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq.one_lt] at h2
  have hs : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp h1).1
  constructor
  · rw [← hS]
    refine ⟨fun n hn g => ?_⟩
    have h4 : g • S = S := Subsingleton.elim _ _
    have h5 : MulAut.conj g • n ∈ MulAut.conj g • S.toSubgroup := smul_mem_pointwise_smul _ _ _ hn
    rw [← Sylow.coe_subgroup_smul, h4] at h5
    simpa using h5
  · intro K hK
    obtain ⟨⟨T, hT⟩, -⟩ := sylow_of_card hq hG' hd K hK
    rw [← hT, ← hS, Subsingleton.elim T S]

/-- The labels. Let `G` have order `p * q` with primes `p < q`, and let it not be cyclic. There are
`a` of order `q`, `b` of order `p` and `s` with `b a b⁻¹ = a ^ s`. For every such choice, `⟨a⟩` is
the only subgroup of order `q`, and with `P i = a ^ i ⟨b⟩ a ^ (-i)` the map `i ↦ P i` is a bijection
from `ℤ/q` to the subgroups of order `p`, conjugation by `a` takes `P i` to `P (i + 1)`, and
conjugation by `b` takes `P i` to `P (s * i)`. -/
theorem certificate (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    (hnc : ¬ IsCyclic G) :
    (∃ (a b : G) (s : ℤ), orderOf a = q ∧ orderOf b = p ∧ b * a * b⁻¹ = a ^ s) ∧
    ∀ (a b : G) (s : ℤ), orderOf a = q → orderOf b = p → b * a * b⁻¹ = a ^ s →
      let P : ZMod q → Subgroup G := fun i => MulAut.conj (a ^ i.val) • zpowers b
      (∀ K : Subgroup G, Nat.card K = q → K = zpowers a) ∧
      Set.BijOn P Set.univ {H : Subgroup G | Nat.card H = p} ∧
      (∀ i, MulAut.conj a • P i = P (i + 1)) ∧
      ∀ i, MulAut.conj b • P i = P (s * i) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  constructor
  · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ dvd_mul_left _ _)
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_right _ _)
    have hn := (unique_q hp hq hpq hG (zpowers a) (by rw [Nat.card_zpowers, ha])).1
    obtain ⟨s, hs⟩ := mem_zpowers_iff.mp (hn.conj_mem a (mem_zpowers a) b)
    exact ⟨a, b, s, ha, hb, hs.symm⟩
  intro a b s ha hb hs P
  have pw (n m : ℤ) (h : (n : ZMod q) = m) : a ^ n = a ^ m := by
    rw [zpow_eq_zpow_iff_modEq, ha]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  have hP (i : ZMod q) (n : ℤ) (h : i = n) : P i = MulAut.conj (a ^ n) • zpowers b := by
    simp only [P]
    rw [← zpow_natCast, pw i.val n (by simp [h])]
  have hcard (i : ZMod q) : Nat.card (P i) = p := by
    simp only [P]
    rw [← Nat.card_congr (equivSMul _ (zpowers b)).toEquiv, Nat.card_zpowers, hb]
  -- the elements that keep `⟨b⟩` under conjugation
  let N : Subgroup G := (MulAction.stabilizer (MulAut G) (zpowers b)).comap MulAut.conj
  have hN (g : G) : g ∈ N ↔ MulAut.conj g • zpowers b = zpowers b := Iff.rfl
  have hbN : zpowers b ≤ N := fun g hg => (hN g).mpr (conj_smul_eq_self_of_mem hg)
  -- `⟨b⟩` is not normal, otherwise `a` and `b` commute and `a * b` generates `G`
  have haN : a ∉ N := by
    intro haN
    have h1 : b * (a * b⁻¹ * a⁻¹) ∈ zpowers b := by
      refine mul_mem (mem_zpowers b) ?_
      have h2 : MulAut.conj a • b⁻¹ ∈ MulAut.conj a • zpowers b :=
        smul_mem_pointwise_smul _ _ _ (inv_mem (mem_zpowers b))
      rw [(hN a).mp haN] at h2
      simpa [mul_assoc] using h2
    have h3 : b * (a * b⁻¹ * a⁻¹) ∈ zpowers a := by
      have : b * (a * b⁻¹ * a⁻¹) = a ^ s * a⁻¹ := by rw [← hs]; group
      rw [this]
      exact mul_mem (zpow_mem (mem_zpowers a) _) (inv_mem (mem_zpowers a))
    have hco : (orderOf a).Coprime (orderOf b) := by
      rw [ha, hb]; exact (Nat.coprime_primes hq hp).mpr hpq.ne'
    have h4 : b * (a * b⁻¹ * a⁻¹) = 1 := by
      have := (disjoint_of_coprime_natCard (H := zpowers a) (K := zpowers b)
        (by rwa [Nat.card_zpowers, Nat.card_zpowers])).eq_bot
      rw [← mem_bot, ← this]
      exact ⟨h3, h1⟩
    have hc : Commute a b := by
      have : b * a = a * b := by
        calc b * a = (b * (a * b⁻¹ * a⁻¹)) * (a * b) := by group
          _ = a * b := by rw [h4, one_mul]
      exact this.symm
    exact hnc (isCyclic_of_orderOf_eq_card (a * b)
      (by rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime hco, ha, hb, hG, mul_comm]))
  -- two equal labels: a power of `a` other than `e` keeps `⟨b⟩`, and so does `a`
  have hinj : Function.Injective P := by
    intro i j hij
    by_contra hne
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective j
    rw [hP _ n rfl, hP _ m rfl] at hij
    have h1 : a ^ (n - m) ∈ N := by
      rw [hN, sub_eq_neg_add, zpow_add, zpow_neg, map_mul, map_inv, mul_smul, hij, inv_smul_smul]
    obtain ⟨u, hu⟩ := ZMod.intCast_surjective (((n - m : ℤ) : ZMod q)⁻¹)
    have h2 : a ^ ((n - m) * u) = a := by
      conv_rhs => rw [← zpow_one a]
      apply pw
      have h3 : ((n - m : ℤ) : ZMod q) ≠ 0 := by
        push_cast; exact sub_ne_zero.mpr hne
      rw [Int.cast_mul, hu, mul_inv_cancel₀ h3, Int.cast_one]
    exact haN (h2 ▸ (zpow_mul a (n - m) u ▸ zpow_mem h1 u))
  refine ⟨(unique_q hp hq hpq hG _ (by rw [Nat.card_zpowers, ha])).2, ⟨fun i _ => hcard i,
    hinj.injOn, ?_⟩, ?_, ?_⟩
  -- there are at most `q` of them
  · have hd : ¬ p ∣ q := fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    have hsy (H : Subgroup G) (hH : Nat.card H = p) := sylow_of_card hp hG hd H hH
    choose S hS using fun i => (hsy (P i) (hcard i)).1
    have hSi : Function.Injective S := fun i j h => hinj (by rw [← hS i, ← hS j, h])
    have hle : Nat.card (Sylow p G) ≤ q := Nat.le_of_dvd hq.pos (hsy _ (hcard 0)).2
    have hb' : Function.Bijective S :=
      hSi.bijective_of_nat_card_le (by rwa [Nat.card_zmod])
    intro H hH
    obtain ⟨T, hT⟩ := (hsy H hH).1
    obtain ⟨i, hi⟩ := hb'.2 T
    exact ⟨i, trivial, by rw [← hS i, hi, hT]⟩
  · intro i
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
    rw [hP _ n rfl, hP _ (1 + n) (by push_cast; ring), zpow_add, zpow_one, map_mul, mul_smul]
  · intro i
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
    have h1 : b * a ^ n = a ^ (s * n) * b := by
      rw [zpow_mul, ← hs, conj_zpow]; group
    rw [hP _ n rfl, hP _ (s * n) (by push_cast; ring), ← mul_smul, ← map_mul, h1, map_mul,
      mul_smul, (hN b).mp (hbN (mem_zpowers b))]

end Arche.Developments.SylowOrderPqHowManyGroups.Claim01
