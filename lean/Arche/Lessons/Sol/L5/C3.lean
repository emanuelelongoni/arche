import Mathlib
import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Arche.Lessons.Catalogue.Sylow.ProductOfTwoGroups
import Arche.Lessons.Catalogue.Sylow.DihedralGroups
import Arche.Lessons.Catalogue.Sylow.OrderPQR
import Arche.Lessons.Catalogue.Sylow.DescentToSubgroup

/-! Solutions of exercises on counting elements and on the existence of Sylow subgroups. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace Arche.Lessons.Sol.L5.C3

open Subgroup Equiv
open scoped Pointwise

/-! ## Helpers -/

lemma syl_card {G : Type*} [Group G] [Finite G] {p a m : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ a ∧ (P : Subgroup G).index = m := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have h1 : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0,
      add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  refine ⟨h1, ?_⟩
  have := (P : Subgroup G).card_mul_index
  rw [show Nat.card (P : Subgroup G) = p ^ a from h1, hG] at this
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) this

lemma syl_dvd {G : Type*} [Group G] [Finite G] {p a m : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  refine ⟨(syl_card hG hm P).2 ▸ P.card_dvd_index, ?_⟩
  have h := card_sylow_modEq_one p G
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt hp.one_lt]

lemma normal_of_count {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h).1
  exact P.normal_of_subsingleton

lemma count_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (h : (P : Subgroup G).Normal) : Nat.card (Sylow p G) = 1 := by
  have := P.unique_of_normal h
  exact Nat.card_unique

/-- In a group of order `p^a * q` with `p^a` Sylow `q`-subgroups there is only one Sylow `p`-subgroup. -/
lemma full_count {G : Type*} [Group G] [Finite G] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (ha : 1 ≤ a) (hG : Nat.card G = p ^ a * q) (hn : Nat.card (Sylow q G) = p ^ a) :
    Nat.card (Sylow p G) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hqp : ¬ q ∣ p ^ a := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  have hpq' : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have hG' : Nat.card G = q ^ 1 * p ^ a := by rw [hG, pow_one, mul_comm]
  have hQ : ∀ Q : Sylow q G, Nat.card Q = q := fun Q => by
    simpa using (syl_card hG' hqp Q).1
  have hord : ∀ (Q : Sylow q G) (x : G), x ∈ Q → x ≠ 1 → orderOf x = q ∧ zpowers x = (Q : Subgroup G) := by
    intro Q x hx hx1
    have h1 : orderOf x ∣ q := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : (Q : Subgroup G))
      rw [Subgroup.orderOf_mk] at this
      exact this.trans (dvd_of_eq (hQ Q))
    have h2 : orderOf x = q := by
      rcases (Nat.dvd_prime hq).1 h1 with h | h
      · exact absurd (orderOf_eq_one_iff.1 h) hx1
      · exact h
    refine ⟨h2, Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hx) ?_⟩
    rw [Nat.card_zpowers, h2]; exact le_of_eq (hQ Q)
  let f : (Σ Q : Sylow q G, {x : (Q : Subgroup G) // x ≠ 1}) →
      {x : G | ¬ ∃ j, orderOf x = p ^ j} := fun s =>
    ⟨s.2.1.1, by
      rintro ⟨j, hj⟩
      have := (hord s.1 _ s.2.1.2 (fun h => s.2.2 (Subtype.ext h))).1
      rw [this] at hj
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, pow_zero] at hj; exact hq.one_lt.ne' hj
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hj ▸ dvd_pow_self p h.ne'))⟩
  have hf : Function.Injective f := by
    rintro ⟨Q, ⟨⟨x, hx⟩, hx1⟩⟩ ⟨Q', ⟨⟨y, hy⟩, hy1⟩⟩ h
    have hxy : x = y := congrArg Subtype.val h
    subst hxy
    have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
    have : Q = Q' := Sylow.ext ((hord Q x hx hx1').2.symm.trans (hord Q' x hy hx1').2)
    subst this; rfl
  have hcard := Nat.card_le_card_of_injective f hf
  have : Fintype (Sylow q G) := Fintype.ofFinite _
  rw [Nat.card_sigma] at hcard
  have hfib : ∀ Q : Sylow q G, Nat.card {x : (Q : Subgroup G) // x ≠ 1} = q - 1 := by
    intro Q
    have : Fintype (Q : Subgroup G) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (hQ Q)
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn] at hcard
  rw [Nat.card_coe_set_eq] at hcard
  refine (Arche.Lessons.Catalogue.Sylow.ForcedOrders.no_room (p := p) (a := a) (m := q) hp ha hG hpq' ?_).1
  refine le_trans (le_of_eq ?_) hcard
  rw [hG, Nat.mul_sub_one]

/-! ## counting-elements.15 -/

/-- The kernel of conjugation on the Sylow `p`-subgroups is the core of a Sylow `p`-subgroup. -/
lemma core_eq {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (G : Type*) [Group G] [Finite G]
    (hker : (MulAction.toPermHom G (Sylow p G)).ker ≤ ⨅ S : Sylow p G, (S : Subgroup G))
    (hW : ∀ W : Subgroup (MulAction.toPermHom G (Sylow p G)).range, W.Normal → IsPGroup p W → W = ⊥) :
    (MulAction.toPermHom G (Sylow p G)).ker = ⨅ S : Sylow p G, (S : Subgroup G) := by
  refine le_antisymm hker ?_
  set C : Subgroup G := ⨅ S : Sylow p G, (S : Subgroup G) with hC
  have hCn : C.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [hC, mem_iInf]
    intro S
    have := mem_iInf.1 hn (g⁻¹ • S)
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
    simpa [MulAut.smul_def] using this
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have hCp : IsPGroup p C := S.isPGroup'.to_le (iInf_le _ S)
  set φ := MulAction.toPermHom G (Sylow p G) with hφ
  have h := hW (C.map φ.rangeRestrict) (hCn.map _ φ.rangeRestrict_surjective) (hCp.map _)
  rw [Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict] at h
  exact h

lemma ce15_a {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (G : Type*) [Group G]
    [Finite G] (hG : Nat.card G = p ^ a * q) :
    ∃ j ≤ a, orderOf (p : ZMod q) ∣ j ∧ Nat.card (Sylow q G) = p ^ j := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hqp : ¬ q ∣ p ^ a := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  have hG' : Nat.card G = q ^ 1 * p ^ a := by rw [hG, pow_one, mul_comm]
  have h := syl_dvd hG' hqp
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).1 h.1
  refine ⟨j, hj, ?_, he⟩
  apply orderOf_dvd_of_pow_eq_one
  have := h.2
  rw [he] at this
  have h2 : ((p ^ j : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [this, Nat.mod_eq_of_lt hq.one_lt]
  simpa using h2

lemma ce15_b {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (ha : 1 ≤ a)
    (hd : a ≤ orderOf (p : ZMod q)) (G : Type*) [Group G] [Finite G] (hG : Nat.card G = p ^ a * q) :
    (∀ S : Sylow p G, (S : Subgroup G).Normal) ∨ (∀ Q : Sylow q G, (Q : Subgroup G).Normal) := by
  obtain ⟨j, hj, hdj, he⟩ := ce15_a hpq G hG
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h, pow_zero] at he
    exact Or.inr (normal_of_count he)
  · have : j = a := le_antisymm hj (hd.trans (Nat.le_of_dvd h hdj))
    rw [this] at he
    exact Or.inl (normal_of_count (full_count hpq ha hG he))

/-- Steps 2 and 3 for every order `p^a * q`. -/
lemma core_action {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (G : Type*) [Group G]
    [Finite G] (hG : Nat.card G = p ^ a * q)
    (hP : ¬ ∀ S : Sylow p G, (S : Subgroup G).Normal)
    (hQ : ¬ ∀ Q : Sylow q G, (Q : Subgroup G).Normal) :
    Nat.card (Sylow p G) = q ∧
    (MulAction.toPermHom G (Sylow p G)).ker ≤ ⨅ S : Sylow p G, (S : Subgroup G) ∧
    (∃ i, 1 ≤ i ∧ Nat.card (MulAction.toPermHom G (Sylow p G)).range = q * p ^ i) ∧
    (∀ x y : Sylow p G, ∃ h : (MulAction.toPermHom G (Sylow p G)).range, (h : Perm (Sylow p G)) x = y) ∧
    ∀ W : Subgroup (MulAction.toPermHom G (Sylow p G)).range, W.Normal → IsPGroup p W → W = ⊥ := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq' : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  set φ := MulAction.toPermHom G (Sylow p G) with hφ
  have hn : Nat.card (Sylow p G) = q := by
    rcases (Nat.dvd_prime hq).1 (syl_dvd hG hpq').1 with h | h
    · exact absurd (fun S => normal_of_count h S) hP
    · exact h
  have hker : ∀ S : Sylow p G, φ.ker ≤ (S : Subgroup G) := by
    intro S g hg
    have hS : g • S = S := by
      have := DFunLike.congr_fun (show φ g = 1 from hg) S
      simpa [hφ] using this
    have hnorm : normalizer ((S : Subgroup G) : Set G) = (S : Subgroup G) := by
      symm
      refine Subgroup.eq_of_le_of_card_ge le_normalizer ?_
      have h1 := (S : Subgroup G).card_mul_index
      have h2 := (normalizer ((S : Subgroup G) : Set G)).card_mul_index
      have h3 : (normalizer ((S : Subgroup G) : Set G)).index = q := S.card_eq_index_normalizer.symm.trans hn
      rw [h3] at h2
      rw [(syl_card hG hpq' S).2] at h1
      exact le_of_eq (Nat.eq_of_mul_eq_mul_right hq.pos (h2.trans h1.symm))
    rw [← hnorm]
    exact Sylow.smul_eq_iff_mem_normalizer.1 hS
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨l, hl, hLc⟩ : ∃ l ≤ a, Nat.card φ.ker = p ^ l := by
    have h := Subgroup.card_dvd_of_le (hker S)
    rw [show Nat.card (S : Subgroup G) = p ^ a from (syl_card hG hpq' S).1] at h
    exact (Nat.dvd_prime_pow hp).1 h
  have hmul : Nat.card φ.range * Nat.card φ.ker = p ^ a * q := by
    rw [← Subgroup.index_ker, mul_comm, φ.ker.card_mul_index, hG]
  have hr : Nat.card φ.range = q * p ^ (a - l) := by
    have : p ^ a = p ^ (a - l) * p ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
    rw [hLc, this] at hmul
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos l) (hmul.trans ?_)
    ring
  have htrans : ∀ x y : Sylow p G, ∃ h : φ.range, (h : Perm (Sylow p G)) x = y := by
    intro x y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨⟨φ g, g, rfl⟩, by simpa [hφ] using hg⟩
  refine ⟨hn, le_iInf hker, ⟨a - l, ?_, hr⟩, htrans, ?_⟩
  · by_contra h
    have hla : l = a := by omega
    apply hP
    intro T
    have : φ.ker = (T : Subgroup G) := by
      refine Subgroup.eq_of_le_of_card_ge (hker T) ?_
      rw [hLc, hla]; exact le_of_eq (syl_card hG hpq' T).1
    rw [← this]; infer_instance
  · intro W hW hWp
    have hndvd : ¬ p ∣ Nat.card (Sylow p G) := by rw [hn]; exact hpq'
    obtain ⟨s, hs⟩ := hWp.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p G) hndvd
    rw [eq_bot_iff]
    intro w hw
    rw [mem_bot]
    apply Subtype.ext
    ext1 y
    obtain ⟨h, hh⟩ := htrans s y
    have hc : h⁻¹ * w * h ∈ W := by simpa using hW.conj_mem w hw h⁻¹
    have hfix : ((h⁻¹ * w * h : φ.range) : Perm (Sylow p G)) s = s := hs ⟨_, hc⟩
    have := congrArg (h : Perm (Sylow p G)) hfix
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Perm.mul_apply, Perm.coe_inv,
      Equiv.apply_symm_apply] at this
    rw [hh] at this
    exact this

/-! ### Order 112 -/

lemma comm_of_order14 {G : Type*} [Group G] [Finite G] (N : Subgroup G) (hN : Nat.card N = 14)
    (x z : G) (hx : x ∈ N) (hz : z ∈ N) (hox : orderOf x = 7) (hoz : orderOf z = 2)
    (hc : Commute x z) : N ≤ centralizer (N : Set G) := by
  have ho : orderOf (x * z) = 14 := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hox, hoz]; norm_num), hox, hoz]
  have : zpowers (x * z) = N := by
    refine Subgroup.eq_of_le_of_card_ge (zpowers_le.2 (N.mul_mem hx hz)) ?_
    rw [Nat.card_zpowers, ho, hN]
  intro a ha
  rw [mem_centralizer_iff]
  intro b hb
  rw [← this] at ha
  rw [SetLike.mem_coe, ← this] at hb
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ha
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hb
  rw [← zpow_add, ← zpow_add, add_comm]

lemma ord27 : orderOf (2 : ZMod 7) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma no_112 (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 112)
    (h2 : ¬ ∀ S : Sylow 2 G, (S : Subgroup G).Normal)
    (h7 : ¬ ∀ Q : Sylow 7 G, (Q : Subgroup G).Normal) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hG' : Nat.card G = 2 ^ 4 * 7 := by rw [hG]; norm_num
  have hG7 : Nat.card G = 7 ^ 1 * 16 := by rw [hG]; norm_num
  obtain ⟨hn2, hker, ⟨i, hi1, hr⟩, htrans, hW⟩ := core_action (p := 2) (q := 7) (a := 4)
    (by norm_num) G hG' h2 h7
  have hn7 : Nat.card (Sylow 7 G) = 8 := by
    obtain ⟨j, hj, hdj, he⟩ := ce15_a (p := 2) (q := 7) (a := 4) (by norm_num) G hG'
    have ho : orderOf ((2 : ℕ) : ZMod 7) = 3 :=
      by
        simpa using ord27
    rw [ho] at hdj
    have : j = 0 ∨ j = 3 := by omega
    rcases this with h | h
    · rw [h, pow_zero] at he
      exact absurd (fun Q => normal_of_count he Q) h7
    · rw [he, h]; norm_num
  set φ := MulAction.toPermHom G (Sylow 2 G) with hφ
  set H := φ.range with hH
  have hmul : Nat.card H * Nat.card φ.ker = 112 := by
    rw [hH, ← Subgroup.index_ker, mul_comm, φ.ker.card_mul_index, hG]
  have hi4 : i ≤ 4 := by
    have : 7 * 2 ^ i ∣ 7 * 2 ^ 4 := by rw [← hr]; exact ⟨_, by rw [hmul]; norm_num⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) this)
  have hHfin : Finite H := inferInstance
  have hFin : Fintype (Sylow 2 G) := Fintype.ofFinite _
  have hcX : Fintype.card (Sylow 2 G) = 7 := by rw [← Nat.card_eq_fintype_card, hn2]
  have hnot2 : ∀ (U : Subgroup H), U.Normal → Nat.card U = 8 → False := by
    intro U hU hc
    have := hW U hU (IsPGroup.of_card (n := 3) hc)
    rw [this] at hc
    simp at hc
  have hi : i = 1 := by
    have hHc : Nat.card H = 2 ^ i * 7 := by rw [hr, mul_comm]
    have hH7 : Nat.card H = 7 ^ 1 * 2 ^ i := by rw [hr, pow_one]
    have h72 : ¬ 7 ∣ 2 ^ i := fun h => by
      have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h
      omega
    have h27 : ¬ 2 ∣ 7 := by norm_num
    have hd := syl_dvd hH7 h72
    obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd.1
    have hj' : j = 0 ∨ j = 3 := by
      have : j ≤ 4 := hj.trans hi4
      have h := hd.2
      rw [he] at h
      interval_cases j <;> simp_all
    rcases hj' with hj0 | hj3
    · rw [hj0, pow_zero] at he
      obtain ⟨Q⟩ : Nonempty (Sylow 7 H) := inferInstance
      have hQn := normal_of_count he Q
      have hQc : Nat.card (Q : Subgroup H) = 7 := by
        have h : Nat.card Q = 7 ^ 1 := (syl_card hH7 h72 Q).1
        simpa using h
      have horb : ∀ x y : Sylow 2 G, ∃ c : (Q : Subgroup H), ((c : H) : Perm (Sylow 2 G)) x = y := by
        intro x y
        have hsm : ∀ (h : H) (z : Sylow 2 G), h • z = (h : Perm (Sylow 2 G)) z := fun _ _ => rfl
        have hdvd : Nat.card (MulAction.orbit (Q : Subgroup H) x) ∣ 7 := by
          rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
          exact (Subgroup.index_dvd_card _).trans (dvd_of_eq hQc)
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 hdvd with h | h
        · exfalso
          have hfix : ∀ c : (Q : Subgroup H), c • x = x := by
            intro c
            have hsub : (MulAction.orbit (Q : Subgroup H) x).Subsingleton := by
              rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at h
              obtain ⟨b, hb⟩ := h
              rw [hb]; exact Set.subsingleton_singleton
            exact hsub (MulAction.mem_orbit x c) (MulAction.mem_orbit_self x)
          have hbot : (Q : Subgroup H) = ⊥ := by
            rw [eq_bot_iff]
            intro c hc
            rw [mem_bot]
            apply Subtype.ext
            ext1 z
            obtain ⟨g, hg⟩ := htrans x z
            have hc' : g⁻¹ * c * g ∈ (Q : Subgroup H) := by simpa using hQn.conj_mem c hc g⁻¹
            have hf : ((g⁻¹ * c * g : H) : Perm (Sylow 2 G)) x = x := hfix ⟨_, hc'⟩
            have := congrArg (g : Perm (Sylow 2 G)) hf
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Perm.mul_apply, Perm.coe_inv,
              Equiv.apply_symm_apply] at this
            rw [hg] at this
            exact this
          rw [hbot] at hQc
          simp at hQc
        · have huniv : MulAction.orbit (Q : Subgroup H) x = Set.univ := by
            refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
            rw [Set.ncard_univ, hn2, ← Nat.card_coe_set_eq, h]
          have : y ∈ MulAction.orbit (Q : Subgroup H) x := by rw [huniv]; trivial
          exact this
      obtain ⟨T⟩ : Nonempty (Sylow 2 H) := inferInstance
      have hTc : Nat.card (T : Subgroup H) = 2 ^ i := (syl_card hHc h27 T).1
      have := hQn
      let ψ : (T : Subgroup H) →* MulAut (Q : Subgroup H) :=
        (MulAut.conjNormal (H := (Q : Subgroup H))).comp (T : Subgroup H).subtype
      have hψ : Function.Injective ψ := by
        rw [injective_iff_map_eq_one]
        intro t ht
        have hcomm : ∀ c : (Q : Subgroup H), (t : H) * c = c * t := by
          intro c
          have h1 := DFunLike.congr_fun ht c
          have h2 := congrArg (Subtype.val) h1
          simp only [ψ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply,
            MulAut.one_apply] at h2
          exact mul_inv_eq_iff_eq_mul.1 h2
        have h2n : ¬ 2 ∣ Nat.card (Sylow 2 G) := by rw [hn2]; exact h27
        obtain ⟨s, hs⟩ := (IsPGroup.of_card hTc).nonempty_fixed_point_of_prime_not_dvd_card
          (Sylow 2 G) h2n
        apply Subtype.ext
        apply Subtype.ext
        ext1 y
        obtain ⟨c, hc⟩ := horb s y
        have hts : ((t : H) : Perm (Sylow 2 G)) s = s := hs t
        have := DFunLike.congr_fun (congrArg Subtype.val (hcomm c)) s
        simp only [Subgroup.coe_mul, Perm.mul_apply, hts, hc] at this
        exact this
      have hdvd := Subgroup.card_dvd_of_injective ψ hψ
      have hcyc : IsCyclic (Q : Subgroup H) := isCyclic_of_prime_card hQc
      rw [hTc, Nat.card_congr (IsCyclic.mulAutMulEquiv (Q : Subgroup H)).toEquiv, hQc,
        Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime (by norm_num : Nat.Prime 7)] at hdvd
      have : i ≤ 4 := hi4
      interval_cases i <;> first | rfl | omega
    · exfalso
      have he8 : Nat.card (Sylow 7 H) = 8 := by rw [he, hj3]; norm_num
      have h8 : 3 ≤ i := by omega
      have : i = 3 ∨ i = 4 := by omega
      rcases this with h3 | h4
      · have h56 : Nat.card H = 2 ^ 3 * 7 := by rw [hHc, h3]
        have h1 := full_count (p := 2) (q := 7) (a := 3) (by norm_num) (by norm_num) h56
          (by rw [he8]; norm_num)
        obtain ⟨U⟩ : Nonempty (Sylow 2 H) := inferInstance
        exact hnot2 U (normal_of_count h1 U) ((syl_card h56 h27 U).1.trans (by norm_num))
      · have hH112 : Nat.card H = 112 := by rw [hHc, h4]; norm_num
        let σ : H →* ℤˣ := (Perm.sign (α := Sylow 2 G)).comp H.subtype
        have hσ : Function.Surjective σ := by
          intro u
          rcases Int.units_eq_one_or u with h | h
          · exact ⟨1, by rw [map_one, h]⟩
          by_contra hcon
          have hle : H ≤ alternatingGroup (Sylow 2 G) := by
            intro g hg
            rw [Perm.mem_alternatingGroup]
            rcases Int.units_eq_one_or (Perm.sign g) with h' | h'
            · exact h'
            · exact absurd ⟨⟨g, hg⟩, h'.trans h.symm⟩ hcon
          have hd := Subgroup.card_dvd_of_le hle
          have : Nontrivial (Sylow 2 G) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
          have ha := two_mul_nat_card_alternatingGroup (α := Sylow 2 G)
          rw [Nat.card_perm, hn2] at ha
          have ha' : Nat.card (alternatingGroup (Sylow 2 G)) = 2520 := by
            have : Nat.factorial 7 = 5040 := by decide
            omega
          rw [ha', hH112] at hd
          omega
        set E := σ.ker with hE
        have hEc : Nat.card E = 2 ^ 3 * 7 := by
          have h1 := E.card_mul_index
          rw [hE, Subgroup.index_ker, MonoidHom.range_eq_top.2 hσ, Subgroup.card_top, ← hE, hH112] at h1
          have : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
          rw [this] at h1
          omega
        have hmem : ∀ g : H, g ^ 7 = 1 → g ∈ E := by
          intro g hg
          have h7' : σ g ^ 7 = 1 := by rw [← map_pow, hg, map_one]
          rw [hE, MonoidHom.mem_ker]
          rcases Int.units_eq_one_or (σ g) with h | h
          · exact h
          · rw [h] at h7'; exact absurd h7' (by decide)
        have h77 : ¬ 7 ∣ 2 ^ 3 := by norm_num
        have hE7 : Nat.card E = 7 ^ 1 * 2 ^ 3 := by rw [hEc]; norm_num
        have hQcard : ∀ Q : Sylow 7 H, Nat.card (Q : Subgroup H) = 7 := by
          intro Q
          have h : Nat.card Q = 7 ^ 1 := (syl_card hH7 h72 Q).1
          simpa using h
        have hQE : ∀ Q : Sylow 7 H, (Q : Subgroup H) ≤ E := by
          intro Q g hg
          apply hmem
          have := pow_card_eq_one' (G := (Q : Subgroup H)) (x := ⟨g, hg⟩)
          rw [hQcard Q] at this
          exact congrArg Subtype.val this
        have hn7E : Nat.card (Sylow 7 E) = 8 := by
          rcases (Nat.dvd_prime_pow Nat.prime_two).1 (syl_dvd hE7 h77).1 with ⟨k, hk, hke⟩
          have hmod := (syl_dvd hE7 h77).2
          rw [hke] at hmod ⊢
          have : k = 0 ∨ k = 3 := by interval_cases k <;> simp_all
          rcases this with h | h
          · exfalso
            rw [h, pow_zero] at hke
            have : Subsingleton (Sylow 7 E) := (Nat.card_eq_one_iff_unique.1 hke).1
            have hsub : ∀ Q : Sylow 7 H, ∃ R : Sylow 7 E, (R : Subgroup E) = (Q : Subgroup H).subgroupOf E := by
              intro Q
              have hc : Nat.card ((Q : Subgroup H).subgroupOf E) = 7 := by
                rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hQE Q)).toEquiv, hQcard]
              obtain ⟨R, hR⟩ := (IsPGroup.of_card (p := 7) (n := 1) (by rw [hc, pow_one])).exists_le_sylow
              have hRc : Nat.card (R : Subgroup E) = 7 ^ 1 := (syl_card hE7 h77 R).1
              exact ⟨R, (Subgroup.eq_of_le_of_card_ge hR (by rw [hc, hRc]; norm_num)).symm⟩
            have : Subsingleton (Sylow 7 H) := ⟨fun Q Q' => by
              obtain ⟨R, hR⟩ := hsub Q
              obtain ⟨R', hR'⟩ := hsub Q'
              have h := Subsingleton.elim R R'
              rw [h, hR'] at hR
              have h2 := congrArg (Subgroup.map E.subtype) hR
              rw [Subgroup.map_subgroupOf_eq_of_le (hQE Q), Subgroup.map_subgroupOf_eq_of_le (hQE Q')] at h2
              exact Sylow.ext h2.symm⟩
            have h1 : Nat.card (Sylow 7 H) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 this
            omega
          · rw [h]; norm_num
        have hE56 : Nat.card E = 2 ^ 3 * 7 := hEc
        have h1 := full_count (p := 2) (q := 7) (a := 3) (by norm_num) (by norm_num) hE56
          (by rw [hn7E]; norm_num)
        obtain ⟨U⟩ : Nonempty (Sylow 2 E) := inferInstance
        have hUn := normal_of_count h1 U
        have hUc : Nat.card (U : Subgroup E) = 2 ^ 3 := (syl_card hE56 h27 U).1
        have : (U : Subgroup E).Characteristic := U.characteristic_of_normal hUn
        have : E.Normal := by rw [hE]; infer_instance
        have hUH : ((U : Subgroup E).map E.subtype).Normal := inferInstance
        refine hnot2 _ hUH ?_
        rw [Subgroup.card_map_of_injective E.subtype_injective, hUc]; norm_num
  have hH14 : Nat.card H = 14 := by rw [hr, hi]; norm_num
  set L := φ.ker with hL
  have hL8 : Nat.card L = 8 := by rw [hH14] at hmul; omega
  have hLn : L.Normal := by rw [hL]; infer_instance
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have h716 : ¬ 7 ∣ 16 := by norm_num
  have hPc : Nat.card (P : Subgroup G) = 7 := by
    have h : Nat.card P = 7 ^ 1 := (syl_card hG7 h716 P).1
    simpa using h
  set N := normalizer ((P : Subgroup G) : Set G) with hNdef
  have hNc : Nat.card N = 14 := by
    have h := N.card_mul_index
    have h3 : (normalizer ((P : Subgroup G) : Set G)).index = 8 := P.card_eq_index_normalizer.symm.trans hn7
    rw [← hNdef] at h3
    rw [h3, hG] at h
    omega
  have hPN : (P : Subgroup G) ≤ N := le_normalizer
  have hcyc : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hPc
  obtain ⟨x, hxP, hox⟩ : ∃ x ∈ (P : Subgroup G), orderOf x = 7 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (P : Subgroup G))
    exact ⟨g, g.2, by rw [Subgroup.orderOf_coe, hg, hPc]⟩
  have hxz : zpowers x = (P : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hxP) (by rw [Nat.card_zpowers, hox, hPc])
  have hx7 : x ^ 7 = 1 := by rw [← hox]; exact pow_orderOf_eq_one x
  have hnoabel : ¬ N ≤ centralizer (N : Set G) := by
    intro hab
    have hPcent : normalizer ((P : Subgroup G) : Set G) ≤ centralizer ((P : Subgroup G) : Set G) :=
      hab.trans (centralizer_le hPN)
    have hcompl := MonoidHom.ker_transferSylow_isComplement' P hPcent
    set K := (MonoidHom.transferSylow P hPcent).ker with hK
    have hKc : Nat.card K = 2 ^ 4 := by
      have h := hcompl.card_mul_card
      rw [hPc, hG] at h
      omega
    have hKn : K.Normal := by rw [hK]; infer_instance
    obtain ⟨S, hS⟩ := (IsPGroup.of_card hKc).exists_le_sylow
    have hSc : Nat.card (S : Subgroup G) = 2 ^ 4 := (syl_card hG' (by norm_num) S).1
    have hKS : K = (S : Subgroup G) := Subgroup.eq_of_le_of_card_ge hS (by rw [hKc, hSc])
    have := count_of_normal S (hKS ▸ hKn)
    omega
  have hcommN : ∀ z ∈ N, orderOf z = 2 → ¬ Commute x z := fun z hz ho hc =>
    hnoabel (comm_of_order14 N hNc x z (hPN hxP) hz hox ho hc)
  have hL2 : ∀ z ∈ L, z ^ 8 = 1 := by
    intro z hz
    have := pow_card_eq_one' (G := L) (x := ⟨z, hz⟩)
    rw [hL8] at this
    exact congrArg Subtype.val this
  have hCL : ∀ z ∈ L, Commute x z → z = 1 := by
    intro z hz hc
    by_contra hz1
    have hdz : orderOf z ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one (hL2 z hz)
    obtain ⟨k, hk, hke⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdz
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, pow_zero, orderOf_eq_one_iff] at hke; exact absurd hke hz1
      · exact h
    set w := z ^ 2 ^ (k - 1) with hw
    have how : orderOf w = 2 := by
      rw [hw, orderOf_pow_of_dvd (by positivity) (by rw [hke]; exact pow_dvd_pow 2 (by omega)), hke,
        Nat.pow_div (by omega) (by norm_num), show k - (k - 1) = 1 by omega, pow_one]
    have hcw : Commute x w := hc.pow_right _
    refine hcommN w ?_ how hcw
    rw [hNdef, mem_normalizer_iff]
    intro h
    rw [← hxz]
    have hcent : ∀ h ∈ zpowers x, w * h * w⁻¹ = h := by
      intro h hh
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hh
      rw [(hcw.zpow_left j).symm.eq, mul_inv_cancel_right]
    constructor
    · intro hh; rw [hcent h hh]; exact hh
    · intro hh
      have h1 := hcent _ hh
      have h2 : w * h * w⁻¹ = h := mul_left_cancel (mul_right_cancel h1)
      rw [h2] at hh; exact hh
  obtain ⟨t, ht⟩ : ∃ t : N, orderOf t = 2 :=
    exists_prime_orderOf_dvd_card' 2 (by rw [hNc]; norm_num)
  set s : G := (t : G) with hs
  have hos : orderOf s = 2 := by rw [hs, Subgroup.orderOf_coe, ht]
  have hs2 : s * s = 1 := by rw [← pow_two, ← hos, pow_orderOf_eq_one]
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hsx : s * x * s⁻¹ = x⁻¹ := by
    have hmem : s * x * s⁻¹ ∈ zpowers x := by
      rw [hxz]; exact (mem_normalizer_iff.1 t.2 x).1 hxP
    have hmem' : s * x * s⁻¹ ∈ Submonoid.powers x := mem_powers_iff_mem_zpowers.2 hmem
    obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 hmem'
    have hk' : x ^ (k % 7) = s * x * s⁻¹ := by rw [← hox, pow_mod_orderOf, hk]
    have hkk : x ^ ((k % 7) * (k % 7)) = x := by
      rw [pow_mul, hk', conj_pow, hk']
      rw [hsinv]
      calc s * (s * x * s) * s = (s * s) * x * (s * s) := by group
        _ = x := by rw [hs2, one_mul, mul_one]
    have hmod : (k % 7) * (k % 7) % 7 = 1 := by
      have : x ^ ((k % 7) * (k % 7)) = x ^ 1 := by rw [hkk, pow_one]
      rw [pow_eq_pow_iff_modEq, hox] at this
      exact this
    have hlt : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have h16 : k % 7 = 1 ∨ k % 7 = 6 := by
      generalize k % 7 = m at hmod hlt ⊢
      interval_cases m <;> simp_all
    rcases h16 with h | h
    · rw [h, pow_one] at hk'
      have : Commute x s := by
        have := congrArg (· * s) hk'
        simp only [inv_mul_cancel_right] at this
        exact this
      exact absurd this (hcommN s t.2 hos)
    · rw [h] at hk'
      rw [← hk']
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx7)
  obtain ⟨v, hvL, hv1, hsv⟩ : ∃ v ∈ L, v ≠ 1 ∧ s * v * s⁻¹ = v := by
    have hinv : ∀ z : G, s * (s * z * s⁻¹) * s⁻¹ = z := by
      intro z
      rw [hsinv]
      calc s * (s * z * s) * s = (s * s) * z * (s * s) := by group
        _ = z := by rw [hs2, one_mul, mul_one]
    have hmap : ∀ z : {z : L // z ≠ 1}, ∃ h : s * (z.1 : G) * s⁻¹ ∈ L, (⟨_, h⟩ : L) ≠ 1 := by
      intro z
      refine ⟨hLn.conj_mem _ z.1.2 s, fun h => z.2 (Subtype.ext ?_)⟩
      have h' : s * (z.1 : G) * s⁻¹ = 1 := congrArg Subtype.val h
      rw [conj_eq_one_iff] at h'
      exact h'
    let f : {z : L // z ≠ 1} → {z : L // z ≠ 1} := fun z => ⟨⟨_, (hmap z).1⟩, (hmap z).2⟩
    have hf : Function.Involutive f := fun z => Subtype.ext (Subtype.ext (hinv _))
    have hcard : Nat.card {z : L // z ≠ 1} = 7 := by
      have : Fintype L := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, hL8]
    have : Fintype {z : L // z ≠ 1} := Fintype.ofFinite _
    have hσ2 : hf.toPerm f ^ (2 ^ 1) = 1 := by
      ext1 z; rw [pow_one, pow_two, Perm.mul_apply, Perm.one_apply]; exact hf z
    obtain ⟨z, hz⟩ := Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
      (by rw [← Nat.card_eq_fintype_card, hcard]; norm_num) hσ2
    refine ⟨(z.1 : G), z.1.2, fun h => z.2 (Subtype.ext h), ?_⟩
    exact congrArg (fun w => (w.1 : G)) hz
  set w : ℕ → G := fun k => x ^ k * v * (x ^ k)⁻¹ with hw
  have hwL : ∀ k, w k ∈ L := fun k => hLn.conj_mem v hvL _
  have hw1 : ∀ k, w k ≠ 1 := fun k h => hv1 (conj_eq_one_iff.1 h)
  have hwmod : ∀ k, w k = w (k % 7) := by
    intro k
    simp only [hw]
    rw [← hox, pow_mod_orderOf]
  have hwadd : ∀ j k, x ^ j * w k * (x ^ j)⁻¹ = w (j + k) := by
    intro j k
    simp only [hw, pow_add, mul_inv_rev]
    group
  have hw0 : w 0 = v := by simp [hw]
  have hne : ∀ d, 0 < d → d < 7 → w d ≠ v := by
    intro d hd hd7 h
    have hcd : Commute (x ^ d) v := by
      have := congrArg (· * x ^ d) h
      simp only [hw, inv_mul_cancel_right] at this
      exact this
    have hco : (orderOf x).Coprime d := by
      rw [hox]
      exact Nat.coprime_of_lt_prime hd.ne' hd7 (by norm_num)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := x) (n := d) hco.symm
    have : Commute x v := by rw [← hm]; exact hcd.pow_left m
    exact hv1 (hCL v hvL this)
  have hinj : ∀ j k, w j = w k → j % 7 = k % 7 := by
    intro j k h
    rw [hwmod j, hwmod k] at h
    have key : ∀ a b, a < b → b < 7 → w a ≠ w b := by
      intro a b hab hb h
      refine hne (b - a) (by omega) (by omega) ?_
      have h1 := hwadd a (b - a)
      rw [show a + (b - a) = b by omega, ← h] at h1
      have h2 : w a = x ^ a * v * (x ^ a)⁻¹ := rfl
      rw [h2] at h1
      exact mul_left_cancel (mul_right_cancel h1)
    have h1 : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have h2 : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
    rcases lt_trichotomy (j % 7) (k % 7) with h' | h' | h'
    · exact absurd h (key _ _ h' h2)
    · exact h'
    · exact absurd h.symm (key _ _ h' h1)
  have hall : ∀ z ∈ L, z ≠ 1 → ∃ k < 7, z = w k := by
    have : Fintype L := Fintype.ofFinite _
    let f : Option (Fin 7) → L := fun o => o.elim 1 (fun k => ⟨w k, hwL k⟩)
    have hf : Function.Injective f := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hw1 _)
      · exact absurd (congrArg Subtype.val h) (hw1 _)
      · have := hinj _ _ (congrArg Subtype.val h)
        rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
        rw [Fin.ext this]
    have hb := (Fintype.bijective_iff_injective_and_card f).2
      ⟨hf, by rw [← Nat.card_eq_fintype_card (α := L), hL8]; simp⟩
    intro z hz hz1
    obtain ⟨o, ho⟩ := hb.2 ⟨z, hz⟩
    cases o with
    | none => exact absurd (congrArg Subtype.val ho).symm hz1
    | some k => exact ⟨k, k.2, (congrArg Subtype.val ho).symm⟩
  have hvv : v * v = 1 := by
    have : Fintype L := Fintype.ofFinite _
    obtain ⟨y, hy⟩ : ∃ y : L, orderOf y = 2 :=
      exists_prime_orderOf_dvd_card' 2 (by rw [hL8]; norm_num)
    have hyo : orderOf (y : G) = 2 := by rw [Subgroup.orderOf_coe, hy]
    have hy1 : (y : G) ≠ 1 := fun h => by rw [h, orderOf_one] at hyo; omega
    obtain ⟨k, _, hk⟩ := hall _ y.2 hy1
    have : (y : G) * y = 1 := by rw [← pow_two, ← hyo, pow_orderOf_eq_one]
    rw [hk] at this
    simp only [hw] at this
    rwa [conj_mul, conj_eq_one_iff] at this
  have hsq : ∀ z ∈ L, z * z = 1 := by
    intro z hz
    by_cases h : z = 1
    · rw [h, one_mul]
    obtain ⟨k, _, rfl⟩ := hall z hz h
    simp only [hw]
    rw [conj_mul, hvv, mul_one, mul_inv_cancel]
  have hab : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a := by
    intro a ha b hb
    have e : ∀ z ∈ L, z⁻¹ = z := fun z hz => inv_eq_of_mul_eq_one_right (hsq z hz)
    calc a * b = (a * b)⁻¹ := (e _ (L.mul_mem ha hb)).symm
      _ = b * a := by rw [mul_inv_rev, e a ha, e b hb]
  have hprod1 : v * w 1 ≠ 1 := by
    intro h
    have : w 1 = v := by
      have h' := eq_inv_of_mul_eq_one_right h
      rw [h', inv_eq_of_mul_eq_one_right hvv]
    exact hne 1 (by norm_num) (by norm_num) this
  obtain ⟨m, hm7, hm⟩ := hall _ (L.mul_mem hvL (hwL 1)) hprod1
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, hw0] at hm
    exact hw1 1 (mul_left_cancel (hm.trans (mul_one v).symm))
  have hshift : ∀ k, w k * w (k + 1) = w (k + m) := by
    intro k
    have h := congrArg (fun z => x ^ k * z * (x ^ k)⁻¹) hm
    rw [hwadd k m, ← conj_mul, hwadd k 1] at h
    exact h
  have hsk : ∀ k ≤ 7, s * w k * s⁻¹ = w (7 - k) := by
    intro k hk
    have h1 : s * x ^ k * s⁻¹ = x ^ (7 - k) := by
      rw [← conj_pow, hsx, inv_pow]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, show k + (7 - k) = 7 by omega, hx7])
    have h2 : s * w k * s⁻¹ = (s * x ^ k * s⁻¹) * (s * v * s⁻¹) * (s * x ^ k * s⁻¹)⁻¹ := by
      simp only [hw]; group
    rw [h2, h1, hsv]
  have h4 : m = 4 := by
    have h := congrArg (fun z => s * z * s⁻¹) hm
    rw [← conj_mul, hsv, hsk 1 (by norm_num), hsk m (by omega)] at h
    have h6 := hshift 6
    rw [show w (6 + 1) = v by rw [hwmod]; exact hw0, hab _ (hwL 6) _ hvL] at h6
    rw [show (7:ℕ) - 1 = 6 from rfl, h6] at h
    have := hinj _ _ h
    omega
  have h45 := hshift 4
  rw [h4] at hm h45
  rw [show w (4 + 4) = w 1 by rw [hwmod], show (4:ℕ) + 1 = 5 from rfl] at h45
  have hA : w 4 * w 1 = v := by rw [← hm, mul_assoc, hsq _ (hwL 1), mul_one]
  have h5 : w 5 = v := by
    have h := congrArg (fun z => w 4 * z) h45
    simp only [← mul_assoc, hsq _ (hwL 4), one_mul] at h
    rw [h, hA]
  exact hne 5 (by norm_num) (by norm_num) h5

/-! ### The examples of parts (c), (d) and Step 1 -/

lemma s4 : (∀ P : Sylow 3 (Perm (Fin 4)), ¬ (P : Subgroup (Perm (Fin 4))).Normal) ∧
    Nat.card (Sylow 3 (Perm (Fin 4))) = 4 ∧ Nat.card (Sylow 2 (Perm (Fin 4))) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hc : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; rfl
  have h3 : Nat.card (Perm (Fin 4)) = 3 ^ 1 * 8 := by rw [hc]; norm_num
  have h2 : Nat.card (Perm (Fin 4)) = 2 ^ 3 * 3 := by rw [hc]; norm_num
  have n3 : ∀ P : Sylow 3 (Perm (Fin 4)), ¬ (P : Subgroup (Perm (Fin 4))).Normal := by
    intro P hP
    have h1 := count_of_normal P hP
    have : Subsingleton (Sylow 3 (Perm (Fin 4))) := (Nat.card_eq_one_iff_unique.1 h1).1
    have hPc : Nat.card (P : Subgroup (Perm (Fin 4))) = 3 := by
      have h : Nat.card P = 3 ^ 1 := (syl_card h3 (by norm_num) P).1
      simpa using h
    have hmem : ∀ c : Perm (Fin 4), c ^ 3 = 1 → c ∈ P := by
      intro c hc3
      have : IsPGroup 3 (zpowers c) := by
        intro g
        refine ⟨1, ?_⟩
        obtain ⟨j, hj⟩ := mem_zpowers_iff.1 g.2
        apply Subtype.ext
        rw [pow_one, SubmonoidClass.coe_pow, ← hj, ← zpow_natCast, ← zpow_mul, mul_comm,
          zpow_mul, zpow_natCast, hc3, one_zpow]
        rfl
      obtain ⟨Q, hQ⟩ := this.exists_le_sylow
      rw [Subsingleton.elim P Q]
      exact hQ (mem_zpowers c)
    set d : Perm (Fin 4) := (swap 0 1 * swap 1 2) * (swap 0 1 * swap 1 3) with hd
    have hdP : d ∈ (P : Subgroup _) :=
      mul_mem (hmem _ (by decide)) (hmem _ (by decide))
    have ho : orderOf d = 2 := orderOf_eq_prime (by rw [hd]; decide) (by rw [hd]; decide)
    have := orderOf_dvd_natCard (⟨d, hdP⟩ : (P : Subgroup (Perm (Fin 4))))
    rw [Subgroup.orderOf_mk, ho, hPc] at this
    omega
  refine ⟨n3, ?_, ?_⟩
  · have h := syl_dvd h3 (by norm_num)
    have hne : Nat.card (Sylow 3 (Perm (Fin 4))) ≠ 1 := fun h1 => by
      obtain ⟨P⟩ : Nonempty (Sylow 3 (Perm (Fin 4))) := inferInstance
      exact n3 P (normal_of_count h1 P)
    have hle := Nat.le_of_dvd (by norm_num) h.1
    have h' := h.2
    generalize Nat.card (Sylow 3 (Perm (Fin 4))) = k at *
    interval_cases k <;> simp_all
  · have h := syl_dvd h2 (by norm_num)
    have hne : Nat.card (Sylow 2 (Perm (Fin 4))) ≠ 1 := by
      intro h1
      obtain ⟨P⟩ : Nonempty (Sylow 2 (Perm (Fin 4))) := inferInstance
      have hP := normal_of_count h1 P
      have : Subsingleton (Sylow 2 (Perm (Fin 4))) := (Nat.card_eq_one_iff_unique.1 h1).1
      have hsw : closure {σ : Perm (Fin 4) | σ.IsSwap} ≤ (P : Subgroup _) := by
        rw [closure_le]
        rintro σ ⟨a, b, hab, rfl⟩
        have : IsPGroup 2 (zpowers (swap a b)) :=
          IsPGroup.of_card (n := 1) (by
            rw [Nat.card_zpowers, pow_one]
            exact orderOf_eq_prime (by rw [pow_two]; exact swap_mul_self a b)
              (fun h => hab (Equiv.swap_eq_one_iff.1 h)))
        obtain ⟨Q, hQ⟩ := this.exists_le_sylow
        rw [Subsingleton.elim P Q]
        exact hQ (mem_zpowers _)
      rw [Perm.closure_isSwap] at hsw
      have h8 : Nat.card (P : Subgroup (Perm (Fin 4))) = 2 ^ 3 := (syl_card h2 (by norm_num) P).1
      rw [top_le_iff.1 hsw, Subgroup.card_top, hc] at h8
      omega
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).1 h.1 with h' | h'
    · exact absurd h' hne
    · exact h'

lemma prod_count {p : ℕ} [Fact p.Prime] (G H : Type) [Group G] [Group H] [Finite G] [Finite H] :
    Nat.card (Sylow p (G × H)) = Nat.card (Sylow p G) * Nat.card (Sylow p H) :=
  ((Arche.Lessons.Catalogue.Sylow.ProductOfTwoGroups.sylow_of_direct_product (p := p)).1
    (G := G) (H := H)).2.2

lemma comm_count {p : ℕ} [Fact p.Prime] (H : Type) [CommGroup H] [Finite H] :
    Nat.card (Sylow p H) = 1 := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  exact count_of_normal P inferInstance

lemma d28 : Nat.card (Sylow 2 (DihedralGroup 14 × Multiplicative (ZMod 2))) = 7 ∧
    Nat.card (Sylow 7 (DihedralGroup 14 × Multiplicative (ZMod 2))) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := Arche.Lessons.Catalogue.Sylow.DihedralGroups.sylow_of_dihedral
    (n := 14) (k := 7) (a := 1) (by norm_num) (by decide)
  rw [prod_count, prod_count, comm_count, comm_count, mul_one, mul_one]
  exact ⟨h.2.1.2.2.1, (h.1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1⟩

lemma conj_inr {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) (n : N) (g : H) :
    SemidirectProduct.right (SemidirectProduct.inl n * SemidirectProduct.inr g *
      (SemidirectProduct.inl n)⁻¹ : N ⋊[φ] H) = g ∧
    SemidirectProduct.left (SemidirectProduct.inl n * SemidirectProduct.inr g *
      (SemidirectProduct.inl n)⁻¹ : N ⋊[φ] H) = n * φ g n⁻¹ := by
  constructor <;> simp

/-- multiplication by a unit of the field of 8 elements on its additive group -/
noncomputable def aglAct : (GaloisField 2 3)ˣ →* MulAut (Multiplicative (GaloisField 2 3)) :=
  (MulAutMultiplicative (GaloisField 2 3)).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut (GaloisField 2 3)ˣ (GaloisField 2 3))

/-- `AGL1(8)`: the maps `x ↦ u x + b` of the field of 8 elements -/
abbrev AGL8 := Multiplicative (GaloisField 2 3) ⋊[aglAct] (GaloisField 2 3)ˣ

instance : Finite AGL8 := Finite.of_equiv _ SemidirectProduct.equivProd.symm

lemma agl : Nat.card AGL8 = 56 ∧ Nat.card (Sylow 7 AGL8) = 8 ∧ Nat.card (Sylow 2 AGL8) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let F := GaloisField 2 3
  have hF : Nat.card F = 8 := by rw [GaloisField.card 2 3 (by norm_num)]; norm_num
  let α : Fˣ →* MulAut (Multiplicative F) := aglAct
  let A := Multiplicative F ⋊[α] Fˣ
  have : Finite A := inferInstanceAs (Finite AGL8)
  have hU : Nat.card Fˣ = 7 := by rw [Nat.card_units, hF]
  have hM : Nat.card (Multiplicative F) = 8 := hF
  have hA : Nat.card A = 56 := by rw [SemidirectProduct.card, hM, hU]
  have h2 : Nat.card A = 2 ^ 3 * 7 := by rw [hA]; norm_num
  have h7 : Nat.card A = 7 ^ 1 * 8 := by rw [hA]; norm_num
  have n2 : Nat.card (Sylow 2 A) = 1 := by
    set T : Subgroup A := (SemidirectProduct.inl : Multiplicative F →* A).range with hT
    have hTc : Nat.card T = 2 ^ 3 := by
      rw [hT, ← Nat.card_congr (MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := α))).toEquiv, hM]
      norm_num
    have hTn : T.Normal := by
      rw [hT, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
    obtain ⟨S, hS⟩ := (IsPGroup.of_card hTc).exists_le_sylow
    have hSc : Nat.card (S : Subgroup A) = 2 ^ 3 := (syl_card h2 (by norm_num) S).1
    have : T = (S : Subgroup A) := Subgroup.eq_of_le_of_card_ge hS (by rw [hTc, hSc])
    exact count_of_normal S (this ▸ hTn)
  have n7 : Nat.card (Sylow 7 A) ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ : ∃ g : Fˣ, g ≠ 1 := by
      by_contra h
      push Not at h
      have : Subsingleton Fˣ := ⟨fun a b => by rw [h a, h b]⟩
      rw [Nat.card_of_subsingleton (1 : Fˣ)] at hU
      omega
    set R : Subgroup A := (SemidirectProduct.inr : Fˣ →* A).range with hR
    have hRc : Nat.card R = 7 := by
      rw [hR, ← Nat.card_congr (MonoidHom.ofInjective (SemidirectProduct.inr_injective (φ := α))).toEquiv, hU]
    obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (p := 7) (n := 1) (by simpa using hRc)).exists_le_sylow
    have hQc : Nat.card (Q : Subgroup A) = 7 ^ 1 := (syl_card h7 (by norm_num) Q).1
    have hRQ : R = (Q : Subgroup A) := Subgroup.eq_of_le_of_card_ge hQ (by rw [hQc, hRc]; norm_num)
    have hRn : R.Normal := hRQ ▸ normal_of_count h1 Q
    let y : A := SemidirectProduct.inl (Multiplicative.ofAdd (1 : F))
    have h := hRn.conj_mem (SemidirectProduct.inr g) ⟨g, rfl⟩ y
    obtain ⟨u, hu⟩ := h
    have hr : SemidirectProduct.right (SemidirectProduct.inr g : A) = g := SemidirectProduct.right_inr g
    have hright : SemidirectProduct.right (y * SemidirectProduct.inr g * y⁻¹) = g := (conj_inr α _ g).1
    have hleft : SemidirectProduct.left (y * SemidirectProduct.inr g * y⁻¹) = 1 := by
      rw [← hu]; exact SemidirectProduct.left_inr _
    have hform : SemidirectProduct.left (y * SemidirectProduct.inr g * y⁻¹) =
        Multiplicative.ofAdd (1 : F) * α g (Multiplicative.ofAdd (1 : F))⁻¹ := (conj_inr α _ g).2
    have h1' : (1 : F) + (g : F) * (-1) = 0 := by
      have := hform.symm.trans hleft
      exact congrArg Multiplicative.toAdd this
    apply hg
    apply Units.ext
    rw [Units.val_one]
    linear_combination -h1'
  show Nat.card A = 56 ∧ Nat.card (Sylow 7 A) = 8 ∧ Nat.card (Sylow 2 A) = 1
  refine ⟨hA, ?_, n2⟩
  have h := syl_dvd h7 (by norm_num)
  have hle := Nat.le_of_dvd (by norm_num) h.1
  have h' := h.2
  generalize Nat.card (Sylow 7 A) = k at *
  interval_cases k <;> simp_all

/-- x.grp.sylow.counting-elements.15.solution -/
theorem ce15 :
    (∀ (p q a : ℕ), p.Prime → q.Prime → p ≠ q → 1 ≤ a →
      0 < orderOf (p : ZMod q) ∧ (∀ j, p ^ j % q = 1 ↔ orderOf (p : ZMod q) ∣ j) ∧
      ∀ (G : Type*) [Group G] [Finite G], Nat.card G = p ^ a * q →
        (∃ j ≤ a, orderOf (p : ZMod q) ∣ j ∧ Nat.card (Sylow q G) = p ^ j) ∧
        (a ≤ orderOf (p : ZMod q) →
          (∀ S : Sylow p G, (S : Subgroup G).Normal) ∨ (∀ Q : Sylow q G, (Q : Subgroup G).Normal))) ∧
    (Nat.card (Perm (Fin 4)) = 24 ∧ Nat.card (Sylow 3 (Perm (Fin 4))) = 4 ∧
      Nat.card (Sylow 2 (Perm (Fin 4))) = 3) ∧
    (Nat.card (Perm (Fin 4) × Multiplicative (ZMod 2)) = 48 ∧
      Nat.card (Sylow 3 (Perm (Fin 4) × Multiplicative (ZMod 2))) = 4 ∧
      Nat.card (Sylow 2 (Perm (Fin 4) × Multiplicative (ZMod 2))) = 3) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 18 →
      Nat.card (Sylow 2 G) ∈ ({1, 3, 9} : Finset ℕ) ∧
      ∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∧
    (orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 31) = 5 ∧
      orderOf (2 : ZMod 5) = 4 ∧ orderOf (3 : ZMod 13) = 3 ∧ orderOf (3 : ZMod 2) = 1) ∧
    (Nat.card (Sylow 2 (DihedralGroup 14 × Multiplicative (ZMod 2))) = 7 ∧
      Nat.card (Sylow 7 (DihedralGroup 14 × Multiplicative (ZMod 2))) = 1) ∧
    (Nat.card AGL8 = 56 ∧
      Nat.card (Sylow 7 (AGL8 × Multiplicative (ZMod 2))) = 8 ∧
      Nat.card (Sylow 2 (AGL8 × Multiplicative (ZMod 2))) = 1) ∧
    (∀ (p q a : ℕ), p.Prime → q.Prime → p ≠ q → ∀ (G : Type*) [Group G] [Finite G],
      Nat.card G = p ^ a * q →
      (¬ ∀ S : Sylow p G, (S : Subgroup G).Normal) →
      (¬ ∀ Q : Sylow q G, (Q : Subgroup G).Normal) →
      Nat.card (Sylow p G) = q ∧
      (MulAction.toPermHom G (Sylow p G)).ker = (⨅ S : Sylow p G, (S : Subgroup G)) ∧
      (∃ i, 1 ≤ i ∧ Nat.card (MulAction.toPermHom G (Sylow p G)).range = q * p ^ i) ∧
      (∀ x y : Sylow p G, ∃ h : (MulAction.toPermHom G (Sylow p G)).range,
        (h : Perm (Sylow p G)) x = y) ∧
      ∀ W : Subgroup (MulAction.toPermHom G (Sylow p G)).range, W.Normal → IsPGroup p W → W = ⊥) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 112 →
      (∀ S : Sylow 2 G, (S : Subgroup G).Normal) ∨ (∀ Q : Sylow 7 G, (Q : Subgroup G).Normal)) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hs4 : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨?_, ⟨hs4, s4.2⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, d28, ?_, ?_, ?_⟩
  · intro p q a hp hq hpq ha
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have hmod : ∀ j, p ^ j % q = 1 ↔ orderOf (p : ZMod q) ∣ j := by
      intro j
      rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q),
        ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq.one_lt]
    refine ⟨?_, hmod, fun G _ _ hG => ⟨ce15_a hpq G hG, fun hd => ce15_b hpq ha hd G hG⟩⟩
    apply orderOf_pos_iff.2
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨q - 1, by have := hq.two_le; omega, ?_⟩
    apply ZMod.pow_card_sub_one_eq_one
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  · rw [Nat.card_prod, hs4]; simp
  · rw [prod_count, comm_count, mul_one, s4.2.1]
  · rw [prod_count, comm_count, mul_one, s4.2.2]
  · intro G _ _ hG
    have h2 : Nat.card G = 2 ^ 1 * 9 := by rw [hG]; norm_num
    have h3 : Nat.card G = 3 ^ 2 * 2 := by rw [hG]; norm_num
    constructor
    · have h := (syl_dvd h2 (by norm_num)).1
      have : Nat.card (Sylow 2 G) ∈ Nat.divisors 9 := Nat.mem_divisors.2 ⟨h, by norm_num⟩
      exact (show Nat.divisors 9 = {1, 3, 9} by decide) ▸ this
    · have h := syl_dvd h3 (by norm_num)
      refine normal_of_count ?_
      rcases (Nat.dvd_prime Nat.prime_two).1 h.1 with h' | h'
      · exact h'
      · have := h.2; rw [h'] at this; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact orderOf_eq_prime (by decide) (by decide)
    · exact orderOf_eq_prime (by decide) (by decide)
    · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by decide) (by decide)
    · exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, fun m hm h0 => by interval_cases m <;> decide⟩
    · exact orderOf_eq_prime (by decide) (by decide)
    · rw [orderOf_eq_one_iff]; decide
  · obtain ⟨hA, h7, h2⟩ := agl
    refine ⟨hA, ?_, ?_⟩
    · rw [prod_count, comm_count, mul_one, h7]
    · rw [prod_count, comm_count, mul_one, h2]
  · intro p q a hp hq hpq G _ _ hG hP hQ
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := core_action hpq G hG hP hQ
    exact ⟨h1, core_eq (q := q) (a := a) G h2 h5, h3, h4, h5⟩
  · intro G _ _ hG
    by_contra h
    push Not at h
    exact no_112 G hG (fun h' => by obtain ⟨S, hS⟩ := h.1; exact hS (h' S))
      (fun h' => by obtain ⟨S, hS⟩ := h.2; exact hS (h' S))

/-! ## counting-elements.16 -/

/-- x.grp.sylow.counting-elements.16.solution -/
theorem ce16 (G : Type*) [Group G] (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hG : Nat.card G = p * q * r) :
    (∃! H : Subgroup G, Nat.card H = q * r) ∧
    ∃ N₁ N₂ : Subgroup G, N₁.Normal ∧ N₂.Normal ∧ ⊥ < N₁ ∧ N₁ < N₂ ∧ N₂ < ⊤ ∧
      (Nat.card N₁).Prime ∧ (N₁.relIndex N₂).Prime ∧ N₂.index.Prime := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hG0 : 0 < p * q * r := by
    have := hp.pos; have := hq.pos; have := hr.pos; positivity
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h := Arche.Lessons.Catalogue.Sylow.OrderPQR.byComplement (G := G) hp hq hr hpq hqr hG
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) r (by rw [hG]; exact dvd_mul_left _ _)
  set R := zpowers y with hR
  have hRc : Nat.card R = r := by rw [hR, Nat.card_zpowers, hy]
  have hRn : R.Normal := h.2.1 R hRc
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  obtain ⟨N, hNset, hNn, hNc⟩ := h.2.2.1 Q R hRc
  have hmin : (p * q * r).minFac = p := by
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le ⟨q * r, by ring⟩) ?_
    have hm := Nat.minFac_prime (show p * q * r ≠ 1 by
      intro h1
      exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_right h1)))
    have hd := Nat.minFac_dvd (p * q * r)
    rcases (Nat.Prime.dvd_mul hm).1 hd with h | h
    · rcases (Nat.Prime.dvd_mul hm).1 h with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hm hp).1 h).ge
      · have := (Nat.prime_dvd_prime_iff_eq hm hq).1 h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hm hr).1 h; omega
  have huniq : ∀ H : Subgroup G, Nat.card H = q * r → H = N := by
    intro H hH
    have hidx : H.index = p := by
      have h1 := H.card_mul_index
      rw [hH, hG] at h1
      refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos) (h1.trans ?_)
      ring
    have hHn : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hidx, hG, hmin])
    have hin : ∀ g : G, (orderOf g).Coprime p → g ∈ H := by
      intro g hg
      have h1 : orderOf (QuotientGroup.mk' H g) ∣ orderOf g := orderOf_map_dvd _ _
      have h2 : orderOf (QuotientGroup.mk' H g) ∣ p := by
        have := orderOf_dvd_natCard (QuotientGroup.mk' H g)
        rwa [← Subgroup.index_eq_card, hidx] at this
      have h3 : orderOf (QuotientGroup.mk' H g) = 1 := Nat.eq_one_of_dvd_coprimes hg h1 h2
      rw [orderOf_eq_one_iff] at h3
      exact (QuotientGroup.eq_one_iff g).1 h3
    have hco : ∀ s : ℕ, s.Prime → p < s → s.Coprime p := fun s hs hps =>
      (Nat.coprime_primes hs hp).2 (by omega)
    symm
    refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [hH, hNc])
    intro g hg
    rw [← SetLike.mem_coe, hNset] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hg
    refine H.mul_mem (hin a ?_) (hin b ?_)
    · have hndvd : ¬ q ∣ p * r := fun hd => by
        rcases (Nat.Prime.dvd_mul hq).1 hd with hd | hd
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq hr).1 hd; omega
      have hQc : Nat.card (Q : Subgroup G) = q := by
        have h : Nat.card Q = q ^ 1 := (syl_card (a := 1) (m := p * r) (by rw [hG]; ring) hndvd Q).1
        simpa using h
      have := orderOf_dvd_natCard (⟨a, ha⟩ : (Q : Subgroup G))
      rw [Subgroup.orderOf_mk, hQc] at this
      exact Nat.Coprime.coprime_dvd_left this (hco q hq hpq)
    · have := orderOf_dvd_natCard (⟨b, hb⟩ : R)
      rw [Subgroup.orderOf_mk, hRc] at this
      exact Nat.Coprime.coprime_dvd_left this (hco r hr (hpq.trans hqr))
  refine ⟨⟨N, hNc, huniq⟩, R, N, hRn, hNn, ?_⟩
  have hRN : R ≤ N := by
    intro b hb
    rw [← SetLike.mem_coe, hNset]
    exact ⟨1, one_mem _, b, hb, one_mul b⟩
  have hrel : R.relIndex N = q := by
    have h1 := Subgroup.relIndex_mul_relIndex ⊥ R N bot_le hRN
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hRc, hNc] at h1
    exact Nat.eq_of_mul_eq_mul_left hr.pos (h1.trans (mul_comm _ _))
  have hidxN : N.index = p := by
    have h1 := N.card_mul_index
    rw [hNc, hG] at h1
    refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos) (h1.trans ?_)
    ring
  refine ⟨?_, ?_, ?_, hRc ▸ hr, hrel ▸ hq, hidxN ▸ hp⟩
  · rw [bot_lt_iff_ne_bot]
    intro h
    rw [h] at hRc
    simp at hRc
    exact hr.one_lt.ne hRc
  · refine lt_of_le_of_ne hRN (fun h => ?_)
    rw [h, hNc] at hRc
    have := hq.one_lt
    have := Nat.eq_of_mul_eq_mul_right hr.pos (hRc.trans (one_mul r).symm)
    omega
  · rw [lt_top_iff_ne_top]
    intro h
    rw [h, Subgroup.index_top] at hidxN
    exact hp.one_lt.ne hidxN

/-! ## counting-elements.17 -/

/-- x.grp.sylow.counting-elements.17.solution -/
theorem ce17 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 210 →
      Nat.card (Sylow 7 G) ∈ ({1, 15} : Finset ℕ) ∧
      Nat.card (Sylow 5 G) ∈ ({1, 6, 21} : Finset ℕ) ∧
      Nat.card (Sylow 3 G) ∈ ({1, 7, 10, 70} : Finset ℕ) ∧
      Nat.card (Sylow 2 G) ∈ ({1, 3, 5, 7, 15, 21, 35, 105} : Finset ℕ)) ∧
    (15 * 6 + 6 * 4 + 7 * 2 + 3 * 1 = 131 ∧ 131 + 1 < 210 ∧ 15 % 7 = 1) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 210 → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 7) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨?_, by norm_num, ?_⟩
  · intro G _ _ hG
    have key : ∀ (p m : ℕ) [Fact p.Prime], Nat.card G = p ^ 1 * m → ¬ p ∣ m →
        Nat.card (Sylow p G) ∈ m.divisors.filter (fun d => d % p = 1) := by
      intro p m _ h hm
      have := syl_dvd h hm
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨this.1, by rintro rfl; exact hm (dvd_zero p)⟩, this.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := key 7 30 (by rw [hG]; norm_num) (by norm_num)
      rwa [show (Nat.divisors 30).filter (fun d => d % 7 = 1) = {1, 15} by decide] at h
    · have h := key 5 42 (by rw [hG]; norm_num) (by norm_num)
      rwa [show (Nat.divisors 42).filter (fun d => d % 5 = 1) = {1, 6, 21} by decide] at h
    · have h := key 3 70 (by rw [hG]; norm_num) (by norm_num)
      rwa [show (Nat.divisors 70).filter (fun d => d % 3 = 1) = {1, 7, 10, 70} by decide] at h
    · have h := key 2 105 (by rw [hG]; norm_num) (by norm_num)
      rwa [show (Nat.divisors 105).filter (fun d => d % 2 = 1) = {1, 3, 5, 7, 15, 21, 35, 105}
        by decide] at h
  · intro G _ hG
    classical
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype G := Fintype.ofFinite _
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; norm_num)
    set φ := MulAction.toPermHom G G with hφ
    let σ : G →* ℤˣ := (Perm.sign (α := G)).comp φ
    have hsign : σ t = -1 := by
      have hpow : φ t ^ 2 = 1 := by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
      have ht1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
      have hfix : ∀ a, φ t a ≠ a := by
        intro a h
        have h' : t * a = a := h
        exact ht1 (mul_eq_right.1 h')
      have hne : φ t ≠ 1 := fun h => hfix 1 (by rw [h]; rfl)
      have hord : orderOf (φ t) = 2 := orderOf_eq_prime hpow hne
      have hsupp : (φ t).supportFinset = Finset.univ := by
        ext a; simp [Perm.mem_supportFinset_iff, hfix a]
      obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (σ := φ t) (by rw [hord]; norm_num)
      rw [hord] at hn
      have hsum := (φ t).sum_cycleType
      rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, hG, hn] at hsum
      rw [Multiset.sum_replicate, smul_eq_mul] at hsum
      have hn' : n + 1 = 105 := by omega
      show Perm.sign (φ t) = -1
      rw [Perm.sign_of_cycleType, hn, hn', Multiset.sum_replicate, Multiset.card_replicate]
      decide
    have hσ : Function.Surjective σ := by
      intro u
      rcases Int.units_eq_one_or u with h | h
      · exact ⟨1, by rw [map_one, h]⟩
      · exact ⟨t, by rw [hsign, h]⟩
    set H := σ.ker with hH
    have hHc : Nat.card H = 3 * 5 * 7 := by
      have h1 := H.card_mul_index
      rw [hH, Subgroup.index_ker, MonoidHom.range_eq_top.2 hσ, Subgroup.card_top, ← hH, hG] at h1
      have : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
      rw [this] at h1
      omega
    have hHn : H.Normal := by rw [hH]; infer_instance
    have h := Arche.Lessons.Catalogue.Sylow.OrderPQR.byComplement (G := H) (p := 3) (q := 5) (r := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hHc
    obtain ⟨S⟩ : Nonempty (Sylow 7 H) := inferInstance
    have hS : Nat.card (S : Subgroup H) = 7 := by
      have h' : Nat.card S = 7 ^ 1 :=
        (syl_card (a := 1) (m := 15) (by rw [hHc]; norm_num) (by norm_num) S).1
      simpa using h'
    have hSn : (S : Subgroup H).Normal := h.2.1 _ hS
    have : (S : Subgroup H).Characteristic := S.characteristic_of_normal hSn
    refine ⟨(S : Subgroup H).map H.subtype, inferInstance, ?_⟩
    rw [Subgroup.card_map_of_injective H.subtype_injective, hS]

/-! ## counting-elements.18 -/

/-- x.grp.sylow.counting-elements.18.solution -/
theorem ce18 (G : Type*) [Group G] (hG : Nat.card G = 12) (h3 : Nat.card (Sylow 2 G) = 3) :
    {x : G | ∃ k, orderOf x = 2 ^ k}.ncard = 8 ∧
    (∃ K : Subgroup G, Nat.card K = 2 ∧ K.Normal ∧ K ≤ center G ∧
      ∀ S T : Sylow 2 G, S ≠ T → (S : Subgroup G) ⊓ (T : Subgroup G) = K) ∧
    (∀ x : G, (¬ ∃ k, orderOf x = 2 ^ k) → orderOf x = 3 ∨ orderOf x = 6) ∧
    {x : G | orderOf x = 3}.ncard = 2 ∧ {x : G | orderOf x = 6}.ncard = 2 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h2 : Nat.card G = 2 ^ 2 * 3 := by rw [hG]; norm_num
  have h3' : Nat.card G = 3 ^ 1 * 4 := by rw [hG]; norm_num
  have hSc : ∀ S : Sylow 2 G, Nat.card (S : Subgroup G) = 4 := fun S =>
    (syl_card h2 (by norm_num) S).1
  set φ := MulAction.toPermHom G (Sylow 2 G) with hφ
  set K := φ.ker with hK
  have hKS : ∀ S : Sylow 2 G, K ≤ (S : Subgroup G) := by
    intro S g hg
    have hS : g • S = S := by
      have := DFunLike.congr_fun (show φ g = 1 from hg) S
      simpa [hφ] using this
    have hnorm : normalizer ((S : Subgroup G) : Set G) = (S : Subgroup G) := by
      symm
      refine Subgroup.eq_of_le_of_card_ge le_normalizer ?_
      have h1 := (normalizer ((S : Subgroup G) : Set G)).card_mul_index
      have h4 : (normalizer ((S : Subgroup G) : Set G)).index = 3 :=
        S.card_eq_index_normalizer.symm.trans h3
      rw [h4, hG] at h1
      rw [hSc S]; omega
    rw [← hnorm]
    exact Sylow.smul_eq_iff_mem_normalizer.1 hS
  have hK2 : 2 ≤ Nat.card K := by
    have h1 := K.card_mul_index
    rw [hK, Subgroup.index_ker, ← hK, hG] at h1
    have h4 : Nat.card φ.range ≤ 6 := by
      have := Subgroup.card_le_card_group φ.range
      rw [Nat.card_perm, h3] at this
      exact this
    by_contra h
    have : Nat.card K * Nat.card φ.range ≤ 1 * 6 := Nat.mul_le_mul (by omega) h4
    omega
  have hint : ∀ S T : Sylow 2 G, S ≠ T → (S : Subgroup G) ⊓ (T : Subgroup G) = K := by
    intro S T hST
    symm
    refine Subgroup.eq_of_le_of_card_ge (le_inf (hKS S) (hKS T)) ?_
    have hd := Subgroup.card_dvd_of_le (inf_le_left : (S : Subgroup G) ⊓ T ≤ S)
    rw [hSc S] at hd
    have hne : Nat.card ((S : Subgroup G) ⊓ (T : Subgroup G) : Subgroup G) ≠ 4 := by
      intro h
      have h1 : (S : Subgroup G) ⊓ T = S :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hSc S])
      have h4 : (S : Subgroup G) ≤ T := by rw [← h1]; exact inf_le_right
      have : (S : Subgroup G) = T := Subgroup.eq_of_le_of_card_ge h4 (by rw [hSc S, hSc T])
      exact hST (Sylow.ext this)
    have hle := Nat.le_of_dvd (by norm_num) hd
    refine le_trans ?_ hK2
    generalize Nat.card ((S : Subgroup G) ⊓ (T : Subgroup G) : Subgroup G) = k at *
    interval_cases k <;> omega
  have : Fintype (Sylow 2 G) := Fintype.ofFinite _
  have hcX : Fintype.card (Sylow 2 G) = 3 := by rw [← Nat.card_eq_fintype_card, h3]
  have hKc : Nat.card K = 2 := by
    obtain ⟨S, T, hST⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card (Sylow 2 G) by omega)
    have hd := Subgroup.card_dvd_of_le (hKS S)
    rw [hSc S] at hd
    have hne : Nat.card K ≠ 4 := by
      intro h
      have e : ∀ U : Sylow 2 G, K = U := fun U =>
        Subgroup.eq_of_le_of_card_ge (hKS U) (by rw [h, hSc U])
      exact hST (Sylow.ext ((e S).symm.trans (e T)))
    have hle := Nat.le_of_dvd (by norm_num) hd
    generalize Nat.card K = k at *
    interval_cases k <;> omega
  have hKn : K.Normal := by rw [hK]; infer_instance
  have hcent : K ≤ center G := by
    intro z hz
    rw [mem_center_iff]
    intro g
    by_cases hz1 : z = 1
    · rw [hz1, mul_one, one_mul]
    have : Fintype K := Fintype.ofFinite _
    have h1 : Fintype.card {w : K // w ≠ 1} = 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hKc]
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.1 h1
    have hc : g * z * g⁻¹ ∈ K := hKn.conj_mem z hz g
    have e1 := hu ⟨⟨z, hz⟩, fun h => hz1 (congrArg Subtype.val h)⟩
    have e2 := hu ⟨⟨_, hc⟩, fun h => hz1 (by
      have h' : g * z * g⁻¹ = 1 := congrArg Subtype.val h
      exact conj_eq_one_iff.1 h')⟩
    have := congrArg (fun w => (w.1 : G)) (e2.trans e1.symm)
    exact mul_inv_eq_iff_eq_mul.1 this
  have hset : {x : G | ∃ k, orderOf x = 2 ^ k} =
      (K : Set G) ∪ ⋃ S ∈ (Finset.univ : Finset (Sylow 2 G)), ((S : Set G) \ K) := by
    ext x
    constructor
    · rintro ⟨k, hk⟩
      have : IsPGroup 2 (zpowers x) := IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
      obtain ⟨S, hS⟩ := this.exists_le_sylow
      by_cases h : x ∈ K
      · exact Or.inl h
      · refine Or.inr ?_
        simp only [Set.mem_iUnion]
        exact ⟨S, Finset.mem_univ _, hS (mem_zpowers x), h⟩
    · intro h
      obtain ⟨S, hxS⟩ : ∃ S : Sylow 2 G, x ∈ (S : Subgroup G) := by
        rcases h with h | h
        · obtain ⟨S⟩ : Nonempty (Sylow 2 G) := inferInstance
          exact ⟨S, hKS S h⟩
        · simp only [Set.mem_iUnion] at h
          obtain ⟨S, _, hS⟩ := h
          exact ⟨S, hS.1⟩
      have hd := orderOf_dvd_natCard (⟨x, hxS⟩ : (S : Subgroup G))
      rw [Subgroup.orderOf_mk, hSc S, show (4:ℕ) = 2 ^ 2 by norm_num] at hd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      exact ⟨k, hk⟩
  have h8 : {x : G | ∃ k, orderOf x = 2 ^ k}.ncard = 8 := by
    have hdiff : ∀ S : Sylow 2 G, ((S : Set G) \ K).ncard = 2 := by
      intro S
      rw [Set.ncard_sdiff (show (K : Set G) ⊆ (S : Set G) from hKS S)]
      have a : (S : Set G).ncard = 4 := by
        rw [← Nat.card_coe_set_eq]; exact hSc S
      have b : (K : Set G).ncard = 2 := by
        rw [← Nat.card_coe_set_eq]; exact hKc
      omega
    rw [hset, Set.ncard_union_eq, ← Nat.card_coe_set_eq (K : Set G)]
    · have hU : (⋃ S ∈ (Finset.univ : Finset (Sylow 2 G)), ((S : Set G) \ K)).ncard = 6 := by
        have e : (⋃ S ∈ (Finset.univ : Finset (Sylow 2 G)), ((S : Set G) \ K)) =
            ((Finset.univ : Finset (Sylow 2 G)).biUnion (fun S => ((S : Set G) \ K).toFinite.toFinset) : Set G) := by
          ext x; simp
        rw [e, Set.ncard_coe_finset, Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun S _ => ((Set.ncard_eq_toFinset_card _ _).symm.trans (hdiff S))),
            Finset.sum_const, Finset.card_univ, hcX, smul_eq_mul]
        intro S _ T _ hST
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        rw [Set.Finite.mem_toFinset] at hx hx'
        apply hx.2
        rw [← hint S T hST]
        exact ⟨hx.1, hx'.1⟩
      rw [hU]
      have : Nat.card ((K : Set G)) = 2 := hKc
      omega
    · rw [Set.disjoint_left]
      intro x hx h
      simp only [Set.mem_iUnion] at h
      obtain ⟨S, _, hS⟩ := h
      exact hS.2 hx
  have hn3 : Nat.card (Sylow 3 G) = 1 := by
    have h := syl_dvd h3' (by norm_num)
    have hne : Nat.card (Sylow 3 G) ≠ 4 := by
      intro h4
      have h1 := full_count (p := 2) (q := 3) (a := 2) (by norm_num) (by norm_num) h2
        (by rw [h4]; norm_num)
      omega
    have hle := Nat.le_of_dvd (by norm_num) h.1
    have h' := h.2
    generalize Nat.card (Sylow 3 G) = k at *
    interval_cases k <;> simp_all
  obtain ⟨R⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hRc : Nat.card (R : Subgroup G) = 3 := by
    have h : Nat.card R = 3 ^ 1 := (syl_card h3' (by norm_num) R).1
    simpa using h
  have h12 : ∀ x : G, orderOf x ≠ 12 := by
    intro x hx
    have htop : zpowers x = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx, hG])
    have hcomm : ∀ a b : G, a * b = b * a := by
      intro a b
      have ha : a ∈ zpowers x := by rw [htop]; trivial
      have hb : b ∈ zpowers x := by rw [htop]; trivial
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ha
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hb
      rw [← zpow_add, ← zpow_add, add_comm]
    obtain ⟨S⟩ : Nonempty (Sylow 2 G) := inferInstance
    have : (S : Subgroup G).Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
    have := count_of_normal S this
    omega
  have hord : ∀ x : G, (¬ ∃ k, orderOf x = 2 ^ k) → orderOf x = 3 ∨ orderOf x = 6 := by
    intro x hx
    have hd : orderOf x ∣ 12 := hG ▸ orderOf_dvd_natCard x
    have hmem : orderOf x ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact absurd ⟨0, h⟩ hx
    · exact absurd ⟨1, h⟩ hx
    · exact Or.inl h
    · exact absurd ⟨2, h⟩ hx
    · exact Or.inr h
    · exact absurd h (h12 x)
  have h33 : {x : G | orderOf x = 3}.ncard = 2 := by
    have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 hn3).1
    have : {x : G | orderOf x = 3} = (R : Set G) \ {1} := by
      ext x
      constructor
      · intro hx
        have hx' : orderOf x = 3 := hx
        have : IsPGroup 3 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx', pow_one])
        obtain ⟨S, hS⟩ := this.exists_le_sylow
        rw [Subsingleton.elim S R] at hS
        refine ⟨hS (mem_zpowers x), fun h => ?_⟩
        rw [Set.mem_singleton_iff] at h
        rw [h, orderOf_one] at hx'
        omega
      · rintro ⟨hx, hx1⟩
        have hd := orderOf_dvd_natCard (⟨x, hx⟩ : (R : Subgroup G))
        rw [Subgroup.orderOf_mk, hRc] at hd
        rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
        · exact absurd (orderOf_eq_one_iff.1 h) hx1
        · exact h
    rw [this, Set.ncard_diff_singleton_of_mem (show (1 : G) ∈ (R : Set G) from one_mem _)]
    have : (R : Set G).ncard = 3 := by rw [← Nat.card_coe_set_eq]; exact hRc
    omega
  refine ⟨h8, ⟨K, hKc, hKn, hcent, hint⟩, hord, h33, ?_⟩
  have h6 : {x : G | orderOf x = 6} = ({x : G | ∃ k, orderOf x = 2 ^ k} ∪ {x : G | orderOf x = 3})ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or]
    have hn6 : ¬ ∃ k, (6:ℕ) = 2 ^ k := by
      rintro ⟨k, hk⟩
      have h3d : (3:ℕ) ∣ 2 ^ k := hk ▸ by norm_num
      have := Nat.prime_three.dvd_of_dvd_pow h3d
      omega
    constructor
    · intro h
      rw [h]
      exact ⟨hn6, by norm_num⟩
    · rintro ⟨a, b⟩
      exact (hord x a).resolve_left b
  have hdis : Disjoint {x : G | ∃ k, orderOf x = 2 ^ k} {x : G | orderOf x = 3} := by
    rw [Set.disjoint_left]
    rintro x ⟨k, hk⟩ h
    have h' : orderOf x = 3 := h
    rw [h'] at hk
    have h3d : (3:ℕ) ∣ 2 ^ k := hk ▸ dvd_refl 3
    have := Nat.prime_three.dvd_of_dvd_pow h3d
    omega
  have hc := Set.ncard_add_ncard_compl ({x : G | ∃ k, orderOf x = 2 ^ k} ∪ {x : G | orderOf x = 3})
  rw [← h6, Set.ncard_union_eq hdis, h8, h33, hG] at hc
  omega

/-! ## existence.02 -/

/-- x.grp.sylow.existence.02.solution -/
theorem ex02 :
    let X : Finset (Finset (Perm (Fin 3))) := Finset.univ.powersetCard 2
    let orb : Finset (Perm (Fin 3)) → Finset (Finset (Perm (Fin 3))) :=
      fun A => Finset.univ.image (fun g => A.image (fun a => g * a))
    let stab : Finset (Perm (Fin 3)) → Finset (Perm (Fin 3)) :=
      fun A => Finset.univ.filter (fun g => A.image (fun a => g * a) = A)
    X.card = 15 ∧ (∀ A ∈ X, orb A ⊆ X) ∧
    (X.image orb).card = 4 ∧
    ((X.image orb).filter (fun O => O.card = 3)).card = 3 ∧
    ((X.image orb).filter (fun O => O.card = 6)).card = 1 ∧
    (∀ A ∈ X, (orb A).card = 3 → (stab A).card = 2) ∧
    (∀ A ∈ X, (orb A).card = 6 → (stab A).card = 1) ∧
    ((X.image orb).filter (fun O => Odd O.card)).card = 3 := by
  intro X orb stab
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## existence.03 -/

/-- x.grp.sylow.existence.03.solution -/
theorem ex03 :
    (∃ (P : Sylow 2 (Perm (Fin 3))) (H : Subgroup (Perm (Fin 3))),
      Nat.card (P : Subgroup (Perm (Fin 3))) = 2 ^ (Nat.card (Perm (Fin 3))).factorization 2 ∧
      IsPGroup 2 H ∧ Nat.card H = 2 ∧ H ⊓ (P : Subgroup (Perm (Fin 3))) = ⊥ ∧
      Nat.card (H ⊓ (P : Subgroup (Perm (Fin 3))) : Subgroup (Perm (Fin 3))) ≠
        2 ^ (Nat.card H).factorization 2 ∧
      ¬ H ≤ (P : Subgroup (Perm (Fin 3))) ∧
      H = (P : Subgroup (Perm (Fin 3))).map (MulAut.conj (swap 1 2)).toMonoidHom) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Subgroup G),
      Nat.card P = p ^ (Nat.card G).factorization p → ∀ H : Subgroup G,
      (∃ g : G, Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) =
        p ^ (Nat.card H).factorization p) ∧
      (IsPGroup p H → ∃ g : G, H ≤ P.map (MulAut.conj g).toMonoidHom)) := by
  constructor
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hc : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
    have h2 : Nat.card (Perm (Fin 3)) = 2 ^ 1 * 3 := by rw [hc]; norm_num
    have hf : (Nat.card (Perm (Fin 3))).factorization 2 = 1 := by
      rw [h2, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    have hz : ∀ a b : Fin 3, a ≠ b → Nat.card (zpowers (swap a b)) = 2 := by
      intro a b hab
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by rw [pow_two]; exact swap_mul_self a b)
        (fun h => hab (Equiv.swap_eq_one_iff.1 h))
    have h01 := hz 0 1 (by decide)
    have h02 := hz 0 2 (by decide)
    obtain ⟨P, hP⟩ := (IsPGroup.of_card (p := 2) (n := 1) (by rw [h01, pow_one])).exists_le_sylow
    have hPc : Nat.card (P : Subgroup (Perm (Fin 3))) = 2 := by
      have h : Nat.card P = 2 ^ 1 := (syl_card h2 (by norm_num) P).1
      simpa using h
    have hPe : zpowers (swap (0 : Fin 3) 1) = (P : Subgroup (Perm (Fin 3))) :=
      Subgroup.eq_of_le_of_card_ge hP (by rw [hPc, h01])
    set H := zpowers (swap (0 : Fin 3) 2) with hH
    have hnle : ¬ H ≤ (P : Subgroup (Perm (Fin 3))) := by
      intro h
      have h' : H = (P : Subgroup (Perm (Fin 3))) := Subgroup.eq_of_le_of_card_ge h (by rw [hPc, h02])
      have hm : swap (0 : Fin 3) 2 ∈ zpowers (swap (0 : Fin 3) 1) := by
        rw [hPe, ← h']; exact mem_zpowers _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hm
      have : (swap (0 : Fin 3) 1 ^ k) 2 = 2 :=
        Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) k
      rw [hk] at this
      exact absurd this (by decide)
    have hinf : H ⊓ (P : Subgroup (Perm (Fin 3))) = ⊥ := by
      apply Subgroup.eq_bot_of_card_eq
      have hd := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ (P : Subgroup (Perm (Fin 3))) ≤ H)
      rw [h02] at hd
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · exact h
      · have h' : H ⊓ (P : Subgroup (Perm (Fin 3))) = H :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, h02])
        exact absurd (h' ▸ inf_le_right) hnle
    have hHf : (Nat.card H).factorization 2 = 1 := by
      rw [h02, Nat.prime_two.factorization_self]
    refine ⟨P, H, ?_, IsPGroup.of_card (n := 1) (by rw [h02, pow_one]), h02, hinf, ?_, hnle, ?_⟩
    · rw [hf, hPc, pow_one]
    · rw [hinf, hHf]; simp
    · rw [← hPe, MonoidHom.map_zpowers, hH]
      congr 1
      decide
  · intro G _ _ p _ P hP H
    have hpp : p.Prime := Fact.out
    have h := (Arche.Lessons.Catalogue.Sylow.DescentToSubgroup.sylow_descends_to_subgroup.1
      (G := G) (p := p) (Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p).symm
      (Nat.not_dvd_ordCompl hpp Nat.card_pos.ne') P hP H)
    refine ⟨?_, h.2⟩
    obtain ⟨g, hg, -⟩ := h.1 (Nat.ordProj_mul_ordCompl_eq_self (Nat.card H) p).symm
      (Nat.not_dvd_ordCompl hpp Nat.card_pos.ne')
    exact ⟨g, hg⟩

/-! ## existence.05 -/

/-- x.grp.sylow.existence.05.solution -/
theorem ex05 (p n m : ℕ) [Fact p.Prime] :
    ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n * m)).coeff (p ^ n) =
      ((p ^ n * m).choose (p ^ n) : ZMod p) ∧
    ((1 + Polynomial.X ^ (p ^ n) : Polynomial (ZMod p)) ^ m).coeff (p ^ n) = (m : ZMod p) ∧
    (p ^ n * m).choose (p ^ n) ≡ m [MOD p] := by
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ n := pow_pos hp.pos n
  have h1 : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n * m)).coeff (p ^ n) =
      ((p ^ n * m).choose (p ^ n) : ZMod p) := Polynomial.coeff_one_add_X_pow _ _ _
  have h2 : ((1 + Polynomial.X ^ (p ^ n) : Polynomial (ZMod p)) ^ m).coeff (p ^ n) = (m : ZMod p) := by
    have : (1 + Polynomial.X ^ (p ^ n) : Polynomial (ZMod p)) ^ m =
        Polynomial.expand (ZMod p) (p ^ n) ((1 + Polynomial.X) ^ m) := by
      simp
    rw [this]
    have h := Polynomial.coeff_expand_mul hq ((1 + Polynomial.X : Polynomial (ZMod p)) ^ m) 1
    rw [one_mul] at h
    rw [h, Polynomial.coeff_one_add_X_pow, Nat.choose_one_right]
  refine ⟨h1, h2, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← h1, ← h2, pow_mul, add_pow_char_pow, one_pow]

/-! ## existence.07 -/

/-- x.grp.sylow.existence.07.solution -/
theorem ex07 :
    -- Step (3) fails: in S_3 the subgroup generated by (12) is not normal and the product of
    -- cosets depends on the representatives.
    (let t : Perm (Fin 3) := swap 0 1
     let a : Perm (Fin 3) := swap 0 2
     let c : Perm (Fin 3) := swap 0 2 * swap 0 1
     ¬ (zpowers t).Normal ∧ orderOf t = 2 ∧
     (∀ y : Perm (Fin 3), a⁻¹ * y ∈ zpowers t ↔ y = a ∨ y = c) ∧
     a * a = 1 ∧ a * a ∈ zpowers t ∧ c * a = swap 1 2 ∧ c * a ∉ zpowers t) ∧
    -- The other steps are sound: (2), (5) and (6) once the subgroup is normal.
    (∀ (G : Type*) [Group G] [Finite G] (p n m : ℕ), p.Prime → 1 ≤ n → Nat.card G = p ^ n * m →
      (∃ x : G, orderOf x = p) ∧
      ∀ (X : Subgroup G) [X.Normal], Nat.card X = p →
        Nat.card (G ⧸ X) = p ^ (n - 1) * m ∧
        ∀ Q' : Subgroup (G ⧸ X), Nat.card Q' = p ^ (n - 1) →
          ∃ Q : Subgroup G, X ≤ Q ∧ Q.map (QuotientGroup.mk' X) = Q' ∧ Nat.card Q = p ^ n) ∧
    -- The theorem itself is true.
    (∀ (G : Type*) [Group G] [Finite G] (p n m : ℕ), p.Prime → Nat.card G = p ^ n * m →
      ∃ P : Subgroup G, Nat.card P = p ^ n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a c
    have hot : orderOf t = 2 := orderOf_eq_prime (by decide) (by decide)
    have hmem : ∀ y : Perm (Fin 3), y ∈ zpowers t ↔ y = 1 ∨ y = t := by
      intro y
      rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, hot]
      simp [Finset.range_add_one, or_comm, eq_comm]
    refine ⟨?_, hot, ?_, by decide, ?_, by decide, ?_⟩
    · intro h
      have := h.conj_mem t (mem_zpowers t) a
      rw [hmem] at this
      revert this
      decide
    · intro y
      rw [hmem]
      revert y
      decide
    · rw [hmem]; decide
    · rw [hmem]; decide
  · intro G _ _ p n m hp hn hG
    have : Fact p.Prime := ⟨hp⟩
    have hpow : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
    refine ⟨exists_prime_orderOf_dvd_card' p (hG ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m), ?_⟩
    intro X _ hX
    constructor
    · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup X
      rw [hG, hX, hpow] at h
      refine Nat.eq_of_mul_eq_mul_right hp.pos (h.symm.trans ?_)
      ring
    · intro Q' hQ'
      refine ⟨Q'.comap (QuotientGroup.mk' X), ?_, ?_, ?_⟩
      · intro x hx
        rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
        exact one_mem _
      · exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective X) Q'
      · have h1 := (Q'.comap (QuotientGroup.mk' X)).card_mul_index
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective X), hG, hpow] at h1
        have h2 := Q'.card_mul_index
        rw [hQ', ← Subgroup.index_eq_card] at h2
        have h3 := X.card_mul_index
        rw [hX, hG, hpow] at h3
        have hi : 0 < Q'.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        refine Nat.eq_of_mul_eq_mul_right hi (h1.trans ?_)
        rw [hpow]
        have h4 : X.index = p ^ (n - 1) * Q'.index := h2.symm
        rw [h4] at h3
        rw [← h3]; ring
  · intro G _ _ p n m hp hG
    have : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p (hG ▸ dvd_mul_right _ _)

/-! ## existence.08 -/

/-- x.grp.sylow.existence.08.solution -/
theorem ex08 (G : Type*) [Group G] [Finite G] (p n m : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (hm : ¬ p ∣ m) (hG : Nat.card G = p ^ n * m) (x : G) (hx : x ∉ center G)
    (hi : ¬ p ∣ (centralizer ({x} : Set G)).index) :
    p ^ n ∣ Nat.card (centralizer ({x} : Set G)) ∧
    ¬ p ^ (n + 1) ∣ Nat.card (centralizer ({x} : Set G)) ∧
    2 ≤ (centralizer ({x} : Set G)).index ∧
    2 * Nat.card (centralizer ({x} : Set G)) ≤ Nat.card G ∧
    Nat.card (centralizer ({x} : Set G)) < Nat.card G ∧
    ((∃ Q : Subgroup (centralizer ({x} : Set G)), Nat.card Q = p ^ n) →
      ∃ P : Subgroup G, Nat.card P = p ^ n) := by
  set C := centralizer ({x} : Set G) with hC
  have h := C.card_mul_index
  have h1 : p ^ n ∣ Nat.card C := by
    have : p ^ n ∣ Nat.card C * C.index := by rw [h, hG]; exact dvd_mul_right _ _
    exact (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 hi)).dvd_of_dvd_mul_right this
  have h2 : 2 ≤ C.index := by
    have h0 : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1' : C.index ≠ 1 := by
      intro h
      rw [Subgroup.index_eq_one] at h
      apply hx
      rw [mem_center_iff]
      intro g
      have : g ∈ C := by rw [h]; trivial
      rw [hC, mem_centralizer_singleton_iff] at this
      exact this
    omega
  have h3 : 2 * Nat.card C ≤ Nat.card G := by
    rw [← h, mul_comm]; exact Nat.mul_le_mul_left _ h2
  have hpos : 0 < Nat.card C := Nat.card_pos
  refine ⟨h1, ?_, h2, h3, by omega, ?_⟩
  · intro hd
    have : p ^ (n + 1) ∣ p ^ n * m := hG ▸ hd.trans C.card_subgroup_dvd_card
    rw [pow_succ] at this
    exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos n) this)
  · rintro ⟨Q, hQ⟩
    exact ⟨Q.map C.subtype, by rw [Subgroup.card_map_of_injective C.subtype_injective, hQ]⟩

/-! ## existence.09 -/

/-- x.grp.sylow.existence.09.solution -/
theorem ex09 :
    (∀ (G : Type*) [Group G] [Finite G] (p n m a b : ℕ), p.Prime → ¬ p ∣ m → ¬ p ∣ b →
      Nat.card G = p ^ n * m → ∀ (P H : Subgroup G), Nat.card P = p ^ n → Nat.card H = p ^ a * b →
      -- B and I
      Nat.card (G ⧸ P) = m ∧
      -- F
      (∃ g : G, ¬ p ∣ Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P))) ∧
      -- D, H, A
      (∀ g : G,
        (∀ h : H, h ∈ MulAction.stabilizer H (QuotientGroup.mk g : G ⧸ P) ↔
          (h : G) ∈ P.map (MulAut.conj g).toMonoidHom) ∧
        Nat.card H = Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P)) *
          Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) ∧
        ∃ k, Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) = p ^ k) ∧
      -- E
      (∀ g : G, ¬ p ∣ Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P)) →
        Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) = p ^ a) ∧
      -- G, when H is a p-group
      (IsPGroup p H → ∀ g : G, ¬ p ∣ Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P)) →
        MulAction.orbit H (QuotientGroup.mk g : G ⧸ P) = {QuotientGroup.mk g})) ∧
    -- C and G are false in general.
    (∃ (P H : Subgroup (Perm (Fin 3))), Nat.card P = 2 ∧ Nat.card H = 2 ∧ ¬ P.Normal ∧
      Nat.card (H ⊓ P : Subgroup (Perm (Fin 3))) ≠ 2) ∧
    (∃ (P : Subgroup (Perm (Fin 3))), Nat.card P = 2 ∧
      ¬ 2 ∣ Nat.card (MulAction.orbit (⊤ : Subgroup (Perm (Fin 3)))
        (QuotientGroup.mk 1 : Perm (Fin 3) ⧸ P)) ∧
      MulAction.orbit (⊤ : Subgroup (Perm (Fin 3))) (QuotientGroup.mk 1 : Perm (Fin 3) ⧸ P) ≠
        {QuotientGroup.mk 1}) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ p n m a b hp hm hb hG P H hP hH
    have : Fact p.Prime := ⟨hp⟩
    have hX : Nat.card (G ⧸ P) = m := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup P
      rw [hG, hP, mul_comm] at h
      exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos n) h).symm
    have hD : ∀ g : G, ∀ h : H, h ∈ MulAction.stabilizer H (QuotientGroup.mk g : G ⧸ P) ↔
        (h : G) ∈ P.map (MulAut.conj g).toMonoidHom := by
      intro g h
      rw [MulAction.mem_stabilizer_iff]
      change (QuotientGroup.mk ((h : G) * g) : G ⧸ P) = QuotientGroup.mk g ↔ _
      rw [eq_comm, QuotientGroup.eq, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mul_assoc]
    have hst : ∀ g : G, Nat.card (MulAction.stabilizer H (QuotientGroup.mk g : G ⧸ P)) =
        Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) := by
      intro g
      have : MulAction.stabilizer H (QuotientGroup.mk g : G ⧸ P) =
          (H ⊓ P.map (MulAut.conj g).toMonoidHom).subgroupOf H := by
        ext h
        rw [hD g h, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
        exact ⟨fun x => ⟨h.2, x⟩, fun x => x.2⟩
      rw [this]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have hHo : ∀ g : G, Nat.card H = Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P)) *
          Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) := by
      intro g
      rw [← hst g, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm]
      exact (Subgroup.card_mul_index _).symm
    have hA : ∀ g : G, ∃ k, Nat.card (H ⊓ P.map (MulAut.conj g).toMonoidHom : Subgroup G) = p ^ k := by
      intro g
      have hd := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ P.map (MulAut.conj g).toMonoidHom ≤ _)
      rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hP] at hd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).1 hd
      exact ⟨k, hk⟩
    have hF : ∃ g : G, ¬ p ∣ Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P)) := by
      by_contra hcon
      push Not at hcon
      apply hm
      rw [← hX]
      classical
      have : Fintype (Quotient (MulAction.orbitRel H (G ⧸ P))) := Fintype.ofFinite _
      rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H (G ⧸ P)), Nat.card_sigma]
      refine Finset.dvd_sum (fun ω _ => ?_)
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s := P) ω.out
      rw [← hg]
      exact hcon g
    refine ⟨hX, hF, fun g => ⟨hD g, hHo g, hA g⟩, ?_, ?_⟩
    · intro g hg
      obtain ⟨k, hk⟩ := hA g
      have h := hHo g
      rw [hH, hk] at h
      have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
      have ho0 : Nat.card (MulAction.orbit H (QuotientGroup.mk g : G ⧸ P)) ≠ 0 := by
        intro h0; exact hg (h0 ▸ dvd_zero p)
      have hfac := congrArg (fun z => z.factorization p) h
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb0,
        Nat.factorization_mul ho0 (pow_ne_zero _ hp.ne_zero), add_apply, add_apply,
        hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hb, Nat.factorization_eq_zero_of_not_dvd hg,
        add_zero, zero_add] at hfac
      rw [hk, hfac]
    · intro hHp g hg
      obtain ⟨k, hk⟩ := hHp.card_orbit (QuotientGroup.mk g : G ⧸ P)
      have hk0 : k = 0 := by
        by_contra h
        exact hg (hk ▸ dvd_pow_self p h)
      rw [hk0, pow_zero, Nat.card_coe_set_eq, Set.ncard_eq_one] at hk
      obtain ⟨c, hc⟩ := hk
      have := MulAction.mem_orbit_self (M := H) (QuotientGroup.mk g : G ⧸ P)
      rw [hc, Set.mem_singleton_iff] at this
      rw [hc, this]
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hc : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
    have hz : ∀ a b : Fin 3, a ≠ b → Nat.card (zpowers (swap a b)) = 2 := by
      intro a b hab
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by rw [pow_two]; exact swap_mul_self a b)
        (fun h => hab (Equiv.swap_eq_one_iff.1 h))
    have h01 := hz 0 1 (by decide)
    have h02 := hz 0 2 (by decide)
    set P := zpowers (swap (0 : Fin 3) 1) with hPd
    set H := zpowers (swap (0 : Fin 3) 2) with hHd
    have hne : swap (0 : Fin 3) 2 ∉ P := by
      intro h
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
      have : (swap (0 : Fin 3) 1 ^ k) 2 = 2 :=
        Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) k
      rw [hk] at this
      exact absurd this (by decide)
    have hnn : ¬ P.Normal := by
      intro h
      have h1 := h.conj_mem _ (mem_zpowers (swap (0 : Fin 3) 1)) (swap 1 2)
      rw [show swap (1 : Fin 3) 2 * swap 0 1 * (swap 1 2)⁻¹ = swap 0 2 by decide] at h1
      exact hne h1
    refine ⟨⟨P, H, h01, h02, hnn, ?_⟩, P, h01, ?_⟩
    · intro h
      have h' : H ⊓ P = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, h02])
      have : swap (0 : Fin 3) 2 ∈ H ⊓ P := by rw [h']; exact mem_zpowers _
      exact hne this.2
    · have horb : MulAction.orbit (⊤ : Subgroup (Perm (Fin 3))) (QuotientGroup.mk 1 : Perm (Fin 3) ⧸ P)
          = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro y
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        refine ⟨⟨g, trivial⟩, ?_⟩
        change (QuotientGroup.mk (g * 1) : Perm (Fin 3) ⧸ P) = _
        rw [mul_one]
      have h3 : Nat.card (Perm (Fin 3) ⧸ P) = 3 := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup P
        rw [hc, h01] at h
        omega
      rw [horb]
      constructor
      · rw [Nat.card_coe_set_eq, Set.ncard_univ, h3]
        norm_num
      · intro h
        have := congrArg Set.ncard h
        rw [Set.ncard_univ, h3, Set.ncard_singleton] at this
        omega

end Arche.Lessons.Sol.L5.C3
