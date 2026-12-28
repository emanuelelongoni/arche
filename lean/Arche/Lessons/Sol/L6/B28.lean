import Mathlib
import Arche.Lessons.Sol.L6.B12
import Arche.Lessons.Nilpotent.DihedralLowerSeries

/-!
Solutions of the nilpotent group exercises 14 to 16 and of the normaliser condition exercises 1 to 5
(lane 6, batch B28).
-/

namespace Arche.Lessons.Sol.L6.B28

open Subgroup
open scoped commutatorElement

set_option maxRecDepth 4000

/-! ### General definitions -/

/-- There is a chain `H = H_n ⊴ ... ⊴ H_0 = G` of length `n`. -/
def Within {G : Type*} [Group G] : ℕ → Subgroup G → Prop
  | 0, H => H = ⊤
  | n + 1, H => ∃ K : Subgroup G, Within n K ∧ H ≤ K ∧ (H.subgroupOf K).Normal

def HasDefect {G : Type*} [Group G] (H : Subgroup G) (d : ℕ) : Prop :=
  Within d H ∧ ∀ m, Within m H → d ≤ m

lemma within_succ {G : Type*} [Group G] {n : ℕ} {H : Subgroup G} (h : Within n H) :
    Within (n + 1) H :=
  ⟨H, h, le_rfl, by rw [subgroupOf_self]; infer_instance⟩

lemma within_mono {G : Type*} [Group G] {n m : ℕ} {H : Subgroup G} (h : Within n H) (hm : n ≤ m) :
    Within m H := by
  induction hm with
  | refl => exact h
  | step _ ih => exact within_succ ih

lemma hasDefect_of {G : Type*} [Group G] {n : ℕ} {H : Subgroup G} (h : Within (n + 1) H)
    (h' : ¬ Within n H) : HasDefect H (n + 1) := by
  refine ⟨h, fun m hm => ?_⟩
  by_contra c
  exact h' (within_mono hm (by omega))

lemma within_one {G : Type*} [Group G] {H : Subgroup G} : Within 1 H ↔ H.Normal := by
  constructor
  · rintro ⟨K, hK, hle, hn⟩
    have hK' : K = ⊤ := hK
    subst hK'
    refine ⟨fun a ha g => ?_⟩
    exact (normal_subgroupOf_iff hle).1 hn a g ha (mem_top g)
  · intro h
    exact ⟨⊤, rfl, le_top, normal_subgroupOf⟩

/-- The normaliser of a subset of a finite group, as a finset. -/
def Nf {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : Finset G) : Finset G :=
  Finset.univ.filter fun g => ∀ h, h ∈ s ↔ g * h * g⁻¹ ∈ s

lemma mem_normalizer_Nf {G : Type*} [Group G] [Fintype G] [DecidableEq G] {K : Subgroup G}
    {s : Finset G} (hK : ∀ x, x ∈ K ↔ x ∈ s) (g : G) :
    g ∈ normalizer (K : Set G) ↔ g ∈ Nf s := by
  simp only [mem_normalizer_iff, Nf, Finset.mem_filter, Finset.mem_univ, true_and, hK]

/-- The subgroup carried by a finset that is closed. -/
def ofF {G : Type*} [Group G] [DecidableEq G] (s : Finset G)
    (h : (1 : G) ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup G where
  carrier := s
  one_mem' := h.1
  mul_mem' := fun ha hb => h.2.1 _ ha _ hb
  inv_mem' := fun ha => h.2.2 _ ha

@[simp] lemma mem_ofF {G : Type*} [Group G] [DecidableEq G] (s : Finset G) (h) (x : G) :
    x ∈ ofF s h ↔ x ∈ s := Iff.rfl

lemma mem_zpowers_finset {G : Type*} [Group G] [Finite G] [DecidableEq G] (z : G) (p : ℕ)
    [Fact p.Prime] (hp : z ^ p = 1) (h1 : z ≠ 1) (x : G) :
    x ∈ zpowers z ↔ x ∈ (Finset.range p).image (z ^ ·) := by
  rw [← orderOf_eq_prime hp h1]
  exact mem_zpowers_iff_mem_range_orderOf

/-! ### Exercise 14 -/

/-- `x.grp.nilpotent.nilpotent-groups.14.solution` -/
theorem ex14 {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal] (hd : H ⊓ K = ⊥) :
    (∀ h ∈ H, ∀ k ∈ K, h * k = k * h) ∧
    Nonempty (H × K ≃* ↥(H ⊔ K)) ∧
    (((H ⊔ K : Subgroup G) : Set G) = {g | ∃ h ∈ H, ∃ k ∈ K, h * k = g}) ∧
    (Group.IsNilpotent ↥(H ⊔ K) ↔ Group.IsNilpotent H ∧ Group.IsNilpotent K) ∧
    ∀ [Group.IsNilpotent H] [Group.IsNilpotent K] [Group.IsNilpotent ↥(H ⊔ K)],
      Group.nilpotencyClass ↥(H ⊔ K)
        = max (Group.nilpotencyClass H) (Group.nilpotencyClass K) := by
  have dis : Disjoint H K := disjoint_iff.2 hd
  have comm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := fun h hh k hk =>
    commute_of_normal_of_disjoint H K inferInstance inferInstance dis h k hh hk
  let f : H × K →* ↥(H ⊔ K) :=
    { toFun := fun x => ⟨x.1.1 * x.2.1, mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        show x.1.1 * y.1.1 * (x.2.1 * y.2.1) = x.1.1 * x.2.1 * (y.1.1 * y.2.1)
        rw [mul_assoc, ← mul_assoc y.1.1, comm _ y.1.2 _ x.2.2]
        simp only [mul_assoc] }
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ e
    have e' : h * k = 1 := congrArg Subtype.val e
    have : h = k⁻¹ := eq_inv_of_mul_eq_one_left e'
    have hK : h ∈ K := this ▸ inv_mem hk
    have h1 : h = 1 := by
      have : h ∈ H ⊓ K := ⟨hh, hK⟩
      rwa [hd, mem_bot] at this
    subst h1
    rw [one_mul] at e'
    subst e'
    rfl
  have surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨h, hh, k, hk, e⟩ := mem_sup_of_normal_right.1 hg
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), Subtype.ext e⟩
  let e : H × K ≃* ↥(H ⊔ K) := MulEquiv.ofBijective f ⟨inj, surj⟩
  refine ⟨comm, ⟨e⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · ext g
    exact mem_sup_of_normal_right
  · intro hn
    have a : Group.IsNilpotent (H.subgroupOf (H ⊔ K)) := inferInstance
    have b : Group.IsNilpotent (K.subgroupOf (H ⊔ K)) := inferInstance
    exact ⟨Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ K)),
      Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K))⟩
  · rintro ⟨_, _⟩
    exact Group.nilpotent_of_mulEquiv e
  · intro _ _ _
    rw [← Group.nilpotencyClass_prod]
    exact le_antisymm
      (Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective)
      (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)

/-! ### Exercise 15 -/

/-- `x.grp.nilpotent.nilpotent-groups.15.solution` -/
theorem ex15 :
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G],
      Squarefree (Nat.card G) → IsCyclic G) ∧
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ Squarefree 6 ∧
      ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧ ¬ IsCyclic (Equiv.Perm (Fin 3))) ∧
    (Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧ ¬ Squarefree 4 ∧
      Group.IsNilpotent (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2))) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, inferInstance, ?_⟩⟩
  · intro G _ _ _ h
    have := IsZGroup.of_squarefree h
    infer_instance
  · rw [Nat.card_eq_fintype_card]; rfl
  · exact (Nat.squarefree_mul_iff (m := 2) (n := 3)).2
      ⟨by norm_num, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  · intro hn
    have hc : center (Equiv.Perm (Fin 3)) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [mem_center_iff] at hx
      rw [mem_bot]
      revert x
      decide
    have hu : ∀ n, upperCentralSeries (Equiv.Perm (Fin 3)) n = ⊥ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [eq_bot_iff, ← hc]
        intro x hx
        rw [mem_upperCentralSeries_succ_iff] at hx
        rw [mem_center_iff]
        intro y
        have := hx y
        rw [ih, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
        exact this.symm
    obtain ⟨n, hn⟩ := hn.nilpotent'
    rw [hu n] at hn
    have : Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) := hn ▸ mem_top _
    rw [mem_bot] at this
    exact absurd this (by decide)
  · intro h
    have h2 : ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
        = Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) := by decide
    obtain ⟨g, hg⟩ := h.exists_generator
    obtain ⟨a, ha⟩ := mem_zpowers_iff.1 (hg (Equiv.swap (0 : Fin 3) 1))
    obtain ⟨b, hb⟩ := mem_zpowers_iff.1 (hg (Equiv.swap (1 : Fin 3) 2))
    apply h2
    rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
  · simp
  · intro h
    have := h 2 (by norm_num)
    simp at this
  · intro h
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.1 h
    have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    have := orderOf_le_of_pow_eq_one (by norm_num) (h2 g)
    rw [hg] at this
    simp at this

/-! ### Exercise 16 -/

lemma nil_prime_pow {G : Type*} [Group G] [Finite G] (p k : ℕ) [Fact p.Prime]
    (h : Nat.card G = p ^ k) : Group.IsNilpotent G :=
  (IsPGroup.of_card h).isNilpotent

lemma order_of_quotient (Q : Type*) [Group Q] [Finite Q] (hn : ¬ Group.IsNilpotent Q)
    (h : Nat.card Q ≤ 11) : Nat.card Q = 6 ∨ Nat.card Q = 10 := by
  have h0 : 0 < Nat.card Q := Nat.card_pos
  have key : ∀ (p k : ℕ), p.Prime → Nat.card Q = p ^ k → False := by
    intro p k hp e
    have := Fact.mk hp
    exact hn (nil_prime_pow p k e)
  interval_cases hc : Nat.card Q
  · exact (key 2 0 Nat.prime_two (by simp)).elim
  · exact (key 2 1 Nat.prime_two (by simp)).elim
  · exact (key 3 1 Nat.prime_three (by simp)).elim
  · exact (key 2 2 Nat.prime_two (by simp)).elim
  · exact (key 5 1 Nat.prime_five (by simp)).elim
  · exact Or.inl rfl
  · exact (key 7 1 (by norm_num) (by simp)).elim
  · exact (key 2 3 Nat.prime_two (by simp)).elim
  · exact (key 3 2 Nat.prime_three (by simp)).elim
  · exact Or.inr rfl
  · exact (key 11 1 (by norm_num) (by simp)).elim

lemma lower_bound (G : Type*) [Group G] [Finite G] (hn : ¬ Group.IsNilpotent G)
    (meets : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊓ center G ≠ ⊥) : 24 ≤ Nat.card G := by
  by_contra hlt
  have hZ : center G ≠ ⊥ := by
    have : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · exact absurd (inferInstance : Group.IsNilpotent G) hn
      · exact h
    have := meets ⊤ inferInstance (by
      intro h
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      exact hx (mem_bot.1 (h ▸ mem_top x)))
    simpa using this
  have hZ2 : 2 ≤ Nat.card (center G) := (one_lt_card_iff_ne_bot _).2 hZ
  have hQn : ¬ Group.IsNilpotent (G ⧸ center G) := by
    intro h
    exact hn (Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk']))
  have hmul : Nat.card G = Nat.card (G ⧸ center G) * Nat.card (center G) :=
    card_eq_card_quotient_mul_card_subgroup (center G)
  have hQ11 : Nat.card (G ⧸ center G) ≤ 11 := by
    by_contra h
    have := Nat.mul_le_mul (show 12 ≤ Nat.card (G ⧸ center G) by omega) hZ2
    omega
  obtain ⟨q, hq, hq3, hQ⟩ : ∃ q : ℕ, q.Prime ∧ (q = 3 ∨ q = 5) ∧
      Nat.card (G ⧸ center G) = 2 * q := by
    rcases order_of_quotient _ hQn hQ11 with h | h
    · exact ⟨3, Nat.prime_three, Or.inl rfl, h⟩
    · exact ⟨5, Nat.prime_five, Or.inr rfl, h⟩
  have := Fact.mk hq
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ center G) q (by rw [hQ]; exact dvd_mul_left _ _)
  set C := zpowers c with hC
  have hCc : Nat.card C = q := by rw [Nat.card_zpowers, hc]
  have hCi : C.index = 2 := by
    have := C.card_mul_index
    rw [hCc, hQ, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left hq.pos this
  have hCn : C.Normal := normal_of_index_eq_two hCi
  set K := C.comap (QuotientGroup.mk' (center G)) with hK
  have hKn : K.Normal := hCn.comap _
  have hKi : K.index = 2 := by
    rw [hK, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hCi]
  have hKc : Nat.card K = q * Nat.card (center G) := by
    have := K.card_mul_index
    rw [hKi, hmul, hQ] at this
    have e : 2 * q * Nat.card (center G) = q * Nat.card (center G) * 2 := by ring
    rw [e] at this
    exact Nat.eq_of_mul_eq_mul_right two_pos this
  have hZ3 : Nat.card (center G) = 2 ∨ (q = 3 ∧ Nat.card (center G) = 3) := by
    have h24 : 2 * q * Nat.card (center G) < 24 := by rw [hmul, hQ] at hlt; omega
    rcases hq3 with h | h
    · subst h
      omega
    · subst h
      omega
  rcases hZ3 with h2 | ⟨h3, hz3⟩
  · -- the centre has order 2
    have hK2 : Nat.card K = 2 * q := by rw [hKc, h2, mul_comm]
    obtain ⟨P⟩ : Nonempty (Sylow q K) := inferInstance
    have hcop : Nat.Coprime q 2 := by rcases hq3 with h | h <;> subst h <;> decide
    have hfac : (Nat.card K).factorization q = 1 := by
      rw [hK2, Nat.factorization_mul (by norm_num) hq.ne_zero]
      rw [Finsupp.add_apply, hq.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd]
      intro h
      have := Nat.le_of_dvd two_pos h
      rcases hq3 with h' | h' <;> omega
    have hPc : Nat.card P = q := by rw [P.card_eq_multiplicity, hfac, pow_one]
    have hPi : (P : Subgroup K).index = 2 := by
      have := (P : Subgroup K).card_mul_index
      rw [show Nat.card (P : Subgroup K) = q from hPc, hK2, mul_comm 2] at this
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    have hPn : (P : Subgroup K).Normal := normal_of_index_eq_two hPi
    have hchar : (P : Subgroup K).Characteristic := P.characteristic_of_normal hPn
    set N := (P : Subgroup K).map K.subtype with hN
    have hNn : N.Normal := ConjAct.normal_of_characteristic_of_normal
    have hNc : Nat.card N = q := by
      rw [hN, card_map_of_injective K.subtype_injective]; exact hPc
    have hNne : N ≠ ⊥ := by
      intro h
      rw [h, card_bot] at hNc
      exact hq.one_lt.ne hNc
    apply meets N hNn hNne
    exact disjoint_iff.1 (disjoint_of_coprime_natCard (by rw [hNc, h2]; exact hcop))
  · -- the centre has order 3 and the quotient has order 6
    have hK9 : Nat.card K = 3 ^ 2 := by rw [hKc, h3, hz3]; norm_num
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have Kcomm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
      intro a ha b hb
      have hcg := IsPGroup.commGroupOfCardEqPrimeSq (G := K) hK9
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := K) hK9
      exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : K) ⟨b, hb⟩)
    have hG2 : 2 ∣ Nat.card G := by
      rw [hmul, hQ]; exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 hG2
    have ht2 : t * t = 1 := by rw [← pow_two, ← ht, pow_orderOf_eq_one]
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
    have htK : t ∉ K := by
      intro h
      have : orderOf (⟨t, h⟩ : K) = 2 := by rw [orderOf_mk]; exact ht
      have := this ▸ orderOf_dvd_natCard (⟨t, h⟩ : K)
      rw [hK9] at this
      exact absurd this (by norm_num)
    have split : ∀ g : G, g ∈ K ∨ ∃ k ∈ K, g = k * t := by
      intro g
      by_cases hg : g ∈ K
      · exact Or.inl hg
      · refine Or.inr ⟨g * t, ?_, by rw [mul_assoc, ht2, mul_one]⟩
        rw [mul_mem_iff_of_index_two hKi]
        exact iff_of_false hg htK
    have conjK : ∀ k ∈ K, t * k * t ∈ K := by
      intro k hk
      have := hKn.conj_mem k hk t
      rwa [hti] at this
    have tt : ∀ a : G, t * (t * a * t) * t = a := by
      intro a
      have : t * (t * a * t) * t = (t * t) * a * (t * t) := by simp only [mul_assoc]
      rw [this, ht2, one_mul, mul_one]
    have tmul : ∀ a b : G, t * (a * b) * t = (t * a * t) * (t * b * t) := by
      intro a b
      have : (t * a * t) * (t * b * t) = t * a * (t * t) * b * t := by simp only [mul_assoc]
      rw [this, ht2]; simp only [mul_assoc, one_mul]
    have tinv : ∀ a : G, t * a⁻¹ * t = (t * a * t)⁻¹ := by
      intro a
      simp only [mul_inv_rev, hti, mul_assoc]
    let I : Subgroup G :=
      { carrier := {k | k ∈ K ∧ t * k * t = k⁻¹}
        one_mem' := ⟨one_mem _, by rw [mul_one, ht2, inv_one]⟩
        mul_mem' := by
          rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          rw [tmul, ea, eb, mul_inv_rev]
          exact Kcomm _ (inv_mem ha) _ (inv_mem hb)
        inv_mem' := by
          rintro a ⟨ha, ea⟩
          exact ⟨inv_mem ha, by rw [tinv, ea]⟩ }
    have hIn : I.Normal := by
      have byK : ∀ g ∈ K, ∀ x ∈ I, g * x * g⁻¹ = x := by
        intro g hg x hx
        rw [Kcomm g hg x hx.1, mul_inv_cancel_right]
      have byt : ∀ x ∈ I, t * x * t⁻¹ ∈ I := by
        intro x hx
        rw [hti, show t * x * t = x⁻¹ from hx.2]
        exact I.inv_mem hx
      refine ⟨fun x hx g => ?_⟩
      rcases split g with hg | ⟨k, hk, rfl⟩
      · rw [byK g hg x hx]; exact hx
      · have h1 := byt x hx
        have : k * t * x * (k * t)⁻¹ = k * (t * x * t⁻¹) * k⁻¹ := by
          simp only [mul_inv_rev, mul_assoc]
        rw [this, byK k hk _ h1]; exact h1
    have hIne : I ≠ ⊥ := by
      intro hI
      have fix : ∀ k ∈ K, t * k * t = k := by
        intro k hk
        have hm : k⁻¹ * (t * k * t) ∈ I := by
          refine ⟨mul_mem (inv_mem hk) (conjK k hk), ?_⟩
          rw [tmul, tt, tinv, mul_inv_rev k⁻¹, inv_inv]
        rw [hI, mem_bot] at hm
        exact (inv_mul_eq_one.1 hm).symm
      have tk : ∀ k ∈ K, t * k = k * t := by
        intro k hk
        have := congrArg (· * t) (fix k hk)
        simpa only [mul_assoc, ht2, mul_one] using this
      apply hn
      have allcomm : ∀ a b : G, a * b = b * a := by
        have h1 : ∀ k ∈ K, k ∈ center G := by
          intro k hk
          rw [mem_center_iff]
          intro g
          rcases split g with hg | ⟨l, hl, rfl⟩
          · exact Kcomm g hg k hk
          · rw [mul_assoc, tk k hk, ← mul_assoc, Kcomm l hl k hk, mul_assoc]
        have h2 : t ∈ center G := by
          rw [mem_center_iff]
          intro g
          rcases split g with hg | ⟨l, hl, rfl⟩
          · exact (tk g hg).symm
          · rw [← mul_assoc t, tk l hl]
        have : ∀ g : G, g ∈ center G := by
          intro g
          rcases split g with hg | ⟨l, hl, rfl⟩
          · exact h1 g hg
          · exact mul_mem (h1 l hl) h2
        intro a b
        exact (mem_center_iff.1 (this b)) a
      let _ : CommGroup G := { ‹Group G› with mul_comm := allcomm }
      infer_instance
    apply meets I hIn hIne
    rw [eq_bot_iff]
    rintro z ⟨⟨_, hz⟩, hzc⟩
    have hz' : t * z * t = z := by
      rw [mem_center_iff.1 hzc t, mul_assoc, ht2, mul_one]
    have zz : z * z = 1 := by
      have e : z = z⁻¹ := hz'.symm.trans hz
      calc z * z = z * z⁻¹ := by rw [← e]
        _ = 1 := mul_inv_cancel z
    have z3 : z ^ 3 = 1 := by
      have := pow_card_eq_one' (G := center G) (x := ⟨z, hzc⟩)
      rw [hz3] at this
      exact congrArg Subtype.val this
    rw [pow_succ, pow_two, zz, one_mul] at z3
    exact mem_bot.2 z3

/-- `x.grp.nilpotent.nilpotent-groups.16.solution` -/
theorem ex16 :
    (∀ (G : Type*) [Group G] [Finite G], ¬ Group.IsNilpotent G →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊓ center G ≠ ⊥) → 24 ≤ Nat.card G) ∧
    (Nat.card Arche.Lessons.Sol.L6.B12.S3m = 24 ∧
      ¬ Group.IsNilpotent Arche.Lessons.Sol.L6.B12.S3m ∧
      ∀ N : Subgroup Arche.Lessons.Sol.L6.B12.S3m, N.Normal → N ≠ ⊥ →
        N ⊓ center Arche.Lessons.Sol.L6.B12.S3m ≠ ⊥) := by
  refine ⟨fun G _ _ h1 h2 => lower_bound G h1 h2, ?_⟩
  obtain ⟨c, -, -, -, meets, -, -, -, -, -, nn, -⟩ := Arche.Lessons.Sol.L6.B12.sl23_witness
  exact ⟨c, nn, fun N hN hb => (meets N hN hb).2⟩

/-! ### Normaliser condition, exercise 1 -/

abbrev Q8 := QuaternionGroup 2

open QuaternionGroup in
def q8list : List (Finset Q8) :=
  [{a 0}, {a 0, a 2}, {a 0, a 1, a 2, a 3}, {a 0, a 2, xa 0, xa 2}, {a 0, a 2, xa 1, xa 3},
    Finset.univ]

lemma q8_complete : ∀ s : Finset Q8, (1 : Q8) ∈ s → (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) →
    s ∈ q8list := by
  unfold q8list
  decide +kernel

abbrev A4 := alternatingGroup (Fin 4)

def z : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def c : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def V4 : Subgroup A4 where
  carrier := {g | g * g = 1}
  one_mem' := one_mul 1
  mul_mem' := by
    have k : ∀ a b : A4, a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := by decide +kernel
    intro a b ha hb; exact k a b ha hb
  inv_mem' := by
    have k : ∀ a : A4, a * a = 1 → a⁻¹ * a⁻¹ = 1 := by decide +kernel
    intro a ha; exact k a ha

lemma mem_V4 (g : A4) : g ∈ V4 ↔ g ∈ Finset.univ.filter fun g : A4 => g * g = 1 := by
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩

lemma z_mem (x : A4) : x ∈ zpowers z ↔ x ∈ (Finset.range 2).image (z ^ ·) :=
  mem_zpowers_finset z 2 (by decide) (by decide) x

lemma c_mem (x : A4) : x ∈ zpowers c ↔ x ∈ (Finset.range 3).image (c ^ ·) :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  mem_zpowers_finset c 3 (by decide) (by decide) x

lemma card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_c : Nat.card (zpowers c) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

lemma card_z : Nat.card (zpowers z) = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

lemma card_V4 : Nat.card V4 = 4 := by
  have : Nat.card V4 = (Finset.univ.filter fun g : A4 => g * g = 1).card :=
    Nat.subtype_card _ (fun g => (mem_V4 g).symm)
  rw [this]; decide +kernel

lemma norm_z : normalizer (zpowers z : Set A4) = V4 := by
  ext g
  rw [mem_normalizer_Nf z_mem]
  have : Nf ((Finset.range 2).image (z ^ ·)) = Finset.univ.filter fun g : A4 => g * g = 1 := by
    decide +kernel
  rw [this, mem_V4]

lemma norm_V4 : normalizer (V4 : Set A4) = ⊤ := by
  ext g
  rw [mem_normalizer_Nf mem_V4]
  have : Nf (Finset.univ.filter fun g : A4 => g * g = 1) = Finset.univ := by decide +kernel
  rw [this]; simp

lemma norm_c : normalizer (zpowers c : Set A4) = zpowers c := by
  ext g
  rw [mem_normalizer_Nf c_mem, c_mem]
  have : Nf ((Finset.range 3).image (c ^ ·)) = (Finset.range 3).image (c ^ ·) := by
    decide +kernel
  rw [this]

lemma c_ne_top : zpowers c ≠ ⊤ := by
  intro h
  have := card_c
  rw [h, card_top, card_A4] at this
  exact absurd this (by norm_num)

lemma c_not_subnormal : ¬ (zpowers c).IsSubnormal := by
  intro h
  rcases IsSubnormal.iff_eq_top_or_exists.1 h with h | ⟨K, hlt, -, hn⟩
  · exact c_ne_top h
  · have := (normal_subgroupOf_iff_le_normalizer hlt.le).1 hn
    rw [norm_c] at this
    exact hlt.not_ge this

lemma c_closure : normalClosure (zpowers c : Set A4) = ⊤ := by
  by_contra h
  set N := normalClosure (zpowers c : Set A4) with hN
  have hle : zpowers c ≤ N := le_normalClosure
  have h12 : Nat.card N ∣ 12 := card_A4 ▸ card_subgroup_dvd_card N
  have cN : c ∈ N := hle (mem_zpowers c)
  have Nn : N.Normal := normalClosure_normal
  -- the conjugates of `c` and `c⁻¹` are eight elements
  set T : Finset A4 := insert 1 ((Finset.univ.image fun g : A4 => g * c * g⁻¹) ∪
    Finset.univ.image fun g : A4 => g * c⁻¹ * g⁻¹) with hT
  have cardT : T.card = 9 := by rw [hT]; decide +kernel
  have sub : ∀ x ∈ T, x ∈ N := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact one_mem N
    · exact Nn.conj_mem c cN g
    · exact Nn.conj_mem _ (inv_mem cN) g
  have h9 : 9 ≤ Nat.card N := by
    classical
    have : T ⊆ Finset.univ.filter (· ∈ N) := fun x hx => by simpa using sub x hx
    have := Finset.card_le_card this
    rw [cardT] at this
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e : Nat.card N = 12 := by
    have le := Nat.le_of_dvd (by norm_num) h12
    interval_cases h : Nat.card N <;> omega
  exact h (eq_top_of_card_eq N (e.trans card_A4.symm))

/-- `x.grp.nilpotent.normaliser-condition.01.solution` -/
theorem nc01 :
    ((∀ H : Subgroup Q8, H.Normal ∧ normalizer (H : Set Q8) = ⊤) ∧
      (∀ H : Subgroup Q8, ∃ s ∈ q8list, (H : Set Q8) = s) ∧
      (∀ s ∈ q8list, ∃ H : Subgroup Q8, (H : Set Q8) = s) ∧ q8list.Nodup ∧ q8list.length = 6) ∧
    (Nat.card (zpowers z) = 2 ∧ normalizer (zpowers z : Set A4) = V4 ∧ Nat.card V4 = 4 ∧
      normalizer (V4 : Set A4) = ⊤ ∧ Nat.card A4 = 12 ∧ (zpowers z).IsSubnormal ∧
      HasDefect (zpowers z) 2) ∧
    (Nat.card (zpowers c) = 3 ∧ normalizer (zpowers c : Set A4) = zpowers c ∧
      (zpowers c).index = 4 ∧ normalClosure (zpowers c : Set A4) = ⊤ ∧
      ¬ (zpowers c).IsSubnormal) := by
  have qn : ∀ H : Subgroup Q8, H.Normal := by
    intro H
    have k : ∀ g h : Q8, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ := by decide
    refine ⟨fun h hh g => ?_⟩
    rcases k g h with e | e
    · rw [e]; exact hh
    · rw [e]; exact inv_mem hh
  refine ⟨⟨fun H => ⟨qn H, ?_⟩, ?_, ?_, ?_, rfl⟩,
    ⟨card_z, norm_z, card_V4, norm_V4, card_A4, ?_, ?_⟩,
    ⟨card_c, norm_c, ?_, c_closure, c_not_subnormal⟩⟩
  · have := qn H
    exact normalizer_eq_top H
  · intro H
    classical
    refine ⟨Finset.univ.filter (· ∈ H), q8_complete _ ?_ ?_, ?_⟩
    · simp [one_mem]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun x hx y hy => mul_mem hx hy
    · ext; simp
  · intro s hs
    have k : ∀ s ∈ q8list, (1 : Q8) ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s := by
      unfold q8list; decide +kernel
    exact ⟨ofF s (k s hs), rfl⟩
  · unfold q8list; decide +kernel
  all_goals
    have zV : zpowers z ≤ V4 := by
      rw [← norm_z]; exact le_normalizer
    have w2 : Within 2 (zpowers z) := by
      refine ⟨V4, within_one.2 (normalizer_eq_top_iff.1 norm_V4), zV, ?_⟩
      exact (normal_subgroupOf_iff_le_normalizer zV).2 norm_z.ge
  · exact IsSubnormal.step _ V4 zV (IsSubnormal.step _ ⊤ le_top IsSubnormal.top
      (by have := normalizer_eq_top_iff.1 norm_V4; exact normal_subgroupOf)) 
      ((normal_subgroupOf_iff_le_normalizer zV).2 norm_z.ge)
  · refine hasDefect_of w2 (fun h => ?_)
    have := normalizer_eq_top_iff.2 (within_one.1 h)
    rw [norm_z] at this
    have h4 := card_V4
    rw [this, card_top, card_A4] at h4
    exact absurd h4 (by norm_num)
  · have := (zpowers c).card_mul_index
    rw [card_c, card_A4] at this
    omega

/-! ### Normaliser condition, exercise 2 -/

abbrev D8 := DihedralGroup 8

open DihedralGroup

/-!
Subsets of `D8` are written as sixteen-bit masks: bit `a` stands for `r a` and bit `8 + a` for
`sr a`. All the finite checks are then arithmetic of natural numbers.
-/

def code : D8 → ℕ
  | r a => ZMod.val a
  | sr a => 8 + ZMod.val a

def elem (n : ℕ) : D8 := if n < 8 then r (n : ZMod 8) else sr ((n - 8 : ℕ) : ZMod 8)

def mul8 (a b : ℕ) : ℕ :=
  if a < 8 then (if b < 8 then (a + b) % 8 else 8 + (b + 8 - a) % 8)
  else (if b < 8 then 8 + (a - 8 + b) % 8 else (b + 8 - a) % 8)

def inv8 (a : ℕ) : ℕ := if a < 8 then (8 - a) % 8 else a

/-- The subset described by a mask. -/
def F (m : ℕ) : Finset D8 := Finset.univ.filter fun x => m.testBit (code x) = true

lemma mem_F (m : ℕ) (x : D8) : x ∈ F m ↔ m.testBit (code x) = true := by
  simp [F]

lemma code_mul : ∀ x y : D8, code (x * y) = mul8 (code x) (code y) := by
  unfold code mul8; decide +kernel

lemma code_inv : ∀ x : D8, code x⁻¹ = inv8 (code x) := by
  unfold code inv8; decide +kernel

lemma code_lt : ∀ x : D8, code x < 16 := by
  unfold code; decide +kernel

lemma elem_code : ∀ x : D8, elem (code x) = x := by
  unfold code elem; decide +kernel

lemma code_elem (n : ℕ) (h : n < 16) : code (elem n) = n := by
  have k : ∀ n : Fin 16, code (elem n.val) = n.val := by unfold code elem; decide +kernel
  exact k ⟨n, h⟩

lemma all_code (p : ℕ → Bool) : (List.range 16).all p = true ↔ ∀ x : D8, p (code x) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h x
    exact h _ (List.mem_range.2 (code_lt x))
  · intro h n hn
    have := h (elem n)
    rwa [code_elem n (List.mem_range.1 hn)] at this

def Cl (m : ℕ) : Bool :=
  m.testBit 0 &&
  ((List.range 16).all fun a => (List.range 16).all fun b =>
    !(m.testBit a && m.testBit b) || m.testBit (mul8 a b)) &&
  ((List.range 16).all fun a => !m.testBit a || m.testBit (inv8 a))

lemma closed_of (m : ℕ) (h : Cl m = true) :
    (1 : D8) ∈ F m ∧ (∀ a ∈ F m, ∀ b ∈ F m, a * b ∈ F m) ∧ ∀ a ∈ F m, a⁻¹ ∈ F m := by
  simp only [Cl, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have c1 : code (1 : D8) = 0 := by unfold code; decide +kernel
  refine ⟨by rw [mem_F, c1]; exact h1, fun a ha b hb => ?_, fun a ha => ?_⟩
  · rw [mem_F] at ha hb ⊢
    have := (all_code _).1 ((all_code _).1 h2 a) b
    rw [code_mul]
    simpa [ha, hb] using this
  · rw [mem_F] at ha ⊢
    have := (all_code _).1 h3 a
    rw [code_inv]
    simpa [ha] using this

def sub (m : ℕ) (h : Cl m = true) : Subgroup D8 := ofF (F m) (closed_of m h)

lemma mem_sub (m : ℕ) (h) (x : D8) : x ∈ sub m h ↔ m.testBit (code x) = true := mem_F m x

lemma coe_sub (m : ℕ) (h) : (sub m h : Set D8) = F m := rfl

/-- `t` is the mask of the normaliser of the set with mask `m`. -/
def IsNorm (m t : ℕ) : Bool :=
  (List.range 16).all fun g => t.testBit g ==
    (List.range 16).all fun h => m.testBit h == m.testBit (mul8 (mul8 g h) (inv8 g))

lemma norm_of (m t : ℕ) (K : Subgroup D8) (hK : (K : Set D8) = F m) (h : IsNorm m t = true) :
    (normalizer (K : Set D8) : Set D8) = F t := by
  have mem : ∀ x, x ∈ K ↔ m.testBit (code x) = true := fun x => by
    rw [← SetLike.mem_coe, hK, Finset.mem_coe, mem_F]
  ext g
  rw [SetLike.mem_coe, Finset.mem_coe, mem_F, mem_normalizer_iff]
  have := (all_code _).1 h g
  rw [beq_iff_eq] at this
  rw [this, all_code]
  refine forall_congr' fun x => ?_
  simp only [mem, code_mul, code_inv]
  cases m.testBit (code x) <;> cases m.testBit (mul8 (mul8 (code g) (code x)) (inv8 (code g))) <;> simp

/-- Rotation masks: `<r>`, `<r^2>`, `<r^4>`, `1`. -/
def Rm : ℕ → ℕ
  | 1 => 255
  | 2 => 85
  | 4 => 17
  | _ => 1

/-- The mask of `<r^d, r^i s>`. -/
def Sm (d i : ℕ) : ℕ := Rm d ||| (Rm d <<< (8 + i % d))

def table : List (List ℕ) :=
  [[Sm 1 0],
   [Rm 1, Sm 1 0], [Sm 2 0, Sm 1 0], [Sm 2 1, Sm 1 0],
   [Rm 2, Sm 1 0], [Rm 4, Sm 1 0], [Rm 8, Sm 1 0],
   [Sm 4 0, Sm 2 0, Sm 1 0], [Sm 4 1, Sm 2 1, Sm 1 0], [Sm 4 2, Sm 2 2, Sm 1 0],
   [Sm 4 3, Sm 2 3, Sm 1 0],
   [Sm 8 0, Sm 4 0, Sm 2 0, Sm 1 0], [Sm 8 1, Sm 4 1, Sm 2 1, Sm 1 0],
   [Sm 8 2, Sm 4 2, Sm 2 2, Sm 1 0], [Sm 8 3, Sm 4 3, Sm 2 3, Sm 1 0],
   [Sm 8 4, Sm 4 4, Sm 2 4, Sm 1 0], [Sm 8 5, Sm 4 5, Sm 2 5, Sm 1 0],
   [Sm 8 6, Sm 4 6, Sm 2 6, Sm 1 0], [Sm 8 7, Sm 4 7, Sm 2 7, Sm 1 0]]

def subs : List ℕ := table.map fun t => t.headD 0

lemma closed_all : ∀ t ∈ table, ∀ m ∈ t, Cl m = true := by decide +kernel

lemma F_univ : F (Sm 1 0) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro x
  rw [mem_F]
  have k : (List.range 16).all (fun n => (Sm 1 0).testBit n) = true := by decide +kernel
  exact (all_code _).1 k x

def M (d : ℕ) : Finset (ZMod 8) := Finset.univ.image fun m : ZMod 8 => (d : ZMod 8) * m

lemma A_cases : ∀ A : Finset (ZMod 8), 0 ∈ A → (∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) →
    A = M 1 ∨ A = M 2 ∨ A = M 4 ∨ A = M 8 := by
  unfold M; decide +kernel

lemma S_bits : ∀ d ∈ [1, 2, 4, 8], ∀ j a : ZMod 8,
    ((Sm d (ZMod.val j)).testBit (ZMod.val a) = true ↔ a ∈ M d) ∧
    ((Sm d (ZMod.val j)).testBit (8 + ZMod.val a) = true ↔ a - j ∈ M d) := by
  unfold M; decide +kernel

lemma R_bits : ∀ d ∈ [1, 2, 4, 8], ∀ a : ZMod 8,
    ((Rm d).testBit (ZMod.val a) = true ↔ a ∈ M d) ∧
    (Rm d).testBit (8 + ZMod.val a) = false := by
  unfold M; decide +kernel

lemma R_S_mem : (∀ d ∈ [1, 2, 4, 8], Rm d ∈ subs) ∧
    ∀ d ∈ [1, 2, 4, 8], ∀ j : ZMod 8, Sm d (ZMod.val j) ∈ subs := by
  decide +kernel

lemma complete (K : Subgroup D8) : ∃ m ∈ subs, (K : Set D8) = F m := by
  classical
  set A : Finset (ZMod 8) := Finset.univ.filter (fun a => r a ∈ K) with hA
  have memA : ∀ a, a ∈ A ↔ r a ∈ K := fun a => by simp [hA]
  have cases := A_cases A ((memA 0).2 (by rw [← one_def]; exact one_mem K))
    (fun a ha b hb => (memA _).2 (by rw [← r_mul_r]; exact mul_mem ((memA a).1 ha) ((memA b).1 hb)))
  obtain ⟨d, hd, hAd⟩ : ∃ d ∈ [1, 2, 4, 8], A = M d := by
    rcases cases with h | h | h | h
    exacts [⟨1, by simp, h⟩, ⟨2, by simp, h⟩, ⟨4, by simp, h⟩, ⟨8, by simp, h⟩]
  by_cases hs : ∃ j, sr j ∈ K
  · obtain ⟨j, hj⟩ := hs
    refine ⟨_, R_S_mem.2 d hd j, Set.ext fun x => ?_⟩
    rw [SetLike.mem_coe, Finset.mem_coe, mem_F]
    cases x with
    | r a => rw [← memA, hAd]; exact (S_bits d hd j a).1.symm
    | sr k =>
      have e : sr k ∈ K ↔ k - j ∈ A := by
        rw [memA, ← sr_mul_sr]
        exact (mul_mem_cancel_left hj).symm
      rw [e, hAd]; exact (S_bits d hd j k).2.symm
  · refine ⟨Rm d, R_S_mem.1 d hd, Set.ext fun x => ?_⟩
    rw [SetLike.mem_coe, Finset.mem_coe, mem_F]
    cases x with
    | r a => rw [← memA, hAd]; exact (R_bits d hd a).1.symm
    | sr k =>
      constructor
      · exact fun h => (hs ⟨k, h⟩).elim
      · intro h
        have h' : (Rm d).testBit (8 + ZMod.val k) = true := h
        rw [(R_bits d hd k).2] at h'
        exact absurd h' (by simp)

/-- The masks are the subgroups `<r^d>` and `<r^d, r^i s>`. -/
lemma generated : ∀ d ∈ [1, 2, 4, 8], (F (Rm d) : Set D8) = zpowers (r (d : ZMod 8)) ∧
    ∀ i : ZMod 8, (F (Sm d (ZMod.val i)) : Set D8) = closure {r (d : ZMod 8), sr i} := by
  intro d hd
  have pw : ∀ a m : ZMod 8, (r a : D8) ^ ZMod.val m = r (a * m) := by decide +kernel
  have gR : (r (d : ZMod 8) : D8) ∈ F (Rm d) := by
    have k : ∀ d ∈ [1, 2, 4, 8], (r ((d : ℕ) : ZMod 8) : D8) ∈ F (Rm d) := by
      unfold F code; decide +kernel
    exact k d hd
  have gS : ∀ i : ZMod 8, (r (d : ZMod 8) : D8) ∈ F (Sm d (ZMod.val i)) ∧
      (sr i : D8) ∈ F (Sm d (ZMod.val i)) := by
    have k : ∀ d ∈ [1, 2, 4, 8], ∀ i : ZMod 8, (r ((d : ℕ) : ZMod 8) : D8) ∈ F (Sm d (ZMod.val i)) ∧
        (sr i : D8) ∈ F (Sm d (ZMod.val i)) := by
      unfold F code; decide +kernel
    exact k d hd
  have clR : Cl (Rm d) = true := by
    have k : ∀ d ∈ [1, 2, 4, 8], Cl (Rm d) = true := by decide +kernel
    exact k d hd
  have clS : ∀ i : ZMod 8, Cl (Sm d (ZMod.val i)) = true := by
    have k : ∀ d ∈ [1, 2, 4, 8], ∀ i : ZMod 8, Cl (Sm d (ZMod.val i)) = true := by
      decide +kernel
    exact k d hd
  have rot : ∀ a : ZMod 8, a ∈ M d → ∃ m : ZMod 8, (r (d : ZMod 8) : D8) ^ ZMod.val m = r a := by
    intro a ha
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨m, pw _ _⟩
  refine ⟨Set.Subset.antisymm (fun x hx => ?_) ?_, fun i =>
    Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · rw [Finset.mem_coe, mem_F] at hx
    cases x with
    | r a =>
      obtain ⟨m, e⟩ := rot a ((R_bits d hd a).1.1 hx)
      rw [← e]
      exact pow_mem (mem_zpowers _) _
    | sr k =>
      have h' : (Rm d).testBit (8 + ZMod.val k) = true := hx
      rw [(R_bits d hd k).2] at h'
      exact absurd h' (by simp)
  · exact (zpowers_le (H := sub (Rm d) clR)).2 gR
  · rw [Finset.mem_coe, mem_F] at hx
    have hr : (r (d : ZMod 8) : D8) ∈ closure {r (d : ZMod 8), sr i} :=
      subset_closure (Set.mem_insert _ _)
    have hs : (sr i : D8) ∈ closure {r (d : ZMod 8), sr i} :=
      subset_closure (Set.mem_insert_of_mem _ rfl)
    cases x with
    | r a =>
      obtain ⟨m, e⟩ := rot a ((S_bits d hd i a).1.1 hx)
      rw [← e]
      exact pow_mem hr _
    | sr k =>
      obtain ⟨m, e⟩ := rot (k - i) ((S_bits d hd i k).2.1 hx)
      have : (sr k : D8) = sr i * r (k - i) := by rw [sr_mul_r, add_sub_cancel]
      rw [this, ← e]
      exact mul_mem hs (pow_mem hr _)
  · have : closure {r (d : ZMod 8), sr i} ≤ sub (Sm d (ZMod.val i)) (clS i) := by
      rw [closure_le]
      rintro x (rfl | rfl)
      · exact (gS i).1
      · exact (gS i).2
    exact this

/-- Towers: each term is the normaliser of the one before, the last is the group, no earlier one is. -/
lemma towers : ∀ t ∈ table, t.IsChain (fun a b => IsNorm a b = true) ∧ t.getLast? = some (Sm 1 0) ∧
    ∀ m ∈ t.dropLast, m ≠ Sm 1 0 := by
  decide +kernel

lemma F_inj : ∀ a ∈ subs, ∀ b ∈ subs, F a = F b → a = b := by
  have k : ∀ a ∈ subs, ∀ b ∈ subs,
      ((List.range 16).all fun n => a.testBit n == b.testBit n) = true → a = b := by
    decide +kernel
  intro a ha b hb h
  refine k a ha b hb ((all_code _).2 fun x => ?_)
  rw [beq_iff_eq, Bool.eq_iff_iff, ← mem_F, ← mem_F, h]

lemma card_F (m : ℕ) : (F m).card = ((List.range 16).filter fun n => m.testBit n).length := by
  have e : F m = (((List.range 16).filter fun n => m.testBit n).toFinset).image elem := by
    ext x
    simp only [mem_F, Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · exact fun h => ⟨code x, ⟨code_lt x, h⟩, elem_code x⟩
    · rintro ⟨n, ⟨hn, h⟩, rfl⟩
      rwa [code_elem n hn]
  rw [e, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at ha hb
  rw [← code_elem a ha.1, ← code_elem b hb.1, h]

lemma not_top (m : ℕ) (h) (ne : (List.range 16).any (fun n => !m.testBit n) = true) :
    sub m h ≠ ⊤ := by
  intro e
  obtain ⟨n, hn, b⟩ := List.any_eq_true.1 ne
  have := (mem_sub m h (elem n)).1 (e ▸ mem_top _)
  rw [code_elem n (List.mem_range.1 hn)] at this
  rw [this] at b
  exact absurd b (by simp)

lemma d_top (h) : sub (Sm 1 0) h = ⊤ := by
  rw [eq_top_iff]
  intro x _
  show x ∈ F (Sm 1 0)
  rw [F_univ]
  exact Finset.mem_univ x

lemma step (a b t : ℕ) (ha : Cl a = true) (hb : Cl b = true)
    (sb : ((List.range 16).all fun n => !a.testBit n || b.testBit n) = true)
    (hN : IsNorm a t = true)
    (bt : ((List.range 16).all fun n => !b.testBit n || t.testBit n) = true)
    (n : ℕ) (w : Within n (sub b hb)) : Within (n + 1) (sub a ha) := by
  have le : sub a ha ≤ sub b hb := fun x hx => by
    rw [mem_sub] at hx ⊢
    have := (all_code _).1 sb x
    simpa [hx] using this
  refine ⟨_, w, le, (normal_subgroupOf_iff_le_normalizer le).2 fun x hx => ?_⟩
  rw [← SetLike.mem_coe, norm_of a t _ (coe_sub a ha) hN, Finset.mem_coe, mem_F]
  rw [mem_sub] at hx
  have := (all_code _).1 bt x
  simpa [hx] using this

lemma not_normal (m t : ℕ) (h) (hN : IsNorm m t = true)
    (ne : (List.range 16).any (fun n => !t.testBit n) = true) : ¬ (sub m h).Normal := by
  intro hn
  obtain ⟨n, hn', b⟩ := List.any_eq_true.1 ne
  have e := norm_of m t _ (coe_sub m h) hN
  rw [normalizer_eq_top_iff.2 hn, coe_top] at e
  have : elem n ∈ (F t : Set D8) := e ▸ Set.mem_univ _
  rw [Finset.mem_coe, mem_F, code_elem n (List.mem_range.1 hn')] at this
  rw [this] at b
  exact absurd b (by simp)

lemma c1 : ∀ i < 8, Cl (Sm 1 i) = true ∧ Cl (Sm 2 i) = true ∧ Cl (Sm 4 i) = true ∧
    Cl (Sm 8 i) = true := by decide +kernel

lemma f2 : ∀ i < 8, ((List.range 16).all fun n => !(Sm 2 i).testBit n || (Sm 1 0).testBit n) = true ∧
    IsNorm (Sm 2 i) (Sm 1 0) = true ∧
    ((List.range 16).all fun n => !(Sm 1 0).testBit n || (Sm 1 0).testBit n) = true := by
  decide +kernel

/-- The normaliser mask of `<r^4, r^i s>`. -/
lemma f4 : ∀ i < 8, ((List.range 16).all fun n => !(Sm 4 i).testBit n || (Sm 2 i).testBit n) = true ∧
    IsNorm (Sm 4 i) (Sm 2 i) = true ∧
    ((List.range 16).all fun n => !(Sm 2 i).testBit n || (Sm 2 i).testBit n) = true ∧
    (List.range 16).any (fun n => !(Sm 2 i).testBit n) = true := by
  decide +kernel

lemma f8 : ∀ i < 8, ((List.range 16).all fun n => !(Sm 8 i).testBit n || (Sm 4 i).testBit n) = true ∧
    IsNorm (Sm 8 i) (Sm 4 i) = true ∧
    ((List.range 16).all fun n => !(Sm 4 i).testBit n || (Sm 4 i).testBit n) = true := by
  decide +kernel

lemma g8 : ∀ i : ZMod 8, (Sm 8 (ZMod.val i)).testBit (code (sr i)) = true ∧
    (Sm 8 (ZMod.val i)).testBit (code (r (-2) * sr i * (r (-2))⁻¹)) = false ∧
    sr i * (r 1 * sr i * (r 1)⁻¹) = r (-2) := by
  unfold code; decide +kernel

lemma w2 (i : ℕ) (hi : i < 8) : Within 1 (sub (Sm 2 i) (c1 i hi).2.1) :=
  step _ (Sm 1 0) _ _ (c1 0 (by norm_num)).1 (f2 i hi).1 (f2 i hi).2.1 (f2 i hi).2.2 0 (d_top _)

lemma w3 (i : ℕ) (hi : i < 8) : Within 2 (sub (Sm 4 i) (c1 i hi).2.2.1) :=
  step _ (Sm 2 i) _ _ _ (f4 i hi).1 (f4 i hi).2.1 (f4 i hi).2.2.1 1 (w2 i hi)

lemma defect2 (i : ℕ) (hi : i < 8) : HasDefect (sub (Sm 4 i) (c1 i hi).2.2.1) 2 := by
  refine hasDefect_of (w3 i hi) (fun h => ?_)
  exact not_normal _ _ _ (f4 i hi).2.1 (f4 i hi).2.2.2 (within_one.1 h)

lemma defect3 (i : ZMod 8) : HasDefect (sub (Sm 8 (ZMod.val i))
    (c1 _ (ZMod.val_lt i)).2.2.2) 3 := by
  have hi : ZMod.val i < 8 := ZMod.val_lt i
  obtain ⟨c', d, e⟩ := g8 i
  refine hasDefect_of (step _ (Sm 4 (ZMod.val i)) _ _ _ (f8 _ hi).1 (f8 _ hi).2.1 (f8 _ hi).2.2 2
    (w3 _ hi)) (fun h => ?_)
  obtain ⟨L, hL, hle, hn⟩ := h
  have Ln := within_one.1 hL
  have h1 : sr i ∈ L := hle ((mem_sub _ _ _).2 c')
  have h2 : r (-2) ∈ L := e ▸ mul_mem h1 (Ln.conj_mem _ h1 (r 1))
  have := (mem_sub _ _ _).1 ((normal_subgroupOf_iff hle).1 hn _ _ ((mem_sub _ _ _).2 c') h2)
  rw [d] at this
  exact absurd this (by simp)

/-- `x.grp.nilpotent.normaliser-condition.02.solution` -/
theorem nc02 :
    Nat.card D8 = 16 ∧
    (∀ d ∈ [1, 2, 4, 8], (F (Rm d) : Set D8) = zpowers (r (d : ZMod 8)) ∧
      ∀ i : ZMod 8, (F (Sm d (ZMod.val i)) : Set D8) = closure {r (d : ZMod 8), sr i}) ∧
    (subs.length = 19 ∧ (subs.map F).Nodup ∧
      (∀ m ∈ subs, ∃ K : Subgroup D8, (K : Set D8) = F m) ∧
      (∀ K : Subgroup D8, ∃ m ∈ subs, (K : Set D8) = F m)) ∧
    (∀ t ∈ table, ∀ m ∈ t, ∃ K : Subgroup D8, (K : Set D8) = F m) ∧
    (∀ t ∈ table,
      t.IsChain (fun a b => ∀ K : Subgroup D8, (K : Set D8) = F a →
        (normalizer (K : Set D8) : Set D8) = F b) ∧
      (t.map F).getLast? = some Finset.univ ∧ (∀ m ∈ t.dropLast, F m ≠ Finset.univ) ∧
      ∀ K : Subgroup D8, (K : Set D8) = F (t.headD 0) → HasDefect K (t.length - 1)) ∧
    table.map (fun t => t.map fun m => (F m).card) =
      [[16], [8, 16], [8, 16], [8, 16], [4, 16], [2, 16], [1, 16],
       [4, 8, 16], [4, 8, 16], [4, 8, 16], [4, 8, 16],
       [2, 4, 8, 16], [2, 4, 8, 16], [2, 4, 8, 16], [2, 4, 8, 16],
       [2, 4, 8, 16], [2, 4, 8, 16], [2, 4, 8, 16], [2, 4, 8, 16]] ∧
    (∀ K : Subgroup D8, ∃ d ≤ 3, HasDefect K d) ∧ (∃ K : Subgroup D8, HasDefect K 3) ∧
    (∃ _ : Group.IsNilpotent D8, Group.nilpotencyClass D8 = 3) := by
  have sub_table : ∀ m ∈ subs, ∃ t ∈ table, t.headD 0 = m ∧ m ∈ t := by decide +kernel
  have cl : ∀ m ∈ subs, Cl m = true := fun m hm => by
    obtain ⟨t, ht, _, h⟩ := sub_table m hm
    exact closed_all t ht m h
  have defects : ∀ t ∈ table, ∀ K : Subgroup D8, (K : Set D8) = F (t.headD 0) →
      HasDefect K (t.length - 1) ∧ t.length - 1 ≤ 3 := by
    intro t ht K hK
    have eq : ∀ (m : ℕ) (h : Cl m = true), (K : Set D8) = F m → K = sub m h :=
      fun m h e => SetLike.coe_injective e
    have n1 : ∀ m ∈ [Rm 1, Sm 2 0, Sm 2 1, Rm 2, Rm 4, Rm 8], Cl m = true ∧
        (List.range 16).any (fun n => !m.testBit n) = true ∧ IsNorm m (Sm 1 0) = true ∧
        ((List.range 16).all fun n => !m.testBit n || (Sm 1 0).testBit n) = true := by
      decide +kernel
    have one : ∀ m ∈ [Rm 1, Sm 2 0, Sm 2 1, Rm 2, Rm 4, Rm 8], (K : Set D8) = F m →
        HasDefect K 1 := by
      intro m hm h
      obtain ⟨a, b, c', d⟩ := n1 m hm
      rw [eq m a h]
      exact hasDefect_of (step _ (Sm 1 0) _ _ (c1 0 (by norm_num)).1 d c'
        (f2 0 (by norm_num)).2.2 0 (d_top _)) (not_top _ _ b)
    have two : ∀ i (hi : i < 8), (K : Set D8) = F (Sm 4 i) → HasDefect K 2 := fun i hi h => by
      rw [eq _ (c1 i hi).2.2.1 h]; exact defect2 i hi
    have three : ∀ i : ZMod 8, (K : Set D8) = F (Sm 8 (ZMod.val i)) → HasDefect K 3 :=
      fun i h => by
        rw [eq _ (c1 _ (ZMod.val_lt i)).2.2.2 h]; exact defect3 i
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨?_, fun _ _ => Nat.zero_le _⟩, by simp⟩
      show K = ⊤
      rw [eq _ (c1 0 (by norm_num)).1 hK]; exact d_top _
    · exact ⟨one _ (by simp) hK, by simp⟩
    · exact ⟨one _ (by simp) hK, by simp⟩
    · exact ⟨one _ (by simp) hK, by simp⟩
    · exact ⟨one _ (by simp) hK, by simp⟩
    · exact ⟨one _ (by simp) hK, by simp⟩
    · exact ⟨one _ (by simp) hK, by simp⟩
    · exact ⟨two 0 (by norm_num) hK, by simp⟩
    · exact ⟨two 1 (by norm_num) hK, by simp⟩
    · exact ⟨two 2 (by norm_num) hK, by simp⟩
    · exact ⟨two 3 (by norm_num) hK, by simp⟩
    · exact ⟨three 0 hK, by simp⟩
    · exact ⟨three 1 hK, by simp⟩
    · exact ⟨three 2 hK, by simp⟩
    · exact ⟨three 3 hK, by simp⟩
    · exact ⟨three 4 hK, by simp⟩
    · exact ⟨three 5 hK, by simp⟩
    · exact ⟨three 6 hK, by simp⟩
    · exact ⟨three 7 hK, by simp⟩
  refine ⟨by rw [DihedralGroup.nat_card], generated,
    ⟨by decide +kernel, List.Nodup.map_on F_inj (by decide +kernel),
      fun m hm => ⟨sub m (cl m hm), rfl⟩, complete⟩,
    fun t ht m hm => ⟨sub m (closed_all t ht m hm), rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨ch, last, early⟩ := towers t ht
    refine ⟨?_, ?_, fun m hm h => ?_, fun K hK => (defects t ht K hK).1⟩
    · exact ch.imp fun a b h K hK => norm_of a b K hK h
    · rw [List.getLast?_map, last, Option.map_some, F_univ]
    · have k : ∀ t ∈ table, ∀ m ∈ t.dropLast,
          (List.range 16).any (fun n => !m.testBit n) = true := by decide +kernel
      have c : Cl m = true := closed_all t ht m (List.dropLast_subset t hm)
      apply not_top m c (k t ht m hm)
      rw [eq_top_iff]
      intro x _
      show x ∈ F m
      rw [h]
      exact Finset.mem_univ x
  · simp only [card_F]; decide +kernel
  · intro K
    obtain ⟨m, hm, h⟩ := complete K
    obtain ⟨t, ht, e, _⟩ := sub_table m hm
    have := defects t ht K (e ▸ h)
    exact ⟨_, this.2, this.1⟩
  · exact ⟨_, defect3 0⟩
  · have h3 := Arche.Lessons.Nilpotent.DihedralLowerSeries.class_dihedral (k := 3) (by norm_num)
    exact ⟨h3.1, h3.2⟩

/-! ### Normaliser condition, exercise 3 -/

/-- In a normal step the relative index is an exponent that lands in the smaller group. -/
lemma pow_relIndex_mem {G : Type*} [Group G] {H K : Subgroup G} (_hle : H ≤ K)
    (hn : (H.subgroupOf K).Normal) {x : G} (hx : x ∈ K) : x ^ H.relIndex K ∈ H := by
  have := (H.subgroupOf K).pow_index_mem ⟨x, hx⟩
  exact this

lemma pow_mem_of_within {G : Type*} [Group G] (n : ℕ) (H : Subgroup G) (h : Within n H) (x : G) :
    x ^ H.index ∈ H := by
  induction n generalizing H with
  | zero => have : H = ⊤ := h; rw [this]; exact mem_top _
  | succ n ih =>
    obtain ⟨K, hK, hle, hn⟩ := h
    have := pow_relIndex_mem hle hn (ih K hK)
    rwa [← pow_mul, mul_comm, relIndex_mul_index hle] at this

/-- The chain `H ⊔ Z_i`. -/
lemma conj_step {G : Type*} [Group G] (H : Subgroup G) (i : ℕ) (w : G)
    (hz : w ∈ upperCentralSeries G (i + 1)) (x : G) (hx : x ∈ H ⊔ upperCentralSeries G i) :
    w⁻¹ * x * w ∈ H ⊔ upperCentralSeries G i := by
  obtain ⟨h, hh, y, hy, rfl⟩ := mem_sup_of_normal_right.1 hx
  have e : w⁻¹ * (h * y) * w = h * (h⁻¹ * w⁻¹ * h * w) * (w⁻¹ * y * w) := by group
  have c1 : h⁻¹ * w⁻¹ * h * w ∈ upperCentralSeries G i := by
    have := (mem_upperCentralSeries_succ_iff.1 (inv_mem hz)) h
    rw [commutatorElement_def, inv_inv] at this
    have := (inferInstance : (upperCentralSeries G i).Normal).conj_mem _ this h⁻¹
    have e' : h⁻¹ * (w⁻¹ * h * w * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * w⁻¹ * h * w := by group
    rwa [e'] at this
  have c2 : w⁻¹ * y * w ∈ upperCentralSeries G i := by
    have := (inferInstance : (upperCentralSeries G i).Normal).conj_mem y hy w⁻¹
    rwa [inv_inv] at this
  rw [e]
  exact mul_mem (mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right c1)) (Subgroup.mem_sup_right c2)

lemma central_step {G : Type*} [Group G] (H : Subgroup G) (i : ℕ) :
    H ⊔ upperCentralSeries G i ≤ H ⊔ upperCentralSeries G (i + 1) ∧
    ((H ⊔ upperCentralSeries G i).subgroupOf (H ⊔ upperCentralSeries G (i + 1))).Normal := by
  have le : H ⊔ upperCentralSeries G i ≤ H ⊔ upperCentralSeries G (i + 1) :=
    sup_le_sup_left (upperCentralSeries_mono G (Nat.le_succ i)) H
  refine ⟨le, (normal_subgroupOf_iff_le_normalizer le).2 (sup_le (le_sup_left.trans le_normalizer) ?_)⟩
  intro w hw
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have := conj_step H i w⁻¹ (inv_mem hw) x hx
    rwa [inv_inv] at this
  · intro hx
    have := conj_step H i w hw _ hx
    have e : w⁻¹ * (w * x * w⁻¹) * w = x := by group
    rwa [e] at this

lemma within_sup_upper {G : Type*} [Group G] [Group.IsNilpotent G] (H : Subgroup G) :
    ∀ k i, i + k = Group.nilpotencyClass G → Within k (H ⊔ upperCentralSeries G i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    show _ = ⊤
    rw [hi, upperCentralSeries_nilpotencyClass, sup_top_eq]
  | succ k ih =>
    intro i hi
    exact ⟨_, ih (i + 1) (by omega), central_step H i⟩

lemma within_of_nilpotent {G : Type*} [Group G] [Group.IsNilpotent G] (H : Subgroup G) :
    Within (Group.nilpotencyClass G) H := by
  have := within_sup_upper H (Group.nilpotencyClass G) 0 (Nat.zero_add _)
  rwa [upperCentralSeries_zero, sup_bot_eq] at this

abbrev D4 := DihedralGroup 4

def K4 : Subgroup D4 := ofF {r 0, sr 0, r 2, sr 2} (by decide +kernel)

/-- `x.grp.nilpotent.normaliser-condition.03.solution` -/
theorem nc03 :
    -- (a) false
    (Group.IsNilpotent D4 ∧ zpowers (sr 0 : D4) ≤ K4 ∧
      ((zpowers (sr 0 : D4)).subgroupOf K4).Normal ∧ K4.Normal ∧
      (zpowers (sr 0 : D4)).relIndex K4 = 2 ∧ K4.index = 2 ∧
      ¬ (zpowers (sr 0 : D4)).Normal) ∧
    -- (b) false
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), H.index = 3 ∧ ∃ x, x ^ 3 ∉ H) ∧
    -- (c) true
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (H : Subgroup G), H.index = 4 →
      ∀ x : G, x ^ 4 ∈ H) ∧
    -- (d) false
    (∃ H : Subgroup A4, H.index = 4 ∧ (∃ x : A4, orderOf x = 3 ∧ x ^ 4 ∉ H) ∧
      ¬ Group.IsNilpotent A4 ∧ ¬ H.IsSubnormal) := by
  have nil4 : Group.IsNilpotent D4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)).isNilpotent
  have hs : ∀ x : D4, x ∈ zpowers (sr 0 : D4) ↔
      x ∈ (Finset.range 2).image ((sr 0 : D4) ^ ·) :=
    mem_zpowers_finset _ 2 (by decide) (by decide)
  have le : zpowers (sr 0 : D4) ≤ K4 := by
    rw [zpowers_le]; show (sr 0 : D4) ∈ ({r 0, sr 0, r 2, sr 2} : Finset D4); decide
  have cardH : Nat.card (zpowers (sr 0 : D4)) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have cardK : Nat.card K4 = 4 := by
    have : Nat.card K4 = ({r 0, sr 0, r 2, sr 2} : Finset D4).card :=
      Nat.subtype_card _ (fun _ => Iff.rfl)
    rw [this]; decide
  have idxK : K4.index = 2 := by
    have := K4.card_mul_index
    rw [cardK, DihedralGroup.nat_card] at this
    omega
  refine ⟨⟨nil4, le, ?_, normal_of_index_eq_two idxK, ?_, idxK, ?_⟩, ?_, ?_, ?_⟩
  · refine (normal_subgroupOf_iff_le_normalizer le).2 fun g hg => ?_
    rw [mem_normalizer_Nf hs]
    have k : ∀ g ∈ ({r 0, sr 0, r 2, sr 2} : Finset D4),
        g ∈ Nf ((Finset.range 2).image ((sr 0 : D4) ^ ·)) := by decide +kernel
    exact k g hg
  · have := relIndex_mul_index le
    have h2 := (zpowers (sr 0 : D4)).card_mul_index
    rw [cardH, DihedralGroup.nat_card] at h2
    rw [idxK] at this
    omega
  · intro h
    have := h.conj_mem _ (mem_zpowers (sr 0 : D4)) (r 1)
    rw [hs] at this
    exact absurd this (by decide)
  · refine ⟨zpowers (Equiv.swap (0 : Fin 3) 1), ?_, Equiv.swap (0 : Fin 3) 2, ?_⟩
    · have h2 : Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
        rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
      have := (zpowers (Equiv.swap (0 : Fin 3) 1)).card_mul_index
      have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
      rw [h2, h6] at this
      omega
    · rw [mem_zpowers_finset (Equiv.swap (0 : Fin 3) 1) 2 (by decide) (by decide)]
      decide
  · intro G _ _ H h x
    have := pow_mem_of_within _ H (within_of_nilpotent H) x
    rwa [h] at this
  · have idx : (zpowers c).index = 4 := by
      have := (zpowers c).card_mul_index
      rw [card_c, card_A4] at this
      omega
    refine ⟨zpowers c, idx, ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 3, by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_, ?_⟩, ?_, c_not_subnormal⟩
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)
    · rw [c_mem]; decide
    · intro hn
      exact c_ne_top (normalizerCondition_iff_only_full_group_self_normalizing.1
        Group.normalizerCondition_of_isNilpotent _ norm_c)

/-! ### Normaliser condition, exercise 4 -/

lemma normal_of_index_prime {G : Type*} [Group G] [Group.IsNilpotent G] (p : ℕ) (hp : p.Prime)
    (H : Subgroup G) (h : H.index = p) : H.Normal := by
  have ne : H ≠ ⊤ := by
    intro e
    rw [e, index_top] at h
    exact hp.one_lt.ne h
  have lt : H < normalizer (H : Set G) := Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.2 ne)
  apply normalizer_eq_top_iff.1
  have m := relIndex_mul_index lt.le
  rw [h] at m
  rcases (Nat.dvd_prime hp).1 ⟨_, (m.symm.trans (mul_comm _ _))⟩ with h1 | h1
  · exact index_eq_one.1 h1
  · rw [h1] at m
    have : H.relIndex (normalizer (H : Set G)) = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (by rw [m, one_mul])
    exact absurd (relIndex_eq_one.1 this) lt.not_ge

/-- `x.grp.nilpotent.normaliser-condition.04.solution` -/
theorem nc04 :
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (p : ℕ), p.Prime → ∀ H : Subgroup G,
      H.index = p → H.Normal) ∧
    (∀ (G : Type*) [Group G] (p n : ℕ), p.Prime → Nat.card G = p ^ n → ∀ H : Subgroup G,
      Nat.card H = p ^ (n - 1) → H.Normal) ∧
    (∀ (G : Type*) [Group G] (p n : ℕ), p.Prime → Nat.card G = p ^ n → ∀ H : Subgroup G,
      H ≠ ⊤ → p ∣ H.relIndex (normalizer (H : Set G))) := by
  refine ⟨fun G _ _ p hp H h => normal_of_index_prime p hp H h, ?_, ?_⟩
  · intro G _ p n hp hG H hH
    have := Fact.mk hp
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    have : Group.IsNilpotent G := nil_prime_pow p n hG
    cases n with
    | zero =>
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hG)).1
      refine ⟨fun a ha g => ?_⟩
      rwa [Subsingleton.elim (g * a * g⁻¹) a]
    | succ n =>
      refine normal_of_index_prime p hp H ?_
      have := H.card_mul_index
      rw [hH, hG, Nat.add_sub_cancel, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  · intro G _ p n hp hG H hne
    have := Fact.mk hp
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ card_subgroup_dvd_card H)
    have key := Sylow.card_quotient_normalizer_modEq_card_quotient (p := p) hm
    have hidx : p ∣ H.index := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ H.index_dvd_card)
      rw [hk]
      refine dvd_pow_self p ?_
      intro h0
      rw [h0, pow_zero, index_eq_one] at hk
      exact hne hk
    have : p ∣ Nat.card (G ⧸ H) := by rwa [← index_eq_card]
    exact (Nat.modEq_zero_iff_dvd.1 (key.trans (Nat.modEq_zero_iff_dvd.2 this)))

/-! ### Normaliser condition, exercise 5 -/

/-- `x.grp.nilpotent.normaliser-condition.05.solution` -/
theorem nc05 :
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (H : Subgroup G),
      -- (E)
      (∀ i, ((H ⊔ upperCentralSeries G i : Subgroup G) : Set G)
        = {g | ∃ h ∈ H, ∃ y ∈ upperCentralSeries G i, h * y = g}) ∧
      -- (C), (H)
      (∀ i, ∀ w ∈ upperCentralSeries G (i + 1), ∀ h ∈ H, ∀ y ∈ upperCentralSeries G i,
        w⁻¹ * (h * y) * w = h * (h⁻¹ * w⁻¹ * h * w) * (w⁻¹ * y * w) ∧
        h⁻¹ * w⁻¹ * h * w ∈ upperCentralSeries G i ∧ w⁻¹ * y * w ∈ upperCentralSeries G i) ∧
      -- (G), (A)
      (∀ i, H ⊔ upperCentralSeries G i ≤ H ⊔ upperCentralSeries G (i + 1) ∧
        ((H ⊔ upperCentralSeries G i).subgroupOf (H ⊔ upperCentralSeries G (i + 1))).Normal) ∧
      -- (D)
      H ⊔ upperCentralSeries G 0 = H ∧
      H ⊔ upperCentralSeries G (Group.nilpotencyClass G) = ⊤) ∧
    -- (B) is false
    (∃ K : Subgroup D8, upperCentralSeries D8 1 ≤ K ∧ (upperCentralSeries D8 1).Normal ∧
      (K : Set D8) = (closure {(r 4 : D8), sr 0} : Set D8) ∧ ¬ K.Normal) ∧
    -- (F) is false
    (Group.IsNilpotent D8 ∧
      (⊥ : Subgroup D8) ⊔ upperCentralSeries D8 1 = upperCentralSeries D8 1 ∧
      normalizer (upperCentralSeries D8 1 : Set D8) = ⊤ ∧
      Nat.card (upperCentralSeries D8 2) = 4 ∧
      (upperCentralSeries D8 2 : Set D8) = (zpowers (r 2 : D8) : Set D8) ∧
      normalizer (((⊥ : Subgroup D8) ⊔ upperCentralSeries D8 1 : Subgroup D8) : Set D8)
        ≠ (⊥ : Subgroup D8) ⊔ upperCentralSeries D8 2) := by
  have z1 : ∀ x : D8, x ∈ upperCentralSeries D8 1 ↔ x ∈ F (Rm 4) := by
    intro x
    rw [upperCentralSeries_one, mem_center_iff]
    revert x
    unfold F code Rm; decide +kernel
  have z2 : ∀ x : D8, x ∈ upperCentralSeries D8 2 ↔ x ∈ F (Rm 2) := by
    intro x
    rw [mem_upperCentralSeries_succ_iff]
    simp only [z1]
    revert x
    unfold F code Rm; decide +kernel
  have card2 : Nat.card (upperCentralSeries D8 2) = 4 := by
    have : Nat.card (upperCentralSeries D8 2) = (F (Rm 2)).card :=
      Nat.subtype_card _ (fun x => (z2 x).symm)
    rw [this, card_F]; decide +kernel
  have norm1 : normalizer (upperCentralSeries D8 1 : Set D8) = ⊤ := normalizer_eq_top _
  have gen2 : (upperCentralSeries D8 2 : Set D8) = (zpowers (r 2 : D8) : Set D8) := by
    refine Eq.trans ?_ (generated 2 (by simp)).1
    ext x
    exact z2 x
  refine ⟨?_, ?_, ?_, bot_sup_eq _, norm1, card2, gen2, ?_⟩
  · intro G _ _ H
    refine ⟨fun i => ?_, fun i w hw h hh y hy => ?_, fun i => central_step H i, ?_, ?_⟩
    · ext g
      exact mem_sup_of_normal_right
    · refine ⟨by group, ?_, ?_⟩
      · have := (mem_upperCentralSeries_succ_iff.1 (inv_mem hw)) h
        rw [commutatorElement_def, inv_inv] at this
        have := (inferInstance : (upperCentralSeries G i).Normal).conj_mem _ this h⁻¹
        have e' : h⁻¹ * (w⁻¹ * h * w * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * w⁻¹ * h * w := by group
        rwa [e'] at this
      · have := (inferInstance : (upperCentralSeries G i).Normal).conj_mem y hy w⁻¹
        rwa [inv_inv] at this
    · rw [upperCentralSeries_zero, sup_bot_eq]
    · rw [upperCentralSeries_nilpotencyClass, sup_top_eq]
  · refine ⟨sub (Sm 4 0) (c1 0 (by norm_num)).2.2.1, fun x hx => ?_, inferInstance,
      (generated 4 (by simp)).2 0,
      not_normal _ _ _ (f4 0 (by norm_num)).2.1 (f4 0 (by norm_num)).2.2.2⟩
    have k : ((List.range 16).all fun n => !(Rm 4).testBit n || (Sm 4 0).testBit n) = true := by
      decide +kernel
    have := (all_code _).1 k x
    rw [mem_sub]
    simpa [(mem_F _ _).1 ((z1 x).1 hx)] using this
  · exact (Arche.Lessons.Nilpotent.DihedralLowerSeries.class_dihedral (k := 3) (by norm_num)).1
  · rw [bot_sup_eq, bot_sup_eq, norm1]
    intro h
    rw [← h, card_top, DihedralGroup.nat_card] at card2
    exact absurd card2 (by norm_num)

end Arche.Lessons.Sol.L6.B28
