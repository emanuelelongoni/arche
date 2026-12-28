import Mathlib
import Arche.Lessons.Nilpotent.DihedralLowerSeries
import Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups
import Arche.Lessons.Astra.NilpotentGrpNilpotent1.Primes

/-!
Worked solutions of exercises on the Frattini subgroup and on nilpotent groups.
-/

namespace Arche.Lessons.Sol.L6.B26

open Subgroup Group
open scoped commutatorElement

/-! ### Shared tools -/

/-- A finset closed under multiplication, of prime index, contains the Frattini subgroup. -/
theorem frattini_mem {G : Type*} [Group G] [Fintype G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (p : ℕ) (hp : p.Prime) (hc : S.card * p = Fintype.card G)
    {x : G} (hx : x ∈ frattini G) : x ∈ S := by
  have hpow : ∀ a ∈ S, ∀ n : ℕ, a ^ n ∈ S := by
    intro a ha n
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact hm _ ih _ ha
  let K : Subgroup G :=
    { carrier := S
      one_mem' := h1
      mul_mem' := fun ha hb => hm _ ha _ hb
      inv_mem' := fun {a} ha => by
        rw [inv_eq_of_mul_eq_one_right (b := a ^ (orderOf a - 1)) (by
          rw [mul_pow_sub_one (orderOf_pos a).ne', pow_orderOf_eq_one])]
        exact hpow a ha _ }
  have hcard : Nat.card K = S.card := Nat.card_eq_finsetCard S
  have hi : K.index = p := by
    have h := card_mul_index K
    rw [hcard, Nat.card_eq_fintype_card, ← hc] at h
    exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 ⟨1, h1⟩) h
  exact frattini_le_coatom (isCoatom_of_prime_index (hi ▸ hp)) hx
where
  isCoatom_of_prime_index {K : Subgroup G} (h : K.index.Prime) : IsCoatom K := by
    refine ⟨fun e => ?_, fun H hH => ?_⟩
    · rw [e, index_top] at h; exact Nat.not_prime_one h
    · have hr := relIndex_mul_index hH.le
      rcases h.eq_one_or_self_of_dvd H.index ⟨K.relIndex H, by rw [← hr, mul_comm]⟩ with h1 | h1
      · exact index_eq_one.1 h1
      · rw [h1] at hr
        have : K.relIndex H = 1 := Nat.eq_of_mul_eq_mul_right h.pos (by rw [hr, one_mul])
        exact absurd (relIndex_eq_one.1 this) hH.not_ge

/-- A `p`-th power that generates a normal subgroup of exponent `p` is a non-generator. -/
theorem mem_frattini_of_pow {G : Type*} [Group G] (y z : G) (p : ℕ) (hz : (zpowers z).Normal)
    (hc : Commute y z) (hzp : z ^ p = 1) (hy : y ^ p = z) : z ∈ frattini G := by
  rw [frattini, Order.radical, mem_iInf]
  intro M
  rw [mem_iInf]
  intro hM
  by_contra h
  have htop : M ⊔ zpowers z = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne le_sup_left fun e => h ?_)
    rw [e]; exact Subgroup.mem_sup_right (mem_zpowers z)
  have hy' : y ∈ M ⊔ zpowers z := htop ▸ mem_top y
  obtain ⟨m, hm, w, hw, e⟩ := mem_sup_of_normal_right.1 hy'
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hw
  have em : m = y * (z ^ k)⁻¹ := by rw [← e, mul_inv_cancel_right]
  have : m ^ p = z := by
    rw [em, (hc.zpow_right k).inv_right.mul_pow, hy, inv_pow, ← zpow_natCast (z ^ k), ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, hzp, one_zpow, inv_one, mul_one]
  exact h (this ▸ pow_mem hm p)

theorem closure_pair_of_iterate {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (k : ℕ) (h : (fun T : Finset G => T ∪ (T ×ˢ S).image fun q => q.1 * q.2)^[k] {1} = Finset.univ) :
    closure (S : Set G) = ⊤ := by
  have : ∀ n, ∀ g ∈ (fun T : Finset G => T ∪ (T ×ˢ S).image fun q => q.1 * q.2)^[n] {1},
      g ∈ closure (S : Set G) := by
    intro n
    induction n with
    | zero => intro g hg; simp at hg; subst hg; exact one_mem _
    | succ n ih =>
      intro g hg
      rw [Function.iterate_succ_apply'] at hg
      rcases Finset.mem_union.1 hg with hg | hg
      · exact ih g hg
      · obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.1 hg
        rw [Finset.mem_product] at hq
        exact mul_mem (ih a hq.1) (subset_closure hq.2)
  refine eq_top_iff.2 fun g _ => this k g ?_
  rw [h]; exact Finset.mem_univ g

theorem not_cyclic_of_exp {G : Type*} [Group G] (m : ℕ) (hm : 0 < m) (hlt : m < Nat.card G)
    (h : ∀ g : G, g ^ m = 1) : ¬ IsCyclic G := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have := orderOf_le_of_pow_eq_one hm (h g)
  omega

theorem rank_le_one_iff_cyclic (G : Type*) [Group G] [Finite G] :
    Group.rank G ≤ 1 ↔ IsCyclic G := by
  constructor
  · intro h
    obtain ⟨S, hS, ht⟩ := Group.rank_spec G
    rcases Finset.card_le_one_iff_subset_singleton.1 (hS.le.trans h) with ⟨a, ha⟩
    refine ⟨a, fun x => ?_⟩
    have : closure (S : Set G) ≤ zpowers a := by
      rw [closure_le]
      intro y hy
      rw [Finset.mem_singleton.1 (ha hy)]; exact mem_zpowers a
    exact this (ht ▸ mem_top x)
  · rintro ⟨a, ha⟩
    refine Group.rank_le (S := {a}) ?_
    rw [Finset.coe_singleton, ← zpowers_eq_closure]
    exact eq_top_iff.2 fun x _ => ha x

theorem rank_eq_one {G : Type*} [Group G] [Finite G] [Nontrivial G] (h : IsCyclic G) :
    Group.rank G = 1 := by
  have h1 := (rank_le_one_iff_cyclic G).2 h
  have h0 : Group.rank G ≠ 0 := by
    intro e
    obtain ⟨S, hS, ht⟩ := Group.rank_spec G
    rw [e, Finset.card_eq_zero] at hS
    rw [hS, Finset.coe_empty, Subgroup.closure_empty] at ht
    exact bot_ne_top ht
  omega

theorem rank_eq_two {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x y : G) (k : ℕ)
    (h : (fun T : Finset G => T ∪ (T ×ˢ ({x, y} : Finset G)).image fun q => q.1 * q.2)^[k] {1}
      = Finset.univ) (hc : ¬ IsCyclic G) : Group.rank G = 2 := by
  have h2 : Group.rank G ≤ 2 :=
    (Group.rank_le (S := {x, y}) (closure_pair_of_iterate _ k h)).trans Finset.card_le_two
  have h1 := mt (rank_le_one_iff_cyclic G).1 hc
  omega

/-- For a finite group, `d(G) = d(G/Φ(G))`. -/
theorem rank_quotient_frattini (G : Type*) [Group G] [Finite G] :
    Group.rank (G ⧸ frattini G) = Group.rank G := by
  classical
  refine le_antisymm (Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective _)) ?_
  obtain ⟨S, hS, ht⟩ := Group.rank_spec (G ⧸ frattini G)
  let T : Finset G := S.image Quotient.out
  have hT : closure (T : Set G) = ⊤ := by
    apply frattini_nongenerating
    have : (closure (T : Set G)).map (QuotientGroup.mk' (frattini G)) = ⊤ := by
      rw [MonoidHom.map_closure, ← ht]
      congr 1
      ext q
      simp [T, Set.mem_image]
    have h2 := congrArg (comap (QuotientGroup.mk' (frattini G))) this
    rwa [comap_map_eq, QuotientGroup.ker_mk', comap_top] at h2
  exact (Group.rank_le hT).trans (Finset.card_image_le.trans hS.le)

/-! ### Exercise 15 -/

/-- x.grp.nilpotent.frattini-subgroup.15.solution -/
theorem frattini15 :
    (∀ (G : Type*) [Group G], center G ⊓ _root_.commutator G ≤ frattini G) ∧
    (¬ center (Multiplicative (ZMod 2)) ≤ frattini (Multiplicative (ZMod 2))) ∧
    (¬ _root_.commutator (Equiv.Perm (Fin 3)) ≤ frattini (Equiv.Perm (Fin 3))) := by
  refine ⟨fun G _ x hx => ?_, fun h => ?_, fun h => ?_⟩
  · rw [frattini, Order.radical, mem_iInf]
    intro M
    rw [mem_iInf]
    intro (hM : IsCoatom M)
    by_contra hxM
    let A := center G ⊓ _root_.commutator G
    have hA : A ≤ center G := inf_le_left
    have hnorm : A.Normal := ⟨fun a ha g => by
      rwa [(mem_center_iff.1 (hA ha) g), mul_inv_cancel_right]⟩
    have htop : M ⊔ A = ⊤ := by
      refine hM.2 _ (lt_of_le_of_ne le_sup_left fun e => hxM ?_)
      rw [e]; exact Subgroup.mem_sup_right hx
    have dec : ∀ g : G, ∃ m ∈ M, ∃ a ∈ A, m * a = g := fun g =>
      mem_sup_of_normal_right.1 (htop ▸ mem_top g)
    have hMn : M.Normal := ⟨fun n hn g => by
      obtain ⟨m, hm, a, ha, rfl⟩ := dec g
      have hz := mem_center_iff.1 (hA ha)
      have e : m * a * n * (m * a)⁻¹ = m * n * m⁻¹ := by
        rw [mul_inv_rev, mul_assoc m a n, ← hz n]; group
      rw [e]; exact mul_mem (mul_mem hm hn) (inv_mem hm)⟩
    have hcomm : _root_.commutator G ≤ M := by
      rw [_root_.commutator_def, commutator_le]
      intro g _ g' _
      obtain ⟨m, hm, a, ha, rfl⟩ := dec g
      obtain ⟨m', hm', a', ha', rfl⟩ := dec g'
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      have m1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).2 hm
      have m2 : QuotientGroup.mk' M m' = 1 := (QuotientGroup.eq_one_iff m').2 hm'
      have e1 : (QuotientGroup.mk' M) (m * a) = QuotientGroup.mk' M a := by
        rw [map_mul, m1, one_mul]
      have e2 : (QuotientGroup.mk' M) (m' * a') = QuotientGroup.mk' M a' := by
        rw [map_mul, m2, one_mul]
      rw [e1, e2, ← map_mul, ← map_mul, mem_center_iff.1 (hA ha) a']
    exact hxM (hcomm hx.2)
  · have hg : Multiplicative.ofAdd (1 : ZMod 2) ∈ center (Multiplicative (ZMod 2)) :=
      mem_center_iff.2 fun g => mul_comm _ _
    have := frattini_mem (G := Multiplicative (ZMod 2)) {1} (by simp) (by simp) 2 Nat.prime_two
      (by simp) (h hg)
    rw [Finset.mem_singleton] at this
    revert this; decide
  · have hg : ⁅(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2⁆
        ∈ _root_.commutator (Equiv.Perm (Fin 3)) := by
      rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    have h1 := frattini_mem (G := Equiv.Perm (Fin 3)) {1, Equiv.swap 0 1} (by simp) (by decide) 3
      Nat.prime_three (by decide) (h hg)
    revert h1; decide

/-! ### Exercise 17 -/

/-- x.grp.nilpotent.frattini-subgroup.17.solution -/
theorem frattini17 {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    ∃ H : Subgroup G, N ⊔ H = ⊤ ∧ (∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g) ∧
      N.subgroupOf H ≤ frattini H := by
  obtain ⟨H, hH, hmin⟩ := Set.exists_min_image {L : Subgroup G | N ⊔ L = ⊤}
    (fun L => Nat.card L) (Set.toFinite _) ⟨⊤, sup_top_eq N⟩
  refine ⟨H, hH, fun g => mem_sup_of_normal_left.1 ((show N ⊔ H = ⊤ from hH) ▸ mem_top g), ?_⟩
  intro x hx
  rw [frattini, Order.radical, mem_iInf]
  intro K
  rw [mem_iInf]
  intro (hK : IsCoatom K)
  by_contra hxK
  have htop : K ⊔ N.subgroupOf H = ⊤ := by
    refine hK.2 _ (lt_of_le_of_ne le_sup_left fun e => hxK ?_)
    rw [e]; exact Subgroup.mem_sup_right hx
  have h1 := congrArg (map H.subtype) htop
  rw [Subgroup.map_sup, subgroupOf_map_subtype, ← MonoidHom.range_eq_map, range_subtype] at h1
  have h2 : N ⊔ K.map H.subtype = ⊤ := by
    refine top_le_iff.1 ((show N ⊔ H = ⊤ from hH) ▸ sup_le le_sup_left ?_)
    calc H = K.map H.subtype ⊔ N ⊓ H := h1.symm
      _ ≤ N ⊔ K.map H.subtype := sup_le le_sup_right (inf_le_left.trans le_sup_left)
  have h3 := hmin _ h2
  rw [card_map_of_injective H.subtype_injective] at h3
  exact hK.1 (eq_top_of_le_card K h3)

/-! ### Nilpotent groups, exercise 1 -/

theorem class_one (G : Type*) [Group G] [IsMulCommutative G] [Nontrivial G] :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G = 1 := by
  have h : upperCentralSeries G 1 = ⊤ := upperCentralSeries_one_eq_top_iff.2 ‹_›
  have hn : Group.IsNilpotent G := ⟨1, h⟩
  have h1 := upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h
  have h0 : Group.nilpotencyClass G ≠ 0 := fun e =>
    not_subsingleton G (Group.nilpotencyClass_zero_iff_subsingleton.1 e)
  exact ⟨hn, by omega⟩

theorem d4_class : Group.IsNilpotent (DihedralGroup 4) ∧ Group.nilpotencyClass (DihedralGroup 4) = 2 :=
  Nilpotent.DihedralLowerSeries.class_dihedral (k := 2) (by norm_num)

theorem d8_class : Group.IsNilpotent (DihedralGroup 8) ∧ Group.nilpotencyClass (DihedralGroup 8) = 3 :=
  Nilpotent.DihedralLowerSeries.class_dihedral (k := 3) (by norm_num)

theorem q8_class : Group.IsNilpotent (QuaternionGroup 2) ∧
    Group.nilpotencyClass (QuaternionGroup 2) = 2 := by
  have h := Nilpotent.DihedralLowerSeries.quaternion_maximal (n := 3) le_rfl
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem prod_class {G H : Type*} [Group G] [Group H] {a b : ℕ}
    (hG : Group.IsNilpotent G ∧ Group.nilpotencyClass G = a)
    (hH : Group.IsNilpotent H ∧ Group.nilpotencyClass H = b) :
    Group.IsNilpotent (G × H) ∧ Group.nilpotencyClass (G × H) = max a b := by
  have := hG.1
  have := hH.1
  exact ⟨inferInstance, by rw [Group.nilpotencyClass_prod, hG.2, hH.2]⟩

theorem s3_center : center (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_center_iff] at hx
  rw [mem_bot]
  revert x; decide

theorem s3_not_nilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro h
  exact Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3)) s3_center

/-- x.grp.nilpotent.nilpotent-groups.01.solution -/
theorem nilpotent01 :
    (Group.IsNilpotent (Multiplicative (ZMod 2) × Multiplicative (ZMod 6)) ∧
      Group.nilpotencyClass (Multiplicative (ZMod 2) × Multiplicative (ZMod 6)) = 1) ∧
    (Group.IsNilpotent (DihedralGroup 4 × Multiplicative (ZMod 3)) ∧
      Group.nilpotencyClass (DihedralGroup 4 × Multiplicative (ZMod 3)) = 2) ∧
    (Group.IsNilpotent (QuaternionGroup 2 × Multiplicative (ZMod 2)) ∧
      Group.nilpotencyClass (QuaternionGroup 2 × Multiplicative (ZMod 2)) = 2) ∧
    ¬ Group.IsNilpotent (DihedralGroup 6) ∧
    (Group.IsNilpotent (Multiplicative (ZMod 2) × DihedralGroup 8) ∧
      Group.nilpotencyClass (Multiplicative (ZMod 2) × DihedralGroup 8) = 3) ∧
    ¬ Group.IsNilpotent (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)) := by
  have c2 := class_one (Multiplicative (ZMod 2))
  have c3 := class_one (Multiplicative (ZMod 3))
  have : Fact (1 < 6) := ⟨by norm_num⟩
  refine ⟨class_one _, prod_class d4_class c3, prod_class q8_class c2, ?_, prod_class c2 d8_class, ?_⟩
  · rw [Nilpotent.DihedralLowerSeries.isNilpotent_dihedral_iff]
    rintro ⟨k, hk⟩
    have h3 : 3 ∣ 2 ^ k := hk ▸ (by norm_num)
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by norm_num)
  · intro h
    refine s3_not_nilpotent (nilpotent_of_surjective
      (MonoidHom.snd (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))) Prod.snd_surjective)

/-! ### Exercise 2 -/

theorem class_le_two_of_card_dvd_eight (G : Type*) [Group G] (h : Nat.card G ∣ 8) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (fun e => by rw [e] at h; simp at h)
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow (m := 3) Nat.prime_two).1 h
  have hp : IsPGroup 2 G := IsPGroup.of_card e
  have hn : Group.IsNilpotent G := hp.isNilpotent
  refine ⟨hn, ?_⟩
  rcases subsingleton_or_nontrivial G with hs | hs
  · rw [Group.nilpotencyClass_zero_iff_subsingleton.2 hs]; omega
  have hz := hp.center_nontrivial
  have hq : Nat.card (G ⧸ center G) ∣ 4 := by
    have h1 := card_eq_card_quotient_mul_card_subgroup (center G)
    obtain ⟨j, hj⟩ := (hp.to_subgroup (center G)).exists_card_eq
    have hj0 : j ≠ 0 := by
      rintro rfl
      have := Finite.one_lt_card_iff_nontrivial.2 hz
      rw [pow_zero] at hj
      omega
    obtain ⟨i, hi, ei⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
      (e ▸ card_quotient_dvd_card (center G))
    rw [e, ei, hj, ← pow_add] at h1
    have := Nat.pow_right_injective le_rfl h1
    rw [ei, show (4 : ℕ) = 2 ^ 2 by rfl]
    exact pow_dvd_pow 2 (by omega)
  have hab : IsMulCommutative (G ⧸ center G) := by
    obtain ⟨i, hi, ei⟩ := (Nat.dvd_prime_pow (m := 2) Nat.prime_two).1 hq
    interval_cases i
    · have : Subsingleton (G ⧸ center G) := (Nat.card_eq_one_iff_unique.1 ei).1
      exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
    · have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := 2) (by simpa using ei)
      let := IsCyclic.commGroup (α := G ⧸ center G)
      exact ⟨⟨fun a b => mul_comm a b⟩⟩
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) ei
  have h2 := Group.IsNilpotent.nilpotencyClass_le_one_iff.2 hab
  rw [Group.nilpotencyClass_eq_quotient_center_add_one]
  omega

theorem abelian_class_one_of_card (G : Type*) [Group G] (p : ℕ) [Fact p.Prime]
    (h : Nat.card G = p ^ 2) : Group.IsNilpotent G ∧ Group.nilpotencyClass G = 1 := by
  have : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq h
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ (NeZero.ne p))
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
    (h ▸ Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt)
  exact class_one G

/-- x.grp.nilpotent.nilpotent-groups.02.solution -/
theorem nilpotent02 :
    -- (a)
    (let G := Multiplicative (ZMod 2) × DihedralGroup 8
     let H : Subgroup G := (MonoidHom.inr (Multiplicative (ZMod 2)) (DihedralGroup 8)).range
     let N : Subgroup G := (MonoidHom.snd (Multiplicative (ZMod 2)) (DihedralGroup 8)).ker
     Group.nilpotencyClass G = 3 ∧ H ≠ ⊤ ∧ Group.nilpotencyClass H = 3 ∧ N ≠ ⊥ ∧ N.Normal ∧
       Nonempty (G ⧸ N ≃* DihedralGroup 8) ∧ Group.nilpotencyClass (G ⧸ N) = 3) ∧
    -- (b)
    (Group.nilpotencyClass (DihedralGroup 8) = 3 ∧
     (∀ H : Subgroup (DihedralGroup 8), H ≠ ⊤ → Group.nilpotencyClass H ≤ 2) ∧
     (∀ (N : Subgroup (DihedralGroup 8)) [N.Normal], N ≠ ⊥ →
        Group.nilpotencyClass (DihedralGroup 8 ⧸ N) ≤ 2)) ∧
    -- (c)
    (let H : Subgroup (DihedralGroup 8) := zpowers (DihedralGroup.r 1)
     H ≠ ⊤ ∧ Group.IsNilpotent H ∧ Group.nilpotencyClass H = 1) ∧
    (∃ _ : (zpowers (DihedralGroup.r 2 : DihedralGroup 8)).Normal,
      zpowers (DihedralGroup.r 2 : DihedralGroup 8) ≠ ⊥ ∧
      Group.IsNilpotent (DihedralGroup 8 ⧸ zpowers (DihedralGroup.r 2 : DihedralGroup 8)) ∧
      Group.nilpotencyClass (DihedralGroup 8 ⧸ zpowers (DihedralGroup.r 2 : DihedralGroup 8)) = 1) := by
  have c2 := class_one (Multiplicative (ZMod 2))
  have d8 := d8_class
  have := d8.1
  have hG := prod_class c2 d8
  have card8 : Nat.card (DihedralGroup 8) = 16 := by rw [DihedralGroup.nat_card]
  have hr : orderOf (DihedralGroup.r 1 : DihedralGroup 8) = 8 := DihedralGroup.orderOf_r_one
  have hr2 : orderOf (DihedralGroup.r 2 : DihedralGroup 8) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]; decide
  refine ⟨?_, ⟨d8.2, ?_, ?_⟩, ?_, ?_⟩
  · intro G H N
    let e : DihedralGroup 8 ≃* H := MonoidHom.ofInjective
      (f := MonoidHom.inr (Multiplicative (ZMod 2)) (DihedralGroup 8))
      (fun a b h => (Prod.ext_iff.1 h).2)
    let q : G ⧸ N ≃* DihedralGroup 8 :=
      QuotientGroup.quotientKerEquivOfSurjective _ Prod.snd_surjective
    have transport : ∀ {K : Type} [Group K] (f : DihedralGroup 8 ≃* K),
        Group.nilpotencyClass K = 3 := by
      intro K _ f
      have : Group.IsNilpotent K := nilpotent_of_mulEquiv f
      apply le_antisymm
      · exact (nilpotencyClass_le_of_surjective f.toMonoidHom f.surjective).trans d8.2.le
      · have : Group.IsNilpotent K := nilpotent_of_mulEquiv f
        have := nilpotencyClass_le_of_surjective f.symm.toMonoidHom f.symm.surjective
        omega
    refine ⟨hG.2, fun h => ?_, transport e, fun h => ?_, inferInstance, ⟨q⟩, transport q.symm⟩
    · have : (Multiplicative.ofAdd (1 : ZMod 2), (1 : DihedralGroup 8)) ∈ H := h ▸ mem_top _
      obtain ⟨y, hy⟩ := this
      have := (Prod.ext_iff.1 hy).1
      exact absurd (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 from this) (by decide)
    · have : (Multiplicative.ofAdd (1 : ZMod 2), (1 : DihedralGroup 8)) ∈ N := rfl
      rw [h, mem_bot, Prod.ext_iff] at this
      exact absurd this.1 (by decide)
  · intro H hH
    refine (class_le_two_of_card_dvd_eight H ?_).2
    have h1 := card_subgroup_dvd_card H
    rw [card8] at h1
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow (m := 4) Nat.prime_two).1 h1
    have : k ≠ 4 := by
      rintro rfl
      exact hH (eq_top_of_card_eq H (by rw [e, card8]; norm_num))
    rw [e]; exact pow_dvd_pow 2 (show k ≤ 3 by omega)
  · intro N _ hN
    refine (class_le_two_of_card_dvd_eight _ ?_).2
    have h1 := card_eq_card_quotient_mul_card_subgroup N
    rw [card8] at h1
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow (m := 4) Nat.prime_two).1
      (show Nat.card (DihedralGroup 8 ⧸ N) ∣ 2 ^ 4 from ⟨_, h1⟩)
    have : k ≠ 4 := by
      rintro rfl
      apply hN
      rw [e] at h1
      exact card_eq_one.1 (by omega)
    rw [e]; exact pow_dvd_pow 2 (show k ≤ 3 by omega)
  · intro H
    have hc : Nat.card H = 8 := by rw [Nat.card_zpowers, hr]
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine ⟨fun h => ?_, class_one H⟩
    rw [h, card_top, card8] at hc
    omega
  · have hn : (zpowers (DihedralGroup.r 2 : DihedralGroup 8)).Normal := by
      refine ⟨fun a ha g => ?_⟩
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 ha
      rw [← conj_zpow]
      have : g * DihedralGroup.r 2 * g⁻¹ = DihedralGroup.r 2 ∨
          g * DihedralGroup.r 2 * g⁻¹ = (DihedralGroup.r 2)⁻¹ := by revert g; decide
      rcases this with h | h <;> rw [h]
      · exact zpow_mem (mem_zpowers _) _
      · exact zpow_mem (inv_mem (mem_zpowers _)) _
    have hc : Nat.card (DihedralGroup 8 ⧸ zpowers (DihedralGroup.r 2 : DihedralGroup 8)) = 2 ^ 2 := by
      have h1 := card_eq_card_quotient_mul_card_subgroup (zpowers (DihedralGroup.r 2 : DihedralGroup 8))
      rw [card8, Nat.card_zpowers, hr2] at h1
      omega
    refine ⟨hn, fun h => ?_, abelian_class_one_of_card _ 2 hc⟩
    rw [zpowers_eq_bot] at h
    rw [h, orderOf_one] at hr2
    omega

/-! ### Exercise 3 -/

theorem lcs_le_upper {G : Type*} [Group G] {i d : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries d ≤ upperCentralSeries G i) :
    ∀ j ≤ i, (⊤ : Subgroup G).lowerCentralSeries (d + j) ≤ upperCentralSeries G (i - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using h
  | succ j ih =>
    intro hj
    rw [← add_assoc, lowerCentralSeries_succ]
    have e : i - j = (i - (j + 1)) + 1 := by omega
    refine (commutator_mono (e ▸ ih (by omega)) le_rfl).trans ?_
    exact commutator_upperCentralSeries_top_le G _

theorem class_bound {G : Type*} [Group G] (i : ℕ) (N : Subgroup G) [N.Normal]
    (hN : N ≤ upperCentralSeries G i) [hq : Group.IsNilpotent (G ⧸ N)] :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ Group.nilpotencyClass (G ⧸ N) + i := by
  have h1 : (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass (G ⧸ N)) ≤ N := by
    intro x hx
    have h' : QuotientGroup.mk' N x ∈
        (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (Group.nilpotencyClass (G ⧸ N)) := by
      rw [← map_top_of_surjective _ (QuotientGroup.mk'_surjective N), ← map_lowerCentralSeries]
      exact mem_map_of_mem (QuotientGroup.mk' N) hx
    rw [lowerCentralSeries_nilpotencyClass, mem_bot] at h'
    exact (QuotientGroup.eq_one_iff x).1 h'
  have h2 := lcs_le_upper (h1.trans hN) i le_rfl
  rw [Nat.sub_self, upperCentralSeries_zero, le_bot_iff] at h2
  have hn : Group.IsNilpotent G := nilpotent_iff_lowerCentralSeries.2 ⟨_, h2⟩
  exact ⟨hn, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h2⟩

/-- x.grp.nilpotent.nilpotent-groups.03.solution -/
theorem nilpotent03 (G : Type*) [Group G] (i : ℕ) :
    (Group.IsNilpotent G ↔ Group.IsNilpotent (G ⧸ upperCentralSeries G i)) ∧
    (Group.IsNilpotent G →
      Group.nilpotencyClass G ≤ Group.nilpotencyClass (G ⧸ upperCentralSeries G i) + i) ∧
    (∀ (N : Subgroup G) [N.Normal], N ≤ upperCentralSeries G i → Group.IsNilpotent (G ⧸ N) →
      ∀ d, Group.nilpotencyClass (G ⧸ N) = d →
        Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ d + i) := by
  refine ⟨⟨fun h => nilpotent_quotient_of_nilpotent _, fun h => (class_bound i _ le_rfl).1⟩,
    fun h => ?_, fun N _ hN h d hd => hd ▸ class_bound i N hN⟩
  exact (class_bound i (upperCentralSeries G i) le_rfl).2

/-! ### Exercise 4 -/

theorem product_class_le {ι : Type*} (K : ι → Type*) [∀ i, Group (K i)] (c : ℕ)
    [∀ i, Group.IsNilpotent (K i)] (h : ∀ i, Group.nilpotencyClass (K i) ≤ c) :
    Group.IsNilpotent (∀ i, K i) ∧ Group.nilpotencyClass (∀ i, K i) ≤ c := by
  have hn := Group.isNilpotent_pi_of_bounded_class c h
  refine ⟨hn, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 ?_⟩
  refine eq_bot_iff.2 <| (top_lowerCentralSeries_pi_le _).trans ?_
  rw [le_bot_iff, pi_eq_bot_iff]
  exact fun i => lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (h i)

/-- The restricted direct product of the dihedral groups `D_{2^(m+1)}`. -/
def DSum : Subgroup (∀ m : ℕ, DihedralGroup (2 ^ (m + 1))) where
  carrier := {f | ∃ M, ∀ m, M ≤ m → f m = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, fun m hm => by
      rw [Pi.mul_apply, hM m (le_trans (le_max_left _ _) hm),
        hN m (le_trans (le_max_right _ _) hm), one_mul]⟩
  inv_mem' := by
    rintro a ⟨M, hM⟩
    exact ⟨M, fun m hm => by rw [Pi.inv_apply, hM m hm, inv_one]⟩

def below (M : ℕ) : Subgroup (∀ m : ℕ, DihedralGroup (2 ^ (m + 1))) where
  carrier := {f | ∀ m, M ≤ m → f m = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun ha hb m hm => by rw [Pi.mul_apply, ha m hm, hb m hm, one_mul]
  inv_mem' := fun ha m hm => by rw [Pi.inv_apply, ha m hm, inv_one]

theorem nil_of_injective {G H : Type*} [Group G] [Group H] [Group.IsNilpotent H] (f : G →* H)
    (hf : Function.Injective f) : Group.IsNilpotent G :=
  isNilpotent_of_ker_le_center f (by rw [(MonoidHom.ker_eq_bot_iff f).2 hf]; exact bot_le)

theorem below_nilpotent (M : ℕ) : Group.IsNilpotent (below M) := by
  have : ∀ m : Fin M, Group.IsNilpotent (DihedralGroup (2 ^ (m.1 + 1))) := fun m =>
    (Nilpotent.DihedralLowerSeries.class_dihedral (by omega)).1
  let f : below M →* (∀ m : Fin M, DihedralGroup (2 ^ (m.1 + 1))) :=
    { toFun := fun x m => x.1 m.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine nil_of_injective f fun a b h => Subtype.ext (funext fun m => ?_)
  by_cases hm : m < M
  · exact congrFun h ⟨m, hm⟩
  · rw [a.2 m (by omega), b.2 m (by omega)]

theorem dsum_fg (H : Subgroup DSum) (hH : H.FG) : Group.IsNilpotent H := by
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff H).1 hH
  lift S to Finset DSum using hS
  have hM : ∀ x : DSum, ∃ M, x.1 ∈ below M := fun x => x.2
  choose M hM using hM
  let N := S.sup M
  have hle : closure (S : Set DSum) ≤ (below N).comap DSum.subtype := by
    rw [closure_le]
    intro x hx m hm
    exact hM x m (le_trans (Finset.le_sup hx) hm)
  have := below_nilpotent N
  let f : closure (S : Set DSum) →* below N :=
    { toFun := fun x => ⟨x.1.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine nil_of_injective f fun a b h => ?_
  exact Subtype.ext (Subtype.ext (by exact congrArg (fun z : below N => z.1) h))

theorem dsum_not_nilpotent : ¬ Group.IsNilpotent DSum := by
  intro h
  let n := Group.nilpotencyClass DSum
  have hc := Nilpotent.DihedralLowerSeries.class_dihedral (k := n + 1) (by omega)
  let f : DihedralGroup (2 ^ (n + 1)) →* DSum :=
    (MonoidHom.mulSingle (fun m : ℕ => DihedralGroup (2 ^ (m + 1))) n).codRestrict DSum
      (fun x => ⟨n + 1, fun m hm => by
        rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne (by omega)]⟩)
  have hf : Function.Injective f := fun a b hab =>
    Pi.mulSingle_injective (M := fun m : ℕ => DihedralGroup (2 ^ (m + 1))) n
      (congrArg Subtype.val hab)
  have h0 : (⊤ : Subgroup (DihedralGroup (2 ^ (n + 1)))).lowerCentralSeries n = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 := mem_map_of_mem f hx
    rw [map_lowerCentralSeries] at h1
    have h2 := lowerCentralSeries_mono n (le_top : (⊤ : Subgroup _).map f ≤ ⊤) h1
    change f x ∈ (⊤ : Subgroup DSum).lowerCentralSeries (Group.nilpotencyClass DSum) at h2
    rw [lowerCentralSeries_nilpotencyClass, mem_bot] at h2
    exact hf (h2.trans (map_one f).symm)
  have := hc.1
  have h3 := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h0
  have h4 := hc.2
  omega

/-- x.grp.nilpotent.nilpotent-groups.04.solution -/
theorem nilpotent04 :
    -- (a) is false
    (∃ (G : Type) (_ : Group G) (H : Subgroup G), Group.IsNilpotent G ∧
      Group.nilpotencyClass H = Group.nilpotencyClass G ∧ H ≠ ⊤) ∧
    -- (b) is true, class 2
    (Group.IsNilpotent (ℕ → DihedralGroup 4) ∧
      Group.nilpotencyClass (ℕ → DihedralGroup 4) = 2) ∧
    -- the general bound
    (∀ (ι : Type*) (K : ι → Type*) [∀ i, Group (K i)] (c : ℕ) [∀ i, Group.IsNilpotent (K i)],
      (∀ i, Group.nilpotencyClass (K i) ≤ c) →
      Group.IsNilpotent (∀ i, K i) ∧ Group.nilpotencyClass (∀ i, K i) ≤ c) ∧
    -- (c) is false
    (∃ (G : Type) (_ : Group G), (∀ H : Subgroup G, H.FG → Group.IsNilpotent H) ∧
      ¬ Group.IsNilpotent G) ∧
    -- (d) is true
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G], Group.nilpotencyClass G = 2 →
      IsMulCommutative (_root_.commutator G)) := by
  refine ⟨?_, ?_, fun ι K _ c _ h => product_class_le K c h,
    ⟨DSum, inferInstance, dsum_fg, dsum_not_nilpotent⟩, fun G _ _ h => ?_⟩
  · have h := nilpotent02.1
    have hG := prod_class (class_one (Multiplicative (ZMod 2))) d8_class
    exact ⟨_, inferInstance, _, hG.1, h.2.2.1.trans h.1.symm, h.2.1⟩
  · have := d4_class.1
    obtain ⟨hn, hle⟩ := product_class_le (fun _ : ℕ => DihedralGroup 4) 2
      (fun _ => d4_class.2.le)
    refine ⟨hn, le_antisymm hle ?_⟩
    have := nilpotencyClass_le_of_surjective (Pi.evalMonoidHom (fun _ : ℕ => DihedralGroup 4) 0)
      (Function.surjective_eval 0)
    rwa [d4_class.2] at this
  · have h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
      lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 h.le
    have hc : _root_.commutator G ≤ center G := by
      rw [← commutator_top_right_eq_bot_iff_le_center, ← h2,
        lowerCentralSeries_succ, top_lowerCentralSeries_one]
    exact ⟨⟨fun a b => Subtype.ext (mem_center_iff.1 (hc b.2) a.1)⟩⟩

/-! ### Exercise 5 -/

/-- x.grp.nilpotent.nilpotent-groups.05.solution -/
theorem nilpotent05 :
    -- (a)
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (M : Subgroup G) [M.Normal], M ≠ ⊥ →
      (∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M) →
      M ≤ center G ∧ (Nat.card M).Prime) ∧
    -- (b)
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (H : Type*) [Group H] (f : G →* H),
      Set.InjOn f (center G) → Function.Injective f) ∧
    -- (c)
    (Group.IsNilpotent (Multiplicative ℤ) ∧
      ∀ M : Subgroup (Multiplicative ℤ), M.Normal → M ≠ ⊥ →
        ∃ N : Subgroup (Multiplicative ℤ), N.Normal ∧ N ≤ M ∧ N ≠ ⊥ ∧ N ≠ M) ∧
    -- existence in finite groups
    (∀ (G : Type*) [Group G] [Finite G] [Nontrivial G], ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧
      ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M) ∧
    -- (d)
    (Set.InjOn (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) (center (Equiv.Perm (Fin 3))) ∧
      ¬ Function.Injective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ)) := by
  refine ⟨?_, ?_, ⟨inferInstance, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ _ M _ hM hmin
    have hz : M ≤ center G := by
      have h1 := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
      rcases hmin (M ⊓ center G) inferInstance inf_le_left with h | h
      · exact absurd h h1
      · exact inf_eq_left.1 h
    refine ⟨hz, ?_⟩
    have central : ∀ N : Subgroup G, N ≤ M → N = ⊥ ∨ N = M := fun N hN =>
      hmin N ⟨fun a ha g => by
        rwa [mem_center_iff.1 (hz (hN ha)) g, mul_inv_cancel_right]⟩ hN
    obtain ⟨x, hx, hx1⟩ := M.bot_or_exists_ne_one.resolve_left hM
    have gen : zpowers x = M := (central _ (zpowers_le.2 hx)).resolve_left
      (fun h => hx1 (zpowers_eq_bot.1 h))
    have key : ∀ k : ℕ, x ^ k ≠ 1 → ∃ j : ℤ, x ^ ((k : ℤ) * j - 1) = 1 := by
      intro k hk
      have h1 : zpowers (x ^ k) = M := (central _ (zpowers_le.2 (pow_mem hx k))).resolve_left
        (fun h => hk (zpowers_eq_bot.1 h))
      obtain ⟨j, hj⟩ := mem_zpowers_iff.1 (h1 ▸ hx)
      exact ⟨j, by rw [zpow_sub, zpow_mul, zpow_natCast, hj, zpow_one, mul_inv_cancel]⟩
    have hfin : orderOf x ≠ 0 := by
      intro h0
      rw [orderOf_eq_zero_iff'] at h0
      obtain ⟨j, hj⟩ := key 2 (h0 2 (by norm_num))
      have : IsOfFinOrder x := isOfFinOrder_iff_zpow_eq_one.2 ⟨_, by omega, hj⟩
      obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 this
      exact h0 n hn e
    have h1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.1 h)
    rw [← gen, Nat.card_zpowers]
    let p := (orderOf x).minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpd : p ∣ orderOf x := Nat.minFac_dvd _
    by_cases hxp : x ^ p = 1
    · have := (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hxp)
      rcases this with h | h
      · exact absurd h h1
      · rw [h]; exact hp
    · obtain ⟨j, hj⟩ := key p hxp
      have h2 := orderOf_dvd_iff_zpow_eq_one.2 hj
      have h3 : (p : ℤ) ∣ (p : ℤ) * j - 1 := (Int.natCast_dvd_natCast.2 hpd).trans h2
      have h4 : (p : ℤ) ∣ 1 := (dvd_sub_right (dvd_mul_right _ _)).1 h3
      have : p ∣ 1 := by exact_mod_cast h4
      exact absurd (Nat.dvd_one.1 this) hp.one_lt.ne'
  · intro G _ _ H _ f hf
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra h
    apply Group.IsNilpotent.inf_center_ne_bot_of_normal h
    rw [eq_bot_iff]
    intro x hx
    exact hf hx.2 (one_mem _) (by rw [map_one]; exact hx.1)
  · intro M _ hM
    obtain ⟨x, hx, hx1⟩ := M.bot_or_exists_ne_one.resolve_left hM
    have hn : x.toAdd ≠ 0 := hx1
    refine ⟨zpowers (x ^ 2), inferInstance, zpowers_le.2 (pow_mem hx 2), ?_, fun h => ?_⟩
    · rw [Ne, zpowers_eq_bot]
      intro h
      have := congrArg Multiplicative.toAdd h
      rw [toAdd_pow, toAdd_one, two_nsmul] at this
      omega
    -- `x` is not in the subgroup of squares it generates
    · obtain ⟨j, hj⟩ := mem_zpowers_iff.1 (h ▸ hx)
      have := congrArg Multiplicative.toAdd hj
      rw [toAdd_zpow, toAdd_pow, smul_eq_mul, nsmul_eq_mul] at this
      have h2 : (j * 2 - 1) * x.toAdd = 0 := by push_cast at this; linear_combination this
      rcases mul_eq_zero.1 h2 with h3 | h3
      · omega
      · exact hn h3
  · intro G _ _ _
    obtain ⟨M, hM, hmin⟩ := Set.exists_min_image {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
      (fun N => Nat.card N) (Set.toFinite _) ⟨⊤, inferInstance, top_ne_bot⟩
    refine ⟨M, hM.1, hM.2, fun N hN hle => ?_⟩
    by_cases h : N = ⊥
    · exact Or.inl h
    · exact Or.inr (eq_of_le_of_card_ge hle (hmin N ⟨hN, h⟩))
  · rw [s3_center, coe_bot]
    exact Set.injOn_singleton _ _
  · intro h
    have := @h (finRotate 3) 1 (by rw [map_one]; decide)
    exact absurd this (by decide)

/-! ### Exercise 16 -/

theorem frattini_eq_bot_of {G : Type*} [Group G] (h : ∀ x ∈ frattini G, x = 1) :
    frattini G = ⊥ := (eq_bot_iff_forall _).2 h

/-- Data of one row of the table: `|G|`, `|Φ(G)|`, `d(G)` and a model of `G/Φ(G)`. -/
def Row (G : Type*) [Group G] [Finite G] (n f d : ℕ) (Q : Type*) [Group Q] : Prop :=
  Nat.card G = n ∧ Nat.card (frattini G) = f ∧ Group.rank G = d ∧
    Group.rank (G ⧸ frattini G) = d ∧ Nonempty (G ⧸ frattini G ≃* Q)

theorem row_bot {G : Type*} [Group G] [Finite G] {n d : ℕ} (hn : Nat.card G = n)
    (hf : frattini G = ⊥) (hd : Group.rank G = d) : Row G n 1 d G :=
  ⟨hn, by rw [hf, card_bot], hd, (rank_quotient_frattini G).trans hd,
    ⟨(QuotientGroup.quotientMulEquivOfEq hf).trans QuotientGroup.quotientBot⟩⟩

theorem row_quot {G Q : Type*} [Group G] [Finite G] [Group Q] {n f d : ℕ} (hn : Nat.card G = n)
    (hf : Nat.card (frattini G) = f) (hd : Group.rank G = d) (φ : G →* Q)
    (hs : Function.Surjective φ) (hk : φ.ker = frattini G) : Row G n f d Q :=
  ⟨hn, hf, hd, (rank_quotient_frattini G).trans hd,
    ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hs)⟩⟩

theorem normal_of_conj {G : Type*} [Group G] (z : G) (h : ∀ g : G, g * z * g⁻¹ = z ∨ g * z * g⁻¹ = z⁻¹) :
    (zpowers z).Normal := by
  refine ⟨fun a ha g => ?_⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 ha
  rw [← conj_zpow]
  rcases h g with h | h <;> rw [h]
  · exact zpow_mem (mem_zpowers _) _
  · exact zpow_mem (inv_mem (mem_zpowers _)) _

/-! The ten groups. -/

abbrev C (n : ℕ) := Multiplicative (ZMod n)

open Multiplicative (ofAdd)

theorem row_C12 : Row (C 12) 12 2 1 (C 6) := by
  have : Fact (1 < 12) := ⟨by norm_num⟩
  let z : C 12 := ofAdd 6
  have hf : frattini (C 12) = zpowers z := by
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ?_)
    · have h1 := frattini_mem (Finset.univ.filter fun g : C 12 => g ∈ ({ofAdd 0, ofAdd 2, ofAdd 4,
        ofAdd 6, ofAdd 8, ofAdd 10} : Finset (C 12))) (by decide) (by decide) 2 Nat.prime_two
        (by decide) hx
      have h2 := frattini_mem (Finset.univ.filter fun g : C 12 => g ∈ ({ofAdd 0, ofAdd 3, ofAdd 6,
        ofAdd 9} : Finset (C 12))) (by decide) (by decide) 3 Nat.prime_three (by decide) hx
      have : x = 1 ∨ x = z := by clear hx; revert h1 h2; revert x; decide
      rcases this with rfl | rfl
      exacts [one_mem _, mem_zpowers _]
    · exact mem_frattini_of_pow (ofAdd 3) z 2 inferInstance (Commute.all _ _) (by decide) (by decide)
  let φ : C 12 →* C 6 := (ZMod.castHom (show 6 ∣ 12 by norm_num) (ZMod 6)).toAddMonoidHom.toMultiplicative
  have mem : ∀ x : C 12, x ∈ zpowers z ↔ x = 1 ∨ x = z := by
    intro x
    have hz : orderOf z = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [← (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite z).mem_powers_iff_mem_range_orderOf, hz]
    simp [Finset.range_add_one, or_comm]
  refine row_quot (by simp) ?_ (rank_eq_one inferInstance) φ (by unfold Function.Surjective; decide) ?_
  · rw [hf, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  · rw [hf]; ext x; rw [MonoidHom.mem_ker, mem]; revert x; decide

theorem row_C18 : Row (C 18) 18 3 1 (C 6) := by
  have : Fact (1 < 18) := ⟨by norm_num⟩
  let z : C 18 := ofAdd 6
  have hz : orderOf z = 3 := orderOf_eq_prime (by decide) (by decide)
  have mem : ∀ x : C 18, x ∈ zpowers z ↔ x = 1 ∨ x = z ∨ x = z ^ 2 := by
    intro x
    rw [← (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite z).mem_powers_iff_mem_range_orderOf, hz]
    simp [Finset.range_add_one, or_comm, or_assoc]
  have hf : frattini (C 18) = zpowers z := by
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ?_)
    · have h1 := frattini_mem (Finset.univ.filter fun g : C 18 => g ∈ ({ofAdd 0, ofAdd 2, ofAdd 4,
        ofAdd 6, ofAdd 8, ofAdd 10, ofAdd 12, ofAdd 14, ofAdd 16} : Finset (C 18))) (by decide)
        (by decide) 2 Nat.prime_two (by decide) hx
      have h2 := frattini_mem (Finset.univ.filter fun g : C 18 => g ∈ ({ofAdd 0, ofAdd 3, ofAdd 6,
        ofAdd 9, ofAdd 12, ofAdd 15} : Finset (C 18))) (by decide) (by decide) 3 Nat.prime_three
        (by decide) hx
      rw [mem]; clear hx; revert h1 h2; revert x; decide
    · exact mem_frattini_of_pow (ofAdd 2) z 3 inferInstance (Commute.all _ _) (by decide) (by decide)
  let φ : C 18 →* C 6 := (ZMod.castHom (show 6 ∣ 18 by norm_num) (ZMod 6)).toAddMonoidHom.toMultiplicative
  refine row_quot (by simp) ?_ (rank_eq_one inferInstance) φ (by unfold Function.Surjective; decide) ?_
  · rw [hf, Nat.card_zpowers, hz]
  · rw [hf]; ext x; rw [MonoidHom.mem_ker, mem]; revert x; decide

theorem row_C6C2 : Row (C 6 × C 2) 12 1 2 (C 6 × C 2) := by
  refine row_bot (by simp) (frattini_eq_bot_of fun x hx => ?_) ?_
  · have h1 := frattini_mem (Finset.univ.filter fun g : C 6 × C 2 => g.1 ^ 3 = 1) (by decide)
      (by decide) 2 Nat.prime_two (by decide) hx
    have h2 := frattini_mem (Finset.univ.filter fun g : C 6 × C 2 => g.2 = 1) (by decide)
      (by decide) 2 Nat.prime_two (by decide) hx
    have h3 := frattini_mem (Finset.univ.filter fun g : C 6 × C 2 => g.1 ^ 2 = 1) (by decide)
      (by decide) 3 Nat.prime_three (by decide) hx
    clear hx; revert h1 h2 h3; revert x; decide
  · exact rank_eq_two (ofAdd 1, 1) (1, ofAdd 1) 8 (by decide +kernel)
      (not_cyclic_of_exp 6 (by norm_num) (by simp) (by decide))

theorem row_C6C3 : Row (C 6 × C 3) 18 1 2 (C 6 × C 3) := by
  refine row_bot (by simp) (frattini_eq_bot_of fun x hx => ?_) ?_
  · have h1 := frattini_mem (Finset.univ.filter fun g : C 6 × C 3 => g.1 ^ 3 = 1) (by decide)
      (by decide) 2 Nat.prime_two (by decide) hx
    have h2 := frattini_mem (Finset.univ.filter fun g : C 6 × C 3 => g.2 = 1) (by decide)
      (by decide) 3 Nat.prime_three (by decide) hx
    have h3 := frattini_mem (Finset.univ.filter fun g : C 6 × C 3 => g.1 ^ 2 = 1) (by decide)
      (by decide) 3 Nat.prime_three (by decide) hx
    clear hx; revert h1 h2 h3; revert x; decide
  · exact rank_eq_two (ofAdd 1, 1) (1, ofAdd 1) 9 (by decide +kernel)
      (not_cyclic_of_exp 6 (by norm_num) (by simp) (by decide))

theorem not_cyclic_of_noncomm {G : Type*} [Group G] (h : ∃ a b : G, a * b ≠ b * a) :
    ¬ IsCyclic G := by
  intro hc
  obtain ⟨a, b, hab⟩ := h
  let := IsCyclic.commGroup (α := G)
  exact hab (mul_comm a b)

abbrev A4 := alternatingGroup (Fin 4)

theorem card_A4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

theorem row_A4 : Row A4 12 1 2 A4 := by
  let c : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
  let v : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
  have hc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
  have gen : ∀ x : A4, x * x = 1 → x ≠ 1 →
      (fun T : Finset A4 => T ∪ (T ×ˢ ({c, x} : Finset A4)).image fun q => q.1 * q.2)^[5] {1}
        = Finset.univ := by decide +kernel
  refine row_bot card_A4 (frattini_eq_bot_of fun x hx => ?_) ?_
  · have h1 := frattini_mem (Finset.univ.filter fun g : A4 => g * g = 1) (by decide)
      (by decide +kernel) 3 Nat.prime_three (by decide) hx
    rw [Finset.mem_filter] at h1
    by_contra hx1
    have htop : zpowers c ⊔ frattini A4 = ⊤ := by
      refine top_le_iff.1 (closure_pair_of_iterate _ _ (gen x h1.2 hx1) ▸ (closure_le _).2 ?_)
      intro y hy
      rw [Finset.coe_insert, Finset.coe_singleton] at hy
      rcases hy with rfl | rfl
      · exact Subgroup.mem_sup_left (mem_zpowers _)
      · exact Subgroup.mem_sup_right hx
    have h2 := congrArg (fun H : Subgroup A4 => Nat.card H) (frattini_nongenerating htop)
    rw [Nat.card_zpowers, hc, card_top, card_A4] at h2
    omega
  · exact rank_eq_two c v 5 (by decide +kernel) (not_cyclic_of_noncomm ⟨c, v, by decide⟩)

open DihedralGroup in
theorem row_D6 : Row (DihedralGroup 6) 12 1 2 (DihedralGroup 6) := by
  refine row_bot (by rw [nat_card]) (frattini_eq_bot_of fun x hx => ?_) ?_
  · have h1 := frattini_mem ({r 0, r 1, r 2, r 3, r 4, r 5} : Finset (DihedralGroup 6))
      (by decide) (by decide) 2 Nat.prime_two (by decide) hx
    have h2 := frattini_mem ({r 0, r 2, r 4, sr 0, sr 2, sr 4} : Finset (DihedralGroup 6))
      (by decide) (by decide) 2 Nat.prime_two (by decide) hx
    have h3 := frattini_mem ({r 0, r 3, sr 0, sr 3} : Finset (DihedralGroup 6))
      (by decide) (by decide) 3 Nat.prime_three (by decide) hx
    clear hx; revert h1 h2 h3; revert x; decide
  · exact rank_eq_two (r 1) (sr 0) 8 (by decide +kernel)
      (not_cyclic_of_noncomm ⟨r 1, sr 0, by decide⟩)

def c3 : Equiv.Perm (Fin 3) := finRotate 3
def s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def phiT : QuaternionGroup 3 →* Equiv.Perm (Fin 3) where
  toFun g := match g with
    | .a i => c3 ^ i.val
    | .xa i => s01 * c3 ^ i.val
  map_one' := by decide
  map_mul' := by decide

open QuaternionGroup in
theorem row_T : Row (QuaternionGroup 3) 12 2 2 (Equiv.Perm (Fin 3)) := by
  let z : QuaternionGroup 3 := a 3
  have hz : orderOf z = 2 := orderOf_eq_prime (by decide) (by decide)
  have mem : ∀ x, x ∈ zpowers z ↔ x = 1 ∨ x = z := by
    intro x
    rw [← (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite z).mem_powers_iff_mem_range_orderOf, hz]
    simp [Finset.range_add_one, or_comm]
  have hf : frattini (QuaternionGroup 3) = zpowers z := by
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ?_)
    · have h1 := frattini_mem ({a 0, a 1, a 2, a 3, a 4, a 5} : Finset (QuaternionGroup 3))
        (by decide) (by decide) 2 Nat.prime_two (by decide) hx
      have h2 := frattini_mem ({a 0, a 3, xa 0, xa 3} : Finset (QuaternionGroup 3))
        (by decide) (by decide) 3 Nat.prime_three (by decide) hx
      rw [mem]; clear hx; revert h1 h2; revert x; decide
    · exact mem_frattini_of_pow (xa 0) z 2 (normal_of_conj z (by decide)) (by unfold Commute SemiconjBy; decide)
        (by decide) (by decide)
  refine row_quot (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) ?_ ?_ phiT
    (by unfold Function.Surjective; decide +kernel) ?_
  · rw [hf, Nat.card_zpowers, hz]
  · exact rank_eq_two (a 2) (xa 0) 8 (by decide +kernel)
      (not_cyclic_of_noncomm ⟨a 1, xa 0, by decide⟩)
  · rw [hf]; ext x; rw [MonoidHom.mem_ker, mem]; revert x; decide

/-- `T` is the group of the exercise: `a` of order 3 and `b` of order 4 with `b a b⁻¹ = a⁻¹`
generate it, and its order is 12. -/
theorem T_presentation : ∃ a b : QuaternionGroup 3, orderOf a = 3 ∧ orderOf b = 4 ∧
    b * a * b⁻¹ = a⁻¹ ∧ closure ({a, b} : Set (QuaternionGroup 3)) = ⊤ := by
  refine ⟨.a 2, .xa 0, orderOf_eq_prime (by decide) (by decide), QuaternionGroup.orderOf_xa 0,
    by decide, ?_⟩
  have := closure_pair_of_iterate ({.a 2, .xa 0} : Finset (QuaternionGroup 3)) 8 (by decide +kernel)
  simpa using this

def phiD : DihedralGroup 9 →* Equiv.Perm (Fin 3) where
  toFun g := match g with
    | .r i => c3 ^ i.val
    | .sr i => s01 * c3 ^ i.val
  map_one' := by decide
  map_mul' := by decide

open DihedralGroup in
theorem row_D9 : Row (DihedralGroup 9) 18 3 2 (Equiv.Perm (Fin 3)) := by
  let z : DihedralGroup 9 := r 3
  have hz : orderOf z = 3 := orderOf_eq_prime (by decide) (by decide)
  have mem : ∀ x, x ∈ zpowers z ↔ x = 1 ∨ x = z ∨ x = z ^ 2 := by
    intro x
    rw [← (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite z).mem_powers_iff_mem_range_orderOf, hz]
    simp [Finset.range_add_one, or_comm, or_assoc]
  have hf : frattini (DihedralGroup 9) = zpowers z := by
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ?_)
    · have h1 := frattini_mem ({r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8} :
        Finset (DihedralGroup 9)) (by decide) (by decide) 2 Nat.prime_two (by decide) hx
      have h2 := frattini_mem ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9))
        (by decide) (by decide) 3 Nat.prime_three (by decide) hx
      rw [mem]; clear hx; revert h1 h2; revert x; decide
    · exact mem_frattini_of_pow (r 1) z 3 (normal_of_conj z (by decide)) (by unfold Commute SemiconjBy; decide)
        (by decide) (by decide)
  refine row_quot (by rw [nat_card]) ?_ ?_ phiD (by unfold Function.Surjective; decide +kernel) ?_
  · rw [hf, Nat.card_zpowers, hz]
  · exact rank_eq_two (r 1) (sr 0) 9 (by decide +kernel)
      (not_cyclic_of_noncomm ⟨r 1, sr 0, by decide⟩)
  · rw [hf]; ext x; rw [MonoidHom.mem_ker, mem]; revert x; decide

theorem row_S3C3 : Row (Equiv.Perm (Fin 3) × C 3) 18 1 2 (Equiv.Perm (Fin 3) × C 3) := by
  have hn : Nat.card (Equiv.Perm (Fin 3) × C 3) = 18 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine row_bot hn (frattini_eq_bot_of fun x hx => ?_) ?_
  · have h1 := frattini_mem (Finset.univ.filter fun g : Equiv.Perm (Fin 3) × C 3 =>
      Equiv.Perm.sign g.1 = 1) (by decide) (by decide +kernel) 2 Nat.prime_two (by decide) hx
    have h2 := frattini_mem (Finset.univ.filter fun g : Equiv.Perm (Fin 3) × C 3 =>
      g.1 = 1 ∨ g.1 = s01) (by decide) (by decide +kernel) 3 Nat.prime_three (by decide) hx
    have h3 := frattini_mem (Finset.univ.filter fun g : Equiv.Perm (Fin 3) × C 3 => g.2 = 1)
      (by decide) (by decide +kernel) 3 Nat.prime_three (by decide) hx
    clear hx; revert h1 h2 h3; revert x; decide
  · exact rank_eq_two (s01, ofAdd 1) (c3, 1) 10 (by decide +kernel)
      (not_cyclic_of_noncomm ⟨(s01, 1), (c3, 1), by decide⟩)

abbrev V := C 3 × C 3

def act : C 2 →* MulAut V where
  toFun t := if t = 1 then 1 else MulEquiv.inv V
  map_one' := rfl
  map_mul' := by
    intro a b
    refine MulEquiv.ext fun v => ?_
    revert a b v; decide

/-- `E = (C₃ × C₃) ⋊ C₂`, the element of order 2 inverting. -/
abbrev E := V ⋊[act] C 2

instance : DecidableEq E := Equiv.decidableEq SemidirectProduct.equivProd

instance : Fintype E := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

theorem card_E : Nat.card E = 18 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod]
  simp

def cover (f1 f2 c : ZMod 3) : Finset E :=
  Finset.univ.filter fun g =>
    f1 * g.left.1.toAdd + f2 * g.left.2.toAdd = if g.right = 1 then 0 else c

theorem cover_mul (f1 f2 c : ZMod 3) : ∀ a ∈ cover f1 f2 c, ∀ b ∈ cover f1 f2 c,
    a * b ∈ cover f1 f2 c := by
  revert f1 f2 c; decide +kernel

theorem cover_pair (x y : E) : ∃ f1 f2 c : ZMod 3, (∃ g : E, g ∉ cover f1 f2 c) ∧
    (1 : E) ∈ cover f1 f2 c ∧ x ∈ cover f1 f2 c ∧ y ∈ cover f1 f2 c := by
  revert x y; decide +kernel

theorem rank_E : Group.rank E = 3 := by
  apply le_antisymm
  · let S : Finset E := {⟨(ofAdd 1, 1), 1⟩, ⟨(1, ofAdd 1), 1⟩, ⟨1, ofAdd 1⟩}
    exact (Group.rank_le (S := S) (closure_pair_of_iterate S 8 (by decide +kernel))).trans
      Finset.card_le_three
  · by_contra h
    obtain ⟨S, hS, ht⟩ := Group.rank_spec E
    have : ∃ x y : E, S ⊆ {x, y} := by
      have h2 : S.card ≤ 2 := by omega
      rcases Nat.lt_or_ge S.card 2 with h1 | h1
      · rcases Finset.card_le_one_iff_subset_singleton.1 (show S.card ≤ 1 by omega) with ⟨a, ha⟩
        exact ⟨a, a, ha.trans (by simp)⟩
      · obtain ⟨a, b, -, e⟩ := Finset.card_eq_two.1 (le_antisymm h2 h1)
        exact ⟨a, b, e.le⟩
    obtain ⟨x, y, hxy⟩ := this
    obtain ⟨f1, f2, c, ⟨g, hg⟩, h1, hx, hy⟩ := cover_pair x y
    have hpow : ∀ a ∈ cover f1 f2 c, ∀ n : ℕ, a ^ n ∈ cover f1 f2 c := by
      intro a ha n
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih => rw [pow_succ]; exact cover_mul _ _ _ _ ih _ ha
    let K : Subgroup E :=
      { carrier := cover f1 f2 c
        one_mem' := h1
        mul_mem' := fun ha hb => cover_mul _ _ _ _ ha _ hb
        inv_mem' := fun {a} ha => by
          rw [inv_eq_of_mul_eq_one_right (b := a ^ (orderOf a - 1)) (by
            rw [mul_pow_sub_one (orderOf_pos a).ne', pow_orderOf_eq_one])]
          exact hpow a ha _ }
    have : closure (S : Set E) ≤ K := by
      rw [closure_le]
      intro z hz
      rcases Finset.mem_insert.1 (hxy hz) with rfl | hz'
      · exact hx
      · rw [Finset.mem_singleton.1 hz']; exact hy
    exact hg (this (ht ▸ mem_top g))

theorem row_E : Row E 18 1 3 E := by
  refine row_bot card_E (frattini_eq_bot_of fun x hx => ?_) rank_E
  have c18 : Fintype.card E = 18 := by rw [← Nat.card_eq_fintype_card, card_E]
  have h1 := frattini_mem (Finset.univ.filter fun g : E => g.right = 1) (by decide)
    (by decide +kernel) 2 Nat.prime_two (by rw [c18]; decide) hx
  have h2 := frattini_mem (Finset.univ.filter fun g : E => g.left.2 = 1) (by decide)
    (by decide +kernel) 3 Nat.prime_three (by rw [c18]; decide) hx
  have h3 := frattini_mem (Finset.univ.filter fun g : E => g.left.1 = 1) (by decide)
    (by decide +kernel) 3 Nat.prime_three (by rw [c18]; decide) hx
  clear hx; revert h1 h2 h3; revert x; decide +kernel

/-! The test on cyclic and dihedral groups. -/

theorem frattini_cyclic {G : Type*} [Group G] [Finite G] (g : G) (hg : zpowers g = ⊤) :
    frattini G = zpowers (g ^ ∏ p ∈ (Nat.card G).primeFactors, p) := by
  have : IsCyclic G := ⟨g, fun x => show x ∈ zpowers g from hg ▸ mem_top x⟩
  let := IsCyclic.commGroup (α := G)
  have ho : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, hg, card_top]
  have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have idx : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (zpowers (g ^ p)).index = p := by
    intro p hp hpd
    have h := card_mul_index (zpowers (g ^ p))
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (ho ▸ hpd), ho] at h
    refine Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hpd) hp.pos) ?_
    rw [h, Nat.div_mul_cancel hpd]
  have pdvd : ∀ p : ℕ, p ∣ Nat.card G → ∀ k : ℤ, g ^ k ∈ zpowers (g ^ p) → (p : ℤ) ∣ k := by
    intro p hpd k hk
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hk
    rw [← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, ho] at hj
    have h1 : (p : ℤ) ∣ k - p * j :=
      (Int.natCast_dvd_natCast.2 hpd).trans hj.dvd
    exact (dvd_sub_left (dvd_mul_right _ _)).1 h1
  apply le_antisymm
  · intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (show x ∈ zpowers g from hg ▸ mem_top x)
    have h1 : ∀ p ∈ (Nat.card G).primeFactors, p ∣ k.natAbs := by
      intro p hp
      obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
      refine Int.natCast_dvd.1 (pdvd p hpd k ?_)
      exact frattini_le_coatom (frattini_mem.isCoatom_of_prime_index (by rw [idx p hp hpd]; exact hp)) hx
    have h2 := Finset.prod_primes_dvd k.natAbs
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h1
    obtain ⟨j, hj⟩ := Int.natCast_dvd.2 h2
    exact mem_zpowers_iff.2 ⟨j, by rw [hj, zpow_mul, zpow_natCast]⟩
  · rw [zpowers_le, frattini, Order.radical, mem_iInf]
    intro M
    rw [mem_iInf]
    intro (hM : IsCoatom M)
    have hm1 : M.index ≠ 1 := fun h => hM.1 (index_eq_one.1 h)
    let p := M.index.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpd : p ∣ Nat.card G := (Nat.minFac_dvd _).trans M.index_dvd_card
    have hle : M ≤ zpowers (g ^ p) := by
      intro x hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (show x ∈ zpowers g from hg ▸ mem_top x)
      have hgen : zpowers (QuotientGroup.mk' M g) = ⊤ := by
        rw [← MonoidHom.map_zpowers, hg, map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
      have hord : orderOf (QuotientGroup.mk' M g) = M.index := by
        rw [← Nat.card_zpowers, hgen, card_top, index]
      have h1 : (QuotientGroup.mk' M g) ^ k = 1 := by
        rw [← map_zpow]; exact (QuotientGroup.eq_one_iff _).2 hx
      have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
      rw [hord] at h2
      obtain ⟨j, hj⟩ := (Int.natCast_dvd_natCast.2 (Nat.minFac_dvd M.index)).trans h2
      exact mem_zpowers_iff.2 ⟨j, by rw [hj, zpow_mul, zpow_natCast]⟩
    have hne : zpowers (g ^ p) ≠ ⊤ := fun h => by
      have := idx p hp hpd
      rw [h, index_top] at this
      exact hp.one_lt.ne this
    have he : M = zpowers (g ^ p) := by
      rcases hle.lt_or_eq with h | h
      · exact absurd (hM.2 _ h) hne
      · exact h
    rw [he]
    obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem (fun q => q)
      (Nat.mem_primeFactors.2 ⟨hp, hpd, hn0⟩)
    exact mem_zpowers_iff.2 ⟨j, by rw [hj, zpow_natCast, pow_mul]⟩

theorem index_frattini_cyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (frattini G).index = ∏ p ∈ (Nat.card G).primeFactors, p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hg' : zpowers g = ⊤ := eq_top_iff.2 fun x _ => hg x
  have ho : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, hg', card_top]
  have hr := Nat.prod_primeFactors_dvd (Nat.card G)
  have h := card_mul_index (frattini G)
  have r0 : (∏ p ∈ (Nat.card G).primeFactors, p) ≠ 0 :=
    fun e => Nat.card_pos.ne' (zero_dvd_iff.1 (e ▸ hr))
  rw [frattini_cyclic g hg', Nat.card_zpowers, orderOf_pow_of_dvd r0 (ho ▸ hr), ho] at h
  rw [frattini_cyclic g hg']
  refine Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hr)
    (Nat.pos_of_ne_zero r0)) ?_
  rw [h, Nat.div_mul_cancel hr]

open DihedralGroup in
theorem index_frattini_dihedral (n : ℕ) [NeZero n] :
    (frattini (DihedralGroup n)).index = 2 * ∏ p ∈ n.primeFactors, p := by
  let R : Subgroup (DihedralGroup n) := zpowers (r 1)
  have hRi : R.index = 2 := Nilpotent.DihedralLowerSeries.index_zpowers_r n
  have hRn : R.Normal := normal_of_index_eq_two hRi
  have hRc : Nat.card R = n := by rw [Nat.card_zpowers, orderOf_r_one]
  let g : R := ⟨r 1, mem_zpowers _⟩
  have hg : zpowers g = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 x.2
    exact mem_zpowers_iff.2 ⟨k, Subtype.ext (by simpa [g] using hk)⟩
  let m := ∏ p ∈ n.primeFactors, p
  have hm : m ∣ n := Nat.prod_primeFactors_dvd n
  have m0 : m ≠ 0 := fun e => NeZero.ne n (zero_dvd_iff.1 (e ▸ hm))
  have hf : frattini (DihedralGroup n) = zpowers (r 1 ^ m) := by
    apply le_antisymm
    · intro x hx
      have hxR : x ∈ R := frattini_le_coatom
        (frattini_mem.isCoatom_of_prime_index (hRi ▸ Nat.prime_two)) hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hxR
      have h1 : ∀ p ∈ n.primeFactors, p ∣ k.natAbs := by
        intro p hp
        obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
        have : Fact (1 < p) := ⟨hp.one_lt⟩
        have : NeZero p := ⟨hp.ne_zero⟩
        let c := ZMod.castHom hpd (ZMod p)
        let φ : DihedralGroup n →* DihedralGroup p :=
          { toFun := fun y => match y with
              | .r i => .r (c i)
              | .sr i => .sr (c i)
            map_one' := by
              show DihedralGroup.r (c 0) = DihedralGroup.r 0
              rw [map_zero]
            map_mul' := by
              rintro (i | i) (j | j)
              · show DihedralGroup.r (c (i + j)) = DihedralGroup.r (c i + c j)
                rw [map_add]
              · show DihedralGroup.sr (c (j - i)) = DihedralGroup.sr (c j - c i)
                rw [map_sub]
              · show DihedralGroup.sr (c (i + j)) = DihedralGroup.sr (c i + c j)
                rw [map_add]
              · show DihedralGroup.r (c (j - i)) = DihedralGroup.r (c j - c i)
                rw [map_sub] }
        have hφ : Function.Surjective φ := by
          rintro (i | i)
          · obtain ⟨j, hj⟩ := ZMod.castHom_surjective hpd i
            exact ⟨.r j, congrArg DihedralGroup.r hj⟩
          · obtain ⟨j, hj⟩ := ZMod.castHom_surjective hpd i
            exact ⟨.sr j, congrArg DihedralGroup.sr hj⟩
        have hK : (zpowers (sr 0 : DihedralGroup p)).index = p := by
          have h := card_mul_index (zpowers (sr 0 : DihedralGroup p))
          rw [Nat.card_zpowers, orderOf_sr, nat_card] at h
          omega
        have hco : IsCoatom ((zpowers (sr 0 : DihedralGroup p)).comap φ) :=
          frattini_mem.isCoatom_of_prime_index
            (by rw [index_comap_of_surjective _ hφ, hK]; exact hp)
        have h2 : φ (r 1 ^ k) ∈ zpowers (sr 0 : DihedralGroup p) := frattini_le_coatom hco hx
        have h3 : φ (r 1 ^ k) = r (k : ZMod p) := by
          rw [map_zpow]
          have : φ (r 1) = r 1 := congrArg DihedralGroup.r (map_one c)
          rw [this, r_one_zpow]
        rw [h3, ← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
          (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, orderOf_sr] at h2
        simp [Finset.range_add_one] at h2
        have h4 : (k : ZMod p) = 0 := by
          exact DihedralGroup.r.inj (h2.trans one_def)
        exact Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h4)
      have h2 := Finset.prod_primes_dvd k.natAbs
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h1
      obtain ⟨j, hj⟩ := Int.natCast_dvd.2 h2
      exact mem_zpowers_iff.2 ⟨j, by rw [hj, zpow_mul, zpow_natCast]⟩
    · have h1 := (Nilpotent.FrattiniOfNormalSubgroups.dedekindLawInTheNormalSubgroup.{0, 0}.1
        (DihedralGroup n)).2 R hRn
      rw [frattini_cyclic g hg, MonoidHom.map_zpowers, hRc, map_pow] at h1
      exact h1
  have h := card_mul_index (zpowers (r 1 ^ m : DihedralGroup n))
  rw [Nat.card_zpowers, orderOf_pow_of_dvd m0 (by rw [orderOf_r_one]; exact hm), orderOf_r_one,
    nat_card] at h
  rw [hf]
  refine Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hm)
    (Nat.pos_of_ne_zero m0)) ?_
  change n / m * _ = n / m * (2 * m)
  rw [h, mul_left_comm, Nat.div_mul_cancel hm]

/-- x.grp.nilpotent.frattini-subgroup.16.solution -/
theorem frattini16 :
    -- (a), (b): the table, with the identification of `G/Φ(G)`; `d(G/Φ(G)) = d(G)`
    (Row (C 12) 12 2 1 (C 6) ∧ Row (C 6 × C 2) 12 1 2 (C 6 × C 2) ∧ Row A4 12 1 2 A4 ∧
      Row (DihedralGroup 6) 12 1 2 (DihedralGroup 6) ∧
      Row (QuaternionGroup 3) 12 2 2 (Equiv.Perm (Fin 3)) ∧
      Row (C 18) 18 3 1 (C 6) ∧ Row (C 6 × C 3) 18 1 2 (C 6 × C 3) ∧
      Row (DihedralGroup 9) 18 3 2 (Equiv.Perm (Fin 3)) ∧
      Row (Equiv.Perm (Fin 3) × C 3) 18 1 2 (Equiv.Perm (Fin 3) × C 3) ∧ Row E 18 1 3 E) ∧
    -- the group `T`
    (∃ a b : QuaternionGroup 3, orderOf a = 3 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧
      closure ({a, b} : Set (QuaternionGroup 3)) = ⊤) ∧
    -- `d(G) = d(G/Φ(G))` in general
    (∀ (G : Type*) [Group G] [Finite G], Group.rank (G ⧸ frattini G) = Group.rank G) ∧
    -- (c): no
    (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      Nat.card (frattini G) = Nat.card (frattini H) → Group.rank G = Group.rank H) ∧
    -- (d): the conjecture, the two tests, and the abelian case
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      p ∣ (frattini G).index) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G],
      (frattini G).index = ∏ p ∈ (Nat.card G).primeFactors, p) ∧
    (∀ (n : ℕ) [NeZero n],
      (frattini (DihedralGroup n)).index = 2 * ∏ p ∈ n.primeFactors, p) ∧
    (∀ (G : Type*) [CommGroup G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      p ∣ (frattini G).index) := by
  refine ⟨⟨row_C12, row_C6C2, row_A4, row_D6, row_T, row_C18, row_C6C3, row_D9, row_S3C3, row_E⟩,
    T_presentation, fun G _ _ => rank_quotient_frattini G, fun h => ?_,
    fun G _ _ p hp hd => Astra.NilpotentGrpNilpotent1.Primes.certificate hp hd,
    fun G _ _ _ => index_frattini_cyclic G, fun n _ => index_frattini_dihedral n,
    fun G _ _ p hp hd => Astra.NilpotentGrpNilpotent1.Primes.certificate hp hd⟩
  have h1 := row_C12
  have h2 := row_T
  have := h (C 12) (QuaternionGroup 3) (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm)
  rw [h1.2.2.1, h2.2.2.1] at this
  omega

end Arche.Lessons.Sol.L6.B26
