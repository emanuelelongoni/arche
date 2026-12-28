import Mathlib
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Iso
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers
import Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification

/-!
Certificates for worked solutions: finite groups with cyclic Sylow subgroups, and the
normal p-complements of the groups of order 12.
-/

namespace Arche.Lessons.Sol.L5.B1

open Subgroup
open scoped commutatorElement Pointwise

universe u

/-! ### Cyclic groups -/

lemma cyc_exists (C : Type*) [Group C] [Finite C] [IsCyclic C] (d : ℕ) (hd : d ∣ Nat.card C) :
    ∃ H : Subgroup C, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  refine ⟨zpowers (g ^ (Nat.card C / d)), ?_⟩
  have h0 : Nat.card C ≠ 0 := Nat.card_pos.ne'
  rw [Nat.card_zpowers, orderOf_pow_of_dvd, hg, Nat.div_div_self hd h0]
  · exact (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd)
      (Nat.pos_of_dvd_of_pos hd Nat.card_pos)).ne'
  · rw [hg]; exact Nat.div_dvd_of_dvd hd

lemma cyc_unique {C : Type*} [Group C] [Finite C] [IsCyclic C] (H K : Subgroup C)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite C
  let d := Nat.card H
  have key : ∀ L : Subgroup C, Nat.card L = d →
      (L : Set C).toFinset = Finset.univ.filter (fun a : C => a ^ d = 1) := by
    intro L hL
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Set.mem_toFinset] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
      rw [hL] at this
      exact congrArg Subtype.val this
    · refine (IsCyclic.card_pow_eq_one_le (α := C) (n := d) Nat.card_pos).trans ?_
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact hL.ge
  have e := (key H rfl).trans (key K h.symm).symm
  exact SetLike.coe_injective (Set.toFinset_inj.mp e)

lemma sub_exists {G : Type*} [Group G] [Finite G] (A : Subgroup G) [IsCyclic A] (d : ℕ)
    (hd : d ∣ Nat.card A) : ∃ H : Subgroup G, H ≤ A ∧ Nat.card H = d := by
  obtain ⟨H, hH⟩ := cyc_exists A d hd
  exact ⟨H.map A.subtype, map_subtype_le H, by rw [card_map_of_injective A.subtype_injective, hH]⟩

lemma sub_unique {G : Type*} [Group G] [Finite G] (A H K : Subgroup G) [IsCyclic A]
    (hH : H ≤ A) (hK : K ≤ A) (h : Nat.card H = Nat.card K) : H = K := by
  have e := cyc_unique (H.subgroupOf A) (K.subgroupOf A) (by
    rw [Nat.card_congr (subgroupOfEquivOfLe hH).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hK).toEquiv, h])
  have := congrArg (Subgroup.map A.subtype) e
  rwa [map_subgroupOf_eq_of_le hH, map_subgroupOf_eq_of_le hK] at this

/-- A subgroup of a cyclic normal subgroup is normal. -/
lemma sub_normal {G : Type*} [Group G] [Finite G] (A H : Subgroup G) [IsCyclic A] [A.Normal]
    (hH : H ≤ A) : H.Normal := by
  refine ⟨fun h hh g => ?_⟩
  have : H.map (MulAut.conj g).toMonoidHom = H := by
    apply sub_unique A
    · rintro _ ⟨x, hx, rfl⟩
      exact (inferInstance : A.Normal).conj_mem x (hH hx) g
    · exact hH
    · exact card_map_of_injective (MulAut.conj g).injective
  rw [← this]
  exact ⟨h, hh, rfl⟩

lemma card_sup {G : Type*} [Group G] [Finite G] (N K : Subgroup G) [N.Normal]
    (h : (Nat.card N).Coprime (Nat.card K)) : Nat.card ↥(N ⊔ K) = Nat.card N * Nat.card K := by
  have dis : N.subgroupOf K = ⊥ := by
    rw [subgroupOf_eq_bot]
    exact disjoint_of_coprime_natCard h
  have r : N.relIndex (K ⊔ N) = Nat.card K := by
    rw [relIndex_sup_right, relIndex, dis, index_bot]
  rw [sup_comm] at r
  rw [← r, ← relIndex_bot_left, ← relIndex_bot_left N,
    relIndex_mul_relIndex ⊥ N (N ⊔ K) bot_le le_sup_left]

/-! ### x.grp.extensions.all-sylow-cyclic.10.solution -/

def PrimeSeries (G : Type u) [Group G] : Prop :=
  ∃ (t : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H t = ⊤ ∧ (∀ i, (H i).Normal) ∧
    ∀ i < t, H i ≤ H (i + 1) ∧ ((H i).relIndex (H (i + 1))).Prime

lemma orders (G : Type u) [Group G] [Finite G] [IsZGroup G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  have := IsZGroup.isCyclic_commutator G
  have cop := IsZGroup.coprime_commutator_index G
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime cop
  have eK : Group.Abelianization G ≃* K := hK.symm.QuotientMulEquiv
  have : IsCyclic K := isCyclic_of_surjective _ eK.surjective
  have nK : Nat.card K = (commutator G).index := hK.symm.index_eq_card.symm
  let m := Nat.card (commutator G)
  let d1 := d.gcd m
  have h1 : d1 ∣ m := Nat.gcd_dvd_right _ _
  have h2 : d / d1 ∣ Nat.card K := by
    rw [nK]
    have hm : 0 < d1 := Nat.gcd_pos_of_pos_right _ Nat.card_pos
    have c : (d / d1).Coprime (m / d1) := Nat.coprime_div_gcd_div_gcd hm
    have : d / d1 ∣ (m / d1) * (commutator G).index := by
      apply Nat.dvd_of_mul_dvd_mul_left hm
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc, Nat.mul_div_cancel' h1]
      rwa [(commutator G).card_mul_index]
    exact c.dvd_of_dvd_mul_left this
  obtain ⟨A1, le1, c1⟩ := sub_exists (commutator G) d1 h1
  obtain ⟨B2, le2, c2⟩ := sub_exists K (d / d1) h2
  have := sub_normal (commutator G) A1 le1
  refine ⟨A1 ⊔ B2, ?_⟩
  rw [card_sup, c1, c2, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  rw [c1, c2]
  exact (cop.coprime_dvd_left h1).coprime_dvd_right (nK ▸ h2)

lemma prime_normal (G : Type u) [Group G] [Finite G] [IsZGroup G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N).Prime := by
  have := IsZGroup.isCyclic_commutator G
  by_cases h : commutator G = ⊥
  · have p := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
    have := Fact.mk p
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) _ (Nat.minFac_dvd _)
    refine ⟨zpowers x, ⟨fun y hy g => ?_⟩, by rw [Nat.card_zpowers, hx]; exact p⟩
    have c : g * y = y * g := by
      have : ⁅g, y⁆ ∈ commutator G := commutator_mem_commutator (mem_top _) (mem_top _)
      rw [h, mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp this
    rwa [c, mul_inv_cancel_right]
  · have nt : Nontrivial (commutator G) := (nontrivial_iff_ne_bot _).mpr h
    have p := Nat.minFac_prime (Finite.one_lt_card (α := commutator G)).ne'
    have := Fact.mk p
    obtain ⟨N, le, c⟩ := sub_exists (commutator G) _ (Nat.minFac_dvd (Nat.card (commutator G)))
    exact ⟨N, sub_normal (commutator G) N le, c ▸ p⟩

lemma series : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [IsZGroup G], Nat.card G = n →
    PrimeSeries G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn
    by_cases hG : Nontrivial G
    · obtain ⟨N, nN, pN⟩ := prime_normal G
      have lt : Nat.card (G ⧸ N) < n := by
        rw [← hn, card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos pN.one_lt
      obtain ⟨t, K, k0, kt, kn, ks⟩ := ih _ lt (G ⧸ N) rfl
      let f := QuotientGroup.mk' N
      let H : ℕ → Subgroup G := fun i => Nat.casesOn i ⊥ (fun j => (K j).comap f)
      have H1 : H 1 = N := by
        change (K 0).comap f = N
        rw [k0, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      refine ⟨t + 1, H, rfl, ?_, ?_, ?_⟩
      · change (K t).comap f = ⊤
        rw [kt, comap_top]
      · rintro (_ | j)
        · change (⊥ : Subgroup G).Normal
          infer_instance
        · have := kn j
          change ((K j).comap f).Normal
          infer_instance
      · rintro (_ | j) hj
        · refine ⟨bot_le, ?_⟩
          change (relIndex ⊥ (H 1)).Prime
          rw [H1, relIndex_bot_left]
          exact pN
        · have h := ks j (by omega)
          refine ⟨comap_mono h.1, ?_⟩
          change (((K j).comap f).relIndex ((K (j+1)).comap f)).Prime
          rw [relIndex_comap, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
          exact h.2
    · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hG
      exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun _ => inferInstance,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- x.grp.extensions.all-sylow-cyclic.10.solution -/
theorem zgroup_orders_and_series (G : Type u) [Group G] [Finite G] [IsZGroup G] :
    (∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d) ∧ PrimeSeries G :=
  ⟨orders G, series _ G rfl⟩

/-! ### x.grp.extensions.all-sylow-cyclic.11.solution -/

section Flaw

variable {G : Type*} [Group G] [Finite G] {a b : G} {r : ℤ} {n : ℕ}

omit [Finite G] in
/-- Step (1). -/
lemma step1 (ha : commutator G = zpowers a)
    (hb : ∀ q : G ⧸ commutator G, q ∈ zpowers (QuotientGroup.mk' (commutator G) b)) (g : G) :
    ∃ i j : ℤ, g = a ^ i * b ^ j := by
  obtain ⟨j, hj⟩ := hb (QuotientGroup.mk' (commutator G) g)
  dsimp only at hj
  rw [← map_zpow, QuotientGroup.mk'_eq_mk'] at hj
  obtain ⟨z, hz, e⟩ := hj
  have hn : (commutator G).Normal := inferInstance
  have : g * (b ^ j)⁻¹ ∈ commutator G := by
    rw [← e]
    exact hn.conj_mem z hz _
  rw [ha] at this
  obtain ⟨i, hi⟩ := this
  exact ⟨i, j, by dsimp only at hi; rw [hi]; group⟩

/-- Step (2). -/
lemma step2 (ha : commutator G = zpowers a)
    (hb : ∀ q : G ⧸ commutator G, q ∈ zpowers (QuotientGroup.mk' (commutator G) b))
    (hr : b * a * b⁻¹ = a ^ r) :
    commutator G = zpowers (a ^ (r - 1)) ∧ Int.gcd (orderOf a) (r - 1) = 1 := by
  have : IsCyclic (commutator G) := by rw [ha]; infer_instance
  have le : zpowers (a ^ (r - 1)) ≤ commutator G := by
    rw [ha, zpowers_le]; exact zpow_mem (mem_zpowers a) _
  have N := sub_normal (commutator G) _ le
  let f := QuotientGroup.mk' (zpowers (a ^ (r - 1)))
  have comm : Commute (f b) (f a) := by
    have h1 : f (a ^ (r - 1)) = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_zpowers _)
    have h2 : f (a ^ r) = f a := by
      rw [show a ^ r = a ^ (r - 1) * a by rw [← zpow_add_one, sub_add_cancel], map_mul, h1,
        one_mul]
    rw [← hr, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  have ge : commutator G ≤ zpowers (a ^ (r - 1)) := by
    rw [commutator_def, commutator_le]
    intro x _ y _
    obtain ⟨i, j, rfl⟩ := step1 ha hb x
    obtain ⟨k, l, rfl⟩ := step1 ha hb y
    rw [← QuotientGroup.eq_one_iff (N := zpowers (a ^ (r - 1)))]
    change f ⁅a ^ i * b ^ j, a ^ k * b ^ l⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have c : ∀ i j k l : ℤ, Commute (f a ^ i * f b ^ j) (f a ^ k * f b ^ l) := by
      intro i j k l
      have ab : Commute (f a) (f b) := comm.symm
      exact Commute.mul_left
        (Commute.mul_right ((Commute.refl _).zpow_zpow _ _) (ab.zpow_zpow _ _))
        (Commute.mul_right (ab.symm.zpow_zpow _ _) ((Commute.refl _).zpow_zpow _ _))
    simpa only [map_mul, map_zpow] using (c i j k l).eq
  have eq := le_antisymm ge le
  refine ⟨eq, ?_⟩
  have m : a ∈ zpowers (a ^ (r - 1)) := by rw [← eq, ha]; exact mem_zpowers a
  obtain ⟨k, hk⟩ := m
  dsimp only at hk
  have : a ^ ((r - 1) * k) = a ^ (1 : ℤ) := by rw [zpow_mul, hk, zpow_one]
  have md := zpow_eq_zpow_iff_modEq.mp this
  obtain ⟨t, ht⟩ := md.dvd
  have c : IsCoprime (orderOf a : ℤ) (r - 1) := ⟨t, k, by linear_combination -ht⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp c

omit [Finite G] in
/-- Step (3). -/
lemma step3 (ha : commutator G = zpowers a) (hn : n = (commutator G).index)
    (hr : b * a * b⁻¹ = a ^ r) : r ^ n ≡ 1 [ZMOD (orderOf a : ℤ)] := by
  have mem : b ^ n ∈ zpowers a := by
    rw [← ha, hn]; exact pow_index_mem _ _
  obtain ⟨k, hk⟩ := mem
  dsimp only at hk
  have h1 : b ^ n * a * (b ^ n)⁻¹ = a := by
    rw [← hk, (Commute.zpow_self a k).eq, mul_inv_cancel_right]
  have h2 : ∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (r ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' b, show b * b ^ j * a * (b * b ^ j)⁻¹ =
          b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ by group, ih, ← conj_zpow, hr, ← zpow_mul,
        pow_succ' r]
  rw [h2] at h1
  exact zpow_eq_zpow_iff_modEq.mp (h1.trans (zpow_one a).symm)

end Flaw

/-- Step (5): the order of an element of (Z/p)ˣ divides p - 1, which p does not divide; so p
does not divide that order. -/
lemma step5 (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ) : orderOf x ∣ p - 1 ∧ ¬ p ∣ orderOf x := by
  have hp : p.Prime := Fact.out
  have d : orderOf x ∣ p - 1 := by
    rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard x
  refine ⟨d, fun h => ?_⟩
  have h1 := hp.one_lt
  have := Nat.le_of_dvd (by omega) (h.trans d)
  omega

open Equiv in
/-- x.grp.extensions.all-sylow-cyclic.11.solution -/
theorem which_step_is_wrong :
    (∀ (G : Type u) [Group G] [Finite G] (a b : G) (r : ℤ),
      commutator G = zpowers a →
      (∀ q : G ⧸ commutator G, q ∈ zpowers (QuotientGroup.mk' (commutator G) b)) →
      b * a * b⁻¹ = a ^ r →
      (∀ g : G, ∃ i j : ℤ, g = a ^ i * b ^ j) ∧
      (commutator G = zpowers (a ^ (r - 1)) ∧ Int.gcd (orderOf a) (r - 1) = 1) ∧
      r ^ (commutator G).index ≡ 1 [ZMOD (orderOf a : ℤ)]) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ), orderOf x ∣ p - 1 ∧ ¬ p ∣ orderOf x) ∧
    (∃ (a b : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)),
      let G := Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)
      commutator G = zpowers a ∧
      (∀ q : G ⧸ commutator G, q ∈ zpowers (QuotientGroup.mk' (commutator G) b)) ∧
      Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.Fits 3 6 2 a b ∧
      Nat.card (commutator G) = 3 ∧ IsCyclic (G ⧸ commutator G) ∧
      (commutator G).index = 6 ∧
      orderOf (2 : ZMod 3) = 2 ∧ ¬ 3 ∣ orderOf (2 : ZMod 3) ∧ Nat.gcd 3 6 = 3) := by
  refine ⟨fun G _ _ a b r ha hb hr => ⟨step1 ha hb, step2 ha hb hr, step3 ha rfl hr⟩,
    fun p _ x => step5 p x, ?_⟩
  let G := Multiplicative (ZMod 3) × Perm (Fin 3)
  let a : G := (1, swap 0 1 * swap 1 2)
  let b : G := (Multiplicative.ofAdd 1, swap 0 1)
  have rel : Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.Rel 3 6 2 a b :=
    ⟨by decide, by decide, by rw [zpow_ofNat]; decide⟩
  have cardG : Nat.card G = 3 * 6 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have sur : ∀ g : G, ∃ z : Fin 3 × Fin 6,
      Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.form a b z = g := by
    unfold Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.form
    decide
  have fits : Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.Fits 3 6 2 a b :=
    (Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.iff_forms rel).mpr
      ((Nat.bijective_iff_surjective_and_card _).mpr ⟨sur, by rw [cardG]; simp⟩)
  have oa : orderOf a = 3 := orderOf_eq_prime (by decide) (by decide)
  have ha : commutator G = zpowers a := by
    apply le_antisymm
    · rw [commutator_def, commutator_le]
      intro x _ y _
      have key : ∀ x y : G, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = a ∨ ⁅x, y⁆ = a ^ 2 := by
        simp only [commutatorElement_def]; decide
      rcases key x y with h | h | h <;> rw [h]
      · exact one_mem _
      · exact mem_zpowers a
      · exact pow_mem (mem_zpowers a) 2
    · rw [zpowers_le]
      have : ⁅((1, swap 0 1) : G), ((1, swap 0 1 * swap 1 2) : G)⁆ = a := by
        rw [commutatorElement_def]; decide
      exact this ▸ commutator_mem_commutator (mem_top _) (mem_top _)
  have c3 : Nat.card (commutator G) = 3 := by rw [ha, Nat.card_zpowers, oa]
  have idx : (commutator G).index = 6 := by
    have := (commutator G).card_mul_index
    rw [c3, cardG] at this
    omega
  have hb : ∀ q : G ⧸ commutator G, q ∈ zpowers (QuotientGroup.mk' (commutator G) b) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) q
    obtain ⟨⟨i, j⟩, rfl⟩ := sur g
    have : QuotientGroup.mk' (commutator G) a = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (ha ▸ mem_zpowers a)
    unfold Arche.Lessons.Astra.FreeWordsAndRelations1.Shared.form
    rw [map_mul, map_pow, map_pow, this, one_pow, one_mul]
    exact pow_mem (mem_zpowers _) _
  have o2 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have cyc : IsCyclic (G ⧸ commutator G) := ⟨_, hb⟩
  exact ⟨a, b, ha, hb, fits, c3, cyc, idx, o2,
    by rw [o2]; decide, by decide⟩

/-! ### x.grp.extensions.all-sylow-cyclic.12.solution -/

/-- x.grp.extensions.all-sylow-cyclic.12.solution -/
theorem missing_step (N m n : ℕ) [NeZero m] [NeZero n] (r : ℤ)
    (hN : N.Coprime N.totient) (hmn : m * n = N)
    (hr : r ^ n ≡ 1 [ZMOD (m : ℤ)]) (hc : Int.gcd m (n * (r - 1)) = 1) : m = 1 := by
  have c : IsCoprime (m : ℤ) (n * (r - 1)) := Int.isCoprime_iff_gcd_eq_one.mpr hc
  have v : Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Shared.Valid m n r :=
    ⟨hr, Nat.isCoprime_iff_coprime.mp c.of_mul_right_left,
      Int.isCoprime_iff_gcd_eq_one.mp c.of_mul_right_right⟩
  subst hmn
  exact Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers.trivial v hN

/-! ### x.grp.extensions.all-sylow-cyclic.14.solution -/

lemma odd_sylow (G : Type u) [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (hab : ∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H)
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) : IsCyclic P := by
  have hp : p.Prime := Fact.out
  by_cases hP : Nontrivial P
  swap
  · have : Subsingleton P := not_nontrivial_iff_subsingleton.mp hP
    infer_instance
  obtain ⟨n, npos, hn⟩ := P.isPGroup.nontrivial_iff_card.mp hP
  have podd : p ≠ 2 := by
    rintro rfl
    have d : 2 ∣ Nat.card G :=
      (dvd_pow_self 2 npos.ne').trans (hn ▸ P.toSubgroup.card_subgroup_dvd_card)
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr d)
  have Z : Nontrivial (center P) := P.isPGroup.center_nontrivial
  have pz : p ∣ Nat.card (center P) := by
    obtain ⟨k, kpos, hk⟩ := (P.isPGroup.to_subgroup (center P)).nontrivial_iff_card.mp Z
    exact hk ▸ dvd_pow_self p kpos.ne'
  obtain ⟨⟨w, hw⟩, ow⟩ := exists_prime_orderOf_dvd_card' (G := center P) p pz
  rw [Subgroup.orderOf_mk] at ow
  have cW : Nat.card (zpowers w) = p := by rw [Nat.card_zpowers, ow]
  have all : ∀ X : Subgroup P, Nat.card X = p → X = zpowers w := by
    intro X hX
    have : IsCyclic X := isCyclic_of_prime_card hX
    obtain ⟨x, hx⟩ := X.isCyclic_iff_exists_zpowers_eq.mp this
    let f := P.toSubgroup.subtype
    let s : Set G := {f x, f w}
    have cm : x * w = w * x := mem_center_iff.mp hw x
    have comm : ∀ u ∈ s, ∀ v ∈ s, u * v = v * u := by
      have c : f x * f w = f w * f x := by rw [← map_mul, ← map_mul, cm]
      rintro u (rfl | rfl) v (rfl | rfl)
      exacts [rfl, c, c.symm, rfl]
    have := isMulCommutative_closure (fun u hu v hv _ => comm u hu v hv)
    have cyc : IsCyclic (closure s) := hab _ (fun u hu v hv =>
      congrArg Subtype.val (this.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩))
    have le : ∀ Y : Subgroup P, Y ≤ closure {x, w} → Y.map f ≤ closure s := by
      intro Y hY
      refine (map_mono hY).trans ?_
      rw [MonoidHom.map_closure, Set.image_pair]
    have e := sub_unique (closure s) (X.map f) ((zpowers w).map f)
      (le X (by rw [← hx, zpowers_le]; exact subset_closure (by simp)))
      (le _ (by rw [zpowers_le]; exact subset_closure (by simp)))
      (by rw [card_map_of_injective P.toSubgroup.subtype_injective,
        card_map_of_injective P.toSubgroup.subtype_injective, hX, cW])
    exact map_injective P.toSubgroup.subtype_injective e
  have uniq : ∃! X : Subgroup P, Nat.card X = p := ⟨zpowers w, cW, all⟩
  have := (Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification.certificate
    (G := P) (n := n) npos hn).1.mp uniq
  rcases this with h | ⟨h, _⟩
  · exact h
  · exact absurd h podd

lemma q8_abelian (H : Subgroup (QuaternionGroup 2))
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H := by
  have top : H ≠ ⊤ := by
    rintro rfl
    have := hH (QuaternionGroup.a 1) (mem_top _) (QuaternionGroup.xa 0) (mem_top _)
    revert this
    decide
  have c8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  by_cases h : ∃ x ∈ H, x ^ 2 ≠ 1
  · obtain ⟨x, hx, h2⟩ := h
    have o : orderOf x = 4 := by
      have h4 : ∀ y : QuaternionGroup 2, y ^ 4 = 1 := by decide
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4 x)
    have le : zpowers x ≤ H := zpowers_le.mpr hx
    have d1 : 4 ∣ Nat.card H := by
      rw [← o, ← Nat.card_zpowers]; exact card_dvd_of_le le
    have d2 : Nat.card H ∣ 8 := c8 ▸ H.card_subgroup_dvd_card
    have ne8 : Nat.card H ≠ 8 := fun e => top (eq_top_of_card_eq H (e.trans c8.symm))
    have e4 : Nat.card H = 4 := by
      have hle := Nat.le_of_dvd (by norm_num) d2
      have pos : 0 < Nat.card H := Nat.card_pos
      obtain ⟨k, hk⟩ := d1
      omega
    have : zpowers x = H := eq_of_le_of_card_ge le (by rw [Nat.card_zpowers, o, e4])
    rw [← this]; infer_instance
  · push Not at h
    have le : H ≤ zpowers (QuaternionGroup.a 2) := by
      intro x hx
      have key : ∀ y : QuaternionGroup 2, y ^ 2 = 1 → y = 1 ∨ y = QuaternionGroup.a 2 := by
        decide
      rcases key x (h x hx) with rfl | rfl
      · exact one_mem _
      · exact mem_zpowers _
    exact isCyclic_of_le le

/-- x.grp.extensions.all-sylow-cyclic.14.solution -/
theorem odd_abelian_cyclic :
    (∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) →
      (∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H) →
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) ∧
    ((∀ H : Subgroup (QuaternionGroup 2), (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H) ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧ ∃ P : Sylow 2 (QuaternionGroup 2), ¬ IsCyclic P) := by
  have nc : ¬ IsCyclic (QuaternionGroup 2) := by
    intro h
    let _ := IsCyclic.commGroup (α := QuaternionGroup 2)
    have : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 =
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 := mul_comm _ _
    revert this
    decide
  refine ⟨fun G _ _ h1 h2 p _ P => odd_sylow G h1 h2 p P, q8_abelian, nc, ?_⟩
  have pg : IsPGroup 2 (⊤ : Subgroup (QuaternionGroup 2)) := by
    apply IsPGroup.of_card (n := 3)
    rw [card_top, Nat.card_eq_fintype_card]; rfl
  obtain ⟨P, hP⟩ := pg.exists_le_sylow
  refine ⟨P, fun h => nc ?_⟩
  have e : (P : Subgroup (QuaternionGroup 2)) = ⊤ := top_le_iff.mp hP
  rw [e] at h
  exact isCyclic_of_surjective _ (topEquiv (G := QuaternionGroup 2)).surjective

/-! ### x.grp.extensions.all-sylow-cyclic.15.solution -/

open Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Iso
  (Triple Represents same realize uniqueTriple)
open Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoNumbers (Local)

/-- There are exactly `k` groups of order `N` up to isomorphism. -/
def Count (N k : ℕ) : Prop :=
  ∃ (X : Fin k → Type) (_ : ∀ i, Group (X i)), (∀ i, Nat.card (X i) = N) ∧
    (∀ i j, Nonempty (X i ≃* X j) → i = j) ∧
    ∀ (G : Type u) [Group G], Nat.card G = N → ∃ i, Nonempty (G ≃* X i)

/-- The subgroups `H` of `(ZMod m)ˣ` which occur with `m` in order `N`. -/
def Good (N m : ℕ) (H : Subgroup (ZMod m)ˣ) : Prop :=
  IsCyclic H ∧ Nat.card H ∣ N / m ∧ Local H

noncomputable def cnt (N m : ℕ) : ℕ := Nat.card {H : Subgroup (ZMod m)ˣ // Good N m H}

lemma count_sum (N : ℕ) (hN : Squarefree N) : Count.{u} N (∑ m ∈ N.divisors, cnt N m) := by
  have N0 : N ≠ 0 := hN.ne_zero
  have key : ∀ m ∈ N.divisors, NeZero m := fun m hm => ⟨(Nat.pos_of_mem_divisors hm).ne'⟩
  let S := Σ m : N.divisors, {H : Subgroup (ZMod (m : ℕ))ˣ // Good N m H}
  have fin : ∀ m : N.divisors, Finite {H : Subgroup (ZMod (m : ℕ))ˣ // Good N m H} := by
    intro m
    have := key _ m.2
    infer_instance
  have toT : ∀ x : S, ∃ T : Triple N, T.m = x.1.1 ∧ HEq T.H x.2.1 := by
    rintro ⟨⟨m, hm⟩, H, g⟩
    have d := Nat.dvd_of_mem_divisors hm
    have pm := key m hm
    have pn : NeZero (N / m) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero N0) d) pm.pos).ne'⟩
    have c : m.Coprime (N / m) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' d]
    exact ⟨⟨m, N / m, Nat.mul_div_cancel' d, c, H, g.1, g.2.1, g.2.2⟩, rfl, HEq.rfl⟩
  choose f fm fH using toT
  have bij : Function.Bijective f := by
    constructor
    · rintro x y e
      have h1 : x.1.1 = y.1.1 := by rw [← fm x, ← fm y, e]
      have h2 : HEq x.2.1 y.2.1 := (fH x).symm.trans (e ▸ fH y)
      obtain ⟨⟨m, hm⟩, H, g⟩ := x
      obtain ⟨⟨m', hm'⟩, H', g'⟩ := y
      dsimp only at h1 h2
      subst h1
      cases eq_of_heq h2
      rfl
    · intro T
      obtain ⟨m, n, card, cop, H, cy, dvd, loc⟩ := T
      have d : m ∣ N := ⟨n, card.symm⟩
      have en : N / m = n := by rw [← card, Nat.mul_div_cancel_left _ (NeZero.pos m)]
      have md : m ∈ N.divisors := Nat.mem_divisors.mpr ⟨d, N0⟩
      let x : S := ⟨⟨m, md⟩, H, cy, en.symm ▸ dvd, loc⟩
      refine ⟨x, ?_⟩
      have h1 := fm x
      have h2 := fH x
      generalize f x = U at h1 h2
      obtain ⟨m', n', card', cop', H', cy', dvd', loc'⟩ := U
      dsimp only [x] at h1 h2
      subst h1
      cases eq_of_heq h2
      have : n' = n := Nat.eq_of_mul_eq_mul_left (NeZero.pos m') (card'.trans card.symm)
      subst this
      rfl
  have : Finite S := by
    have := fin
    infer_instance
  have cS : Nat.card S = ∑ m ∈ N.divisors, cnt N m := by
    have := fin
    rw [Nat.card_sigma, ← Finset.sum_coe_sort N.divisors (cnt N)]
    rfl
  let e : Fin (∑ m ∈ N.divisors, cnt N m) ≃ S := (Finite.equivFinOfCardEq cS).symm
  have re := fun i => realize (f (e i))
  choose X gX fX zX cX rX using re
  refine ⟨X, gX, cX, ?_, ?_⟩
  · intro i j h
    have := zX i; have := zX j
    have := (same (rX i) (rX j)).mp h
    exact e.injective (bij.1 this)
  · intro G _ cG
    have : Finite G := Nat.finite_of_card_ne_zero (cG ▸ N0)
    have : IsZGroup G := IsZGroup.of_squarefree (cG.symm ▸ hN)
    obtain ⟨T, hT, _⟩ := uniqueTriple
      (Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Structure.classify G) cG
    obtain ⟨x, hx⟩ := bij.2 T
    refine ⟨e.symm x, ?_⟩
    have := zX (e.symm x)
    have r := rX (e.symm x)
    rw [e.apply_symm_apply, hx] at r
    exact (same hT r).mpr rfl

lemma cnt_one (N : ℕ) : cnt N 1 = 1 := by
  have : Subsingleton (ZMod 1)ˣ := inferInstance
  have g : Good N 1 ⊥ := ⟨inferInstance, by simp, fun p hp d => absurd d hp.not_dvd_one⟩
  have : Unique {H : Subgroup (ZMod 1)ˣ // Good N 1 H} :=
    ⟨⟨⟨⊥, g⟩⟩, fun H => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

lemma local_prime (u : ℕ) [Fact u.Prime] (H : Subgroup (ZMod u)ˣ) : Local H ↔ H ≠ ⊥ := by
  have hu : u.Prime := Fact.out
  have id1 : ZMod.unitsMap (dvd_refl u) = MonoidHom.id (ZMod u)ˣ := ZMod.unitsMap_self u
  constructor
  · intro h
    have := h u hu dvd_rfl
    rwa [id1, map_id] at this
  · intro h p hp d
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hu).mp d
    rwa [id1, map_id]

/-- In a finite cyclic group there is one non-trivial subgroup for each divisor `d ≠ 1`. -/
lemma cyc_count (C : Type*) [Group C] [Finite C] [IsCyclic C] (k : ℕ) (hk : k ≠ 0) :
    Nat.card {H : Subgroup C // Nat.card H ∣ k ∧ H ≠ ⊥} =
      ((k.gcd (Nat.card C)).divisors.erase 1).card := by
  have g0 : k.gcd (Nat.card C) ≠ 0 := Nat.gcd_ne_zero_left hk
  let f : {H : Subgroup C // Nat.card H ∣ k ∧ H ≠ ⊥} → (k.gcd (Nat.card C)).divisors.erase 1 :=
    fun H => ⟨Nat.card H.1, Finset.mem_erase.mpr ⟨fun e => H.2.2 (card_eq_one.mp e),
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd H.2.1 H.1.card_subgroup_dvd_card, g0⟩⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro H K e
      exact Subtype.ext (cyc_unique _ _ (congrArg Subtype.val e))
    · rintro ⟨d, hd⟩
      obtain ⟨d1, dd⟩ := Finset.mem_erase.mp hd
      have dg := Nat.dvd_of_mem_divisors dd
      obtain ⟨H, hH⟩ := cyc_exists C d (dg.trans (Nat.gcd_dvd_right _ _))
      refine ⟨⟨H, hH ▸ dg.trans (Nat.gcd_dvd_left _ _), fun e => d1 ?_⟩, Subtype.ext hH⟩
      rw [← hH, e, card_bot]
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma cnt_prime (N u : ℕ) [Fact u.Prime] (h : N / u ≠ 0) :
    cnt N u = (((N / u).gcd (u - 1)).divisors.erase 1).card := by
  have c : Nat.card (ZMod u)ˣ = u - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← c, ← cyc_count (ZMod u)ˣ (N / u) h]
  unfold cnt
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro H
  unfold Good
  rw [local_prime]
  exact ⟨fun x => x.2, fun x => ⟨inferInstance, x⟩⟩

lemma cnt_zero (N m p : ℕ) [Fact p.Prime] [NeZero m] (d : p ∣ m)
    (h : (N / m).gcd (p - 1) = 1) : cnt N m = 0 := by
  have : IsEmpty {H : Subgroup (ZMod m)ˣ // Good N m H} := by
    constructor
    rintro ⟨H, _, dv, loc⟩
    apply loc p Fact.out d
    have c : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
    rw [← card_eq_one]
    apply Nat.dvd_one.mp
    rw [← h]
    exact Nat.dvd_gcd ((card_map_dvd H _).trans dv) (c ▸ card_subgroup_dvd_card _)
  exact Nat.card_of_isEmpty

/-- Elements of order `p` in a finite cyclic group whose order `p` divides. -/
lemma cyc_elements (C : Type*) [Group C] [Finite C] [IsCyclic C] (p : ℕ) [Fact p.Prime]
    (h : p ∣ Nat.card C) : Nat.card {a : C // orderOf a = p} = p - 1 := by
  classical
  have := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    IsCyclic.card_orderOf_eq_totient (Nat.card_eq_fintype_card (α := C) ▸ h),
    Nat.totient_prime Fact.out]

lemma cnt_two (N q s p : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact s.Prime] (c : q.Coprime s)
    (hn : N / (q * s) = p) :
    cnt N (q * s) = if p ∣ q - 1 ∧ p ∣ s - 1 then p - 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hs : s.Prime := Fact.out
  have : NeZero (q * s) := ⟨mul_ne_zero hq.ne_zero hs.ne_zero⟩
  have cq : Nat.card (ZMod q)ˣ = q - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have cs : Nat.card (ZMod s)ˣ = s - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  let f := ZMod.unitsMap (Dvd.intro s rfl : q ∣ q * s)
  let g := ZMod.unitsMap (Dvd.intro_left q rfl : s ∣ q * s)
  let e : (ZMod (q * s))ˣ ≃* (ZMod q)ˣ × (ZMod s)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder c).toMulEquiv).trans MulEquiv.prodUnits
  have ef : ∀ u, (e u).1 = f u := by
    intro u
    apply Units.ext
    change ((ZMod.chineseRemainder c) (u : ZMod (q * s))).1 = (ZMod.cast (u : ZMod (q * s)))
    exact Prod.fst_zmod_cast _
  have eg : ∀ u, (e u).2 = g u := by
    intro u
    apply Units.ext
    change ((ZMod.chineseRemainder c) (u : ZMod (q * s))).2 = (ZMod.cast (u : ZMod (q * s)))
    exact Prod.snd_zmod_cast _
  have loc : ∀ H : Subgroup (ZMod (q * s))ˣ, Local H ↔ H.map f ≠ ⊥ ∧ H.map g ≠ ⊥ := by
    intro H
    constructor
    · intro h
      exact ⟨h q hq (Dvd.intro s rfl), h s hs (Dvd.intro_left q rfl)⟩
    · intro h l hl d
      rcases (Nat.Prime.dvd_mul hl).mp d with d' | d'
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hq).mp d'
        exact h.1
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hs).mp d'
        exact h.2
  have order : ∀ H : Subgroup (ZMod (q * s))ˣ, Good N (q * s) H → Nat.card H = p := by
    rintro H ⟨_, dv, l⟩
    rw [hn] at dv
    refine (hp.eq_one_or_self_of_dvd _ dv).resolve_left fun h1 => ?_
    rw [card_eq_one] at h1
    exact ((loc H).mp l).1 (by rw [h1, Subgroup.map_bot])
  split
  swap
  · rename_i h
    have : IsEmpty {H : Subgroup (ZMod (q * s))ˣ // Good N (q * s) H} := by
      constructor
      rintro ⟨H, G⟩
      have oH := order H G
      have key : ∀ (A : Type) [Group A] (φ : (ZMod (q * s))ˣ →* A), H.map φ ≠ ⊥ →
          p ∣ Nat.card A := by
        intro A _ φ ne
        have d : Nat.card (H.map φ) ∣ p := oH ▸ card_map_dvd H φ
        rcases hp.eq_one_or_self_of_dvd _ d with h1 | h1
        · exact absurd (card_eq_one.mp h1) ne
        · exact h1 ▸ card_subgroup_dvd_card _
      exact h ⟨cq ▸ key _ f ((loc H).mp G.2.2).1, cs ▸ key _ g ((loc H).mp G.2.2).2⟩
    exact Nat.card_of_isEmpty
  rename_i h
  let E := {u : (ZMod (q * s))ˣ // orderOf (f u) = p ∧ orderOf (g u) = p}
  have cE : Nat.card E = (p - 1) * (p - 1) := by
    have eE : E ≃ {a : (ZMod q)ˣ // orderOf a = p} × {b : (ZMod s)ˣ // orderOf b = p} :=
      (Equiv.subtypeEquiv (q := fun x : (ZMod q)ˣ × (ZMod s)ˣ =>
        orderOf x.1 = p ∧ orderOf x.2 = p) e.toEquiv (fun u => by
          change _ ↔ orderOf (e u).1 = p ∧ orderOf (e u).2 = p
          rw [ef, eg])).trans
        (Equiv.subtypeProdEquivProd (p := fun a : (ZMod q)ˣ => orderOf a = p)
          (q := fun b : (ZMod s)ˣ => orderOf b = p))
    rw [Nat.card_congr eE, Nat.card_prod, cyc_elements _ p (cq.symm ▸ h.1),
      cyc_elements _ p (cs.symm ▸ h.2)]
  have inj : ∀ (H : Subgroup (ZMod (q * s))ˣ), Good N (q * s) H →
      ∀ (A : Type) [Group A] (φ : (ZMod (q * s))ˣ →* A), H.map φ ≠ ⊥ →
      ∀ u ∈ H, u ≠ 1 → orderOf (φ u) = p := by
    intro H G A _ φ ne u hu u1
    have oH := order H G
    have d : orderOf (φ u) ∣ p := by
      apply (orderOf_map_dvd φ u).trans
      rw [← oH, ← Subgroup.orderOf_mk u hu]
      exact orderOf_dvd_natCard _
    refine (hp.eq_one_or_self_of_dvd _ d).resolve_left fun h1 => ?_
    rw [orderOf_eq_one_iff] at h1
    have : Fact (Nat.card H).Prime := ⟨oH.symm ▸ hp⟩
    have top : zpowers (⟨u, hu⟩ : H) = ⊤ :=
      zpowers_eq_top_of_prime_card (p := Nat.card H) rfl (by simpa [Subtype.ext_iff] using u1)
    apply ne
    rw [eq_bot_iff]
    rintro _ ⟨v, hv, rfl⟩
    have : (⟨v, hv⟩ : H) ∈ zpowers (⟨u, hu⟩ : H) := top ▸ mem_top _
    obtain ⟨k, hk⟩ := this
    have : u ^ k = v := by simpa using congrArg Subtype.val hk
    rw [mem_bot, ← this, map_zpow, h1, one_zpow]
  have fiber : ∀ H : {H : Subgroup (ZMod (q * s))ˣ // Good N (q * s) H},
      Nat.card {u : E // zpowers u.1 = H.1} = p - 1 := by
    rintro ⟨H, G⟩
    have oH := order H G
    have eqv : {u : E // zpowers u.1 = H} ≃ {a : H // orderOf a = p} :=
      { toFun := fun u => ⟨⟨u.1.1, u.2.le (mem_zpowers _)⟩, by
          rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, u.2, oH]⟩
        invFun := fun a => by
          have ne : a.1.1 ≠ 1 := fun h => hp.ne_one (by
            rw [← a.2, ← Subgroup.orderOf_coe, h, orderOf_one])
          refine ⟨⟨a.1.1, inj H G _ f ((loc H).mp G.2.2).1 _ a.1.2 ne,
            inj H G _ g ((loc H).mp G.2.2).2 _ a.1.2 ne⟩, ?_⟩
          refine eq_of_le_of_card_ge (zpowers_le.mpr a.1.2) ?_
          rw [Nat.card_zpowers, Subgroup.orderOf_coe, a.2, oH]
        left_inv := fun u => rfl
        right_inv := fun a => rfl }
    have : IsCyclic H := G.1
    rw [Nat.card_congr eqv, cyc_elements H p (by rw [oH])]
  have good : ∀ u : E, Good N (q * s) (zpowers u.1) := by
    intro u
    have up : u.1 ^ p = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      apply Prod.ext
      · rw [Prod.pow_fst, ef]
        exact orderOf_dvd_iff_pow_eq_one.mp u.2.1.dvd
      · rw [Prod.pow_snd, eg]
        exact orderOf_dvd_iff_pow_eq_one.mp u.2.2.dvd
    have ne : ∀ (A : Type) [Group A] (φ : (ZMod (q * s))ˣ →* A), orderOf (φ u.1) = p →
        (zpowers u.1).map φ ≠ ⊥ := by
      intro A _ φ o h
      rw [MonoidHom.map_zpowers, zpowers_eq_bot] at h
      rw [h, orderOf_one] at o
      exact hp.ne_one o.symm
    refine ⟨inferInstance, ?_, (loc _).mpr ⟨ne _ f u.2.1, ne _ g u.2.2⟩⟩
    rw [hn, Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one up
  have total : Nat.card E = cnt N (q * s) * (p - 1) := by
    let π : E → {H : Subgroup (ZMod (q * s))ˣ // Good N (q * s) H} :=
      fun u => ⟨zpowers u.1, good u⟩
    have := Fintype.ofFinite {H : Subgroup (ZMod (q * s))ˣ // Good N (q * s) H}
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
    have : ∀ H, Nat.card {u : E // π u = H} = p - 1 := by
      intro H
      rw [← fiber H]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun u => Subtype.ext_iff))
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [cnt, Nat.card_eq_fintype_card]
  have := hp.one_lt
  exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (cE.symm.trans total)).symm

lemma sum_mul_prime (n p : ℕ) (hp : p.Prime) (c : ¬ p ∣ n) (f : ℕ → ℕ) :
    ∑ d ∈ (n * p).divisors, f d = ∑ d ∈ n.divisors, f d + ∑ d ∈ n.divisors, f (d * p) := by
  have e : (n * p).divisors = n.divisors ∪ n.divisors.image (· * p) := by
    rw [Nat.divisors_mul, hp.divisors]
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, rfl | rfl, rfl⟩
      · exact Or.inl (by simpa using ha)
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact ⟨x, h, 1, Or.inl rfl, mul_one x⟩
      · exact ⟨a, ha, p, Or.inr rfl, rfl⟩
  rw [e, Finset.sum_union, Finset.sum_image]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  · rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact c ((dvd_mul_left p a).trans (Nat.dvd_of_mem_divisors hx))

/-- `[x ∣ y]` of the solution. -/
def ind (x y : ℕ) : ℕ := if x ∣ y then 1 else 0

lemma gcd_one {a p : ℕ} (hp : 0 < p - 1) (h : ∀ l : ℕ, l.Prime → l ∣ a → p ≤ l) :
    a.gcd (p - 1) = 1 := by
  by_contra c
  obtain ⟨l, hl, d⟩ := Nat.exists_prime_and_dvd c
  have h1 := h l hl (d.trans (Nat.gcd_dvd_left _ _))
  have h2 := Nat.le_of_dvd hp (d.trans (Nat.gcd_dvd_right _ _))
  omega

lemma gcd_prime (p k : ℕ) (hp : p.Prime) :
    ((p.gcd k).divisors.erase 1).card = ind p k := by
  unfold ind
  split
  · rename_i h
    rw [Nat.gcd_eq_left h, hp.divisors, Finset.erase_insert (by simp [hp.ne_one.symm]),
      Finset.card_singleton]
  · rename_i h
    rw [(Nat.Prime.coprime_iff_not_dvd hp).mpr h]
    simp

lemma count_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    Count.{u} (p * q) (1 + ind p (q - 1)) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have p2 := hp.two_le
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr h.ne
  have sq : Squarefree (p * q) :=
    (Nat.squarefree_mul cpq).mpr ⟨hp.squarefree, hq.squarefree⟩
  have eq : ∑ m ∈ (p * q).divisors, cnt (p * q) m = 1 + ind p (q - 1) := by
    rw [sum_mul_prime p q hq (fun d => h.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)),
      hp.divisors, Finset.sum_pair hp.ne_one.symm, Finset.sum_pair hp.ne_one.symm,
      one_mul, cnt_one]
    have dp : p * q / p = q := Nat.mul_div_cancel_left _ hp.pos
    have dq : p * q / q = p := Nat.mul_div_cancel _ hq.pos
    have c1 : cnt (p * q) p = 0 := by
      have : NeZero p := ⟨hp.ne_zero⟩
      apply cnt_zero _ p p dvd_rfl
      rw [dp]
      apply gcd_one (by omega)
      intro l hl d
      rw [(Nat.prime_dvd_prime_iff_eq hl hq).mp d]; omega
    have c2 : cnt (p * q) q = ind p (q - 1) := by
      rw [cnt_prime _ q (by rw [dq]; exact hp.ne_zero), dq, gcd_prime p _ hp]
    have c3 : cnt (p * q) (p * q) = 0 := by
      have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
      apply cnt_zero _ (p * q) p (dvd_mul_right _ _)
      rw [Nat.div_self (mul_pos hp.pos hq.pos), Nat.gcd_one_left]
    rw [c1, c2, c3]
    omega
  exact eq ▸ count_sum (p * q) sq

/-- The formula of the solution for `p * q * s`. -/
def formula (p q s : ℕ) : ℕ :=
  1 + ind p (q - 1) + ind p (s - 1) + ind q (s - 1) + ind p (s - 1) * ind q (s - 1) +
    (p - 1) * ind p (q - 1) * ind p (s - 1)

lemma count_pqs (p q s : ℕ) (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (h1 : p < q)
    (h2 : q < s) : Count.{u} (p * q * s) (formula p q s) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have := Fact.mk hs
  have p2 := hp.two_le
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr h1.ne
  have cps : p.Coprime s := (Nat.coprime_primes hp hs).mpr (h1.trans h2).ne
  have cqs : q.Coprime s := (Nat.coprime_primes hq hs).mpr h2.ne
  have sq : Squarefree (p * q * s) :=
    (Nat.squarefree_mul (Nat.Coprime.mul_left cps cqs)).mpr
      ⟨(Nat.squarefree_mul cpq).mpr ⟨hp.squarefree, hq.squarefree⟩, hs.squarefree⟩
  have eq : ∑ m ∈ (p * q * s).divisors, cnt (p * q * s) m = formula p q s := by
    have nq : ¬ q ∣ p := fun d => h1.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)
    have ns : ¬ s ∣ p * q := by
      intro d
      rcases (Nat.Prime.dvd_mul hs).mp d with d | d
      · exact (h1.trans h2).ne' ((Nat.prime_dvd_prime_iff_eq hs hp).mp d)
      · exact h2.ne' ((Nat.prime_dvd_prime_iff_eq hs hq).mp d)
    rw [sum_mul_prime (p * q) s hs ns, sum_mul_prime p q hq nq, sum_mul_prime p q hq nq,
      hp.divisors, Finset.sum_pair hp.ne_one.symm, Finset.sum_pair hp.ne_one.symm,
      Finset.sum_pair hp.ne_one.symm, Finset.sum_pair hp.ne_one.symm]
    simp only [one_mul]
    rw [cnt_one]
    have big : ∀ l : ℕ, l.Prime → l ∣ q * s → p ≤ l := by
      intro l hl d
      rcases (Nat.Prime.dvd_mul hl).mp d with d | d
      · rw [(Nat.prime_dvd_prime_iff_eq hl hq).mp d]; omega
      · rw [(Nat.prime_dvd_prime_iff_eq hl hs).mp d]; omega
    have zero : ∀ m k : ℕ, m ≠ 0 → p ∣ m → m * k = p * q * s → k ∣ q * s →
        cnt (p * q * s) m = 0 := by
      intro m k m0 d e dk
      have : NeZero m := ⟨m0⟩
      apply cnt_zero _ m p d
      rw [show p * q * s / m = k by rw [← e, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero m0)]]
      exact gcd_one (by omega) (fun l hl dl => big l hl (dl.trans dk))
    have z1 : cnt (p * q * s) p = 0 :=
      zero p (q * s) hp.ne_zero dvd_rfl (by ring) dvd_rfl
    have z2 : cnt (p * q * s) (p * q) = 0 :=
      zero _ s (mul_ne_zero hp.ne_zero hq.ne_zero) (dvd_mul_right _ _) rfl (dvd_mul_left _ _)
    have z3 : cnt (p * q * s) (p * s) = 0 :=
      zero _ q (mul_ne_zero hp.ne_zero hs.ne_zero) (dvd_mul_right _ _) (by ring)
        (dvd_mul_right _ _)
    have z4 : cnt (p * q * s) (p * q * s) = 0 :=
      zero _ 1 (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hs.ne_zero)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (mul_one _) (one_dvd _)
    have dq : p * q * s / q = p * s := by
      rw [show p * q * s = q * (p * s) by ring, Nat.mul_div_cancel_left _ hq.pos]
    have ds : p * q * s / s = p * q := Nat.mul_div_cancel _ hs.pos
    have dqs : p * q * s / (q * s) = p := by
      rw [mul_assoc, Nat.mul_div_cancel _ (mul_pos hq.pos hs.pos)]
    have cq : cnt (p * q * s) q = ind p (q - 1) := by
      rw [cnt_prime _ q (by rw [dq]; exact mul_ne_zero hp.ne_zero hs.ne_zero), dq]
      have c : s.Coprime (q - 1) := by
        apply (Nat.Prime.coprime_iff_not_dvd hs).mpr
        intro d
        have := hq.two_le
        have := Nat.le_of_dvd (by omega) d
        omega
      rw [Nat.Coprime.gcd_mul_right_cancel _ c, gcd_prime p _ hp]
    have cs : cnt (p * q * s) s =
        ind p (s - 1) + ind q (s - 1) + ind p (s - 1) * ind q (s - 1) := by
      rw [cnt_prime _ s (by rw [ds]; exact mul_ne_zero hp.ne_zero hq.ne_zero), ds,
        Nat.gcd_comm, Nat.Coprime.gcd_mul _ cpq, Nat.gcd_comm _ p, Nat.gcd_comm _ q]
      have e1 := p2
      have e2 := hq.two_le
      unfold ind
      by_cases a : p ∣ s - 1 <;> by_cases b : q ∣ s - 1
      · rw [Nat.gcd_eq_left a, Nat.gcd_eq_left b, ite_eq_left a, ite_eq_left b, Nat.divisors_mul,
          hp.divisors, hq.divisors]
        have : ({1, p} : Finset ℕ) * ({1, q} : Finset ℕ) = ({1, p, q, p * q} : Finset ℕ) := by
          ext x
          simp [Finset.mem_mul, eq_comm, or_assoc, or_left_comm]
        have m1 : p * q ≠ 1 := by simp [hp.ne_one]
        have mp : p * q ≠ p := (lt_mul_of_one_lt_right hp.pos hq.one_lt).ne'
        have mq : p * q ≠ q := (lt_mul_of_one_lt_left hq.pos hp.one_lt).ne'
        rw [this, Finset.erase_insert (by
          simp [hp.ne_one.symm, hq.ne_one.symm, m1.symm]), Finset.card_insert_of_notMem (by
          simp [h1.ne, mp.symm]), Finset.card_pair mq.symm]
      · rw [Nat.gcd_eq_left a, (Nat.Prime.coprime_iff_not_dvd hq).mpr b, mul_one, ite_eq_left a,
          ite_eq_right b, hp.divisors, Finset.erase_insert (by simp [hp.ne_one.symm])]
        rfl
      · rw [Nat.gcd_eq_left b, (Nat.Prime.coprime_iff_not_dvd hp).mpr a, one_mul, ite_eq_right a,
          ite_eq_left b, hq.divisors, Finset.erase_insert (by simp [hq.ne_one.symm])]
        rfl
      · rw [(Nat.Prime.coprime_iff_not_dvd hp).mpr a, (Nat.Prime.coprime_iff_not_dvd hq).mpr b,
          ite_eq_right a, ite_eq_right b]
        rfl
    have cqs' : cnt (p * q * s) (q * s) = (p - 1) * ind p (q - 1) * ind p (s - 1) := by
      rw [cnt_two _ q s p cqs dqs]
      unfold ind
      by_cases a : p ∣ q - 1 <;> by_cases b : p ∣ s - 1 <;> simp [a, b]
    rw [z1, z2, z3, z4, cq, cs, cqs']
    unfold formula
    omega
  exact eq ▸ count_sum (p * q * s) sq

/-- In a product of `c` copies of a cyclic group of prime order `t`, there are `n` subgroups of
order `t`, where `n * (t - 1) = t ^ c - 1`. -/
lemma subgroups_of_power (t c : ℕ) [Fact t.Prime] :
    Nat.card {H : Subgroup (Fin c → Multiplicative (ZMod t)) // Nat.card H = t} * (t - 1) =
      t ^ c - 1 := by
  have ht : t.Prime := Fact.out
  let V := Fin c → Multiplicative (ZMod t)
  have pw : ∀ v : V, v ^ t = 1 := by
    intro v
    funext i
    have := pow_card_eq_one' (G := Multiplicative (ZMod t)) (x := v i)
    rwa [show Nat.card (Multiplicative (ZMod t)) = t from Nat.card_zmod t] at this
  have o : ∀ v : V, v ≠ 1 → orderOf v = t := fun v hv => orderOf_eq_prime (pw v) hv
  let E := {v : V // v ≠ 1}
  have cE : Nat.card E = t ^ c - 1 := by
    classical
    have cV : Nat.card V = t ^ c := by
      rw [Nat.card_fun, Nat.card_fin, show Nat.card (Multiplicative (ZMod t)) = t from
        Nat.card_zmod t]
    have := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, cV]
  let π : E → {H : Subgroup V // Nat.card H = t} :=
    fun v => ⟨zpowers v.1, by rw [Nat.card_zpowers, o _ v.2]⟩
  have fiber : ∀ H, Nat.card {v : E // π v = H} = t - 1 := by
    rintro ⟨H, hH⟩
    have : IsCyclic H := isCyclic_of_prime_card hH
    have eqv : {v : E // π v = ⟨H, hH⟩} ≃ {a : H // orderOf a = t} :=
      { toFun := fun u => ⟨⟨u.1.1, by
          have h : zpowers u.1.1 = H := congrArg Subtype.val u.2
          exact h.le (mem_zpowers _)⟩, by rw [Subgroup.orderOf_mk, o _ u.1.2]⟩
        invFun := fun a => by
          have ne : a.1.1 ≠ 1 := fun h => ht.ne_one (by
            rw [← a.2, ← Subgroup.orderOf_coe, h, orderOf_one])
          refine ⟨⟨a.1.1, ne⟩, Subtype.ext ?_⟩
          refine eq_of_le_of_card_ge (zpowers_le.mpr a.1.2) ?_
          rw [Nat.card_zpowers, Subgroup.orderOf_coe, a.2, hH]
        left_inv := fun u => rfl
        right_inv := fun a => rfl }
    rw [Nat.card_congr eqv, cyc_elements H t (by rw [hH])]
  have := Fintype.ofFinite {H : Subgroup V // Nat.card H = t}
  rw [← cE, ← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  simp only [fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card]

/-- The `t`-torsion of the units mod a square-free `m` is a product of one copy of `C_t` for each
prime `u` of `m` with `t ∣ u - 1`. -/
lemma torsion_units (m t : ℕ) (hm : Squarefree m) [Fact t.Prime] :
    ∃ φ : ({u : m.primeFactors // t ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) →* (ZMod m)ˣ,
      Function.Injective φ ∧ ∀ x, x ∈ φ.range ↔ x ^ t = 1 := by
  have ht : t.Prime := Fact.out
  have pr : ∀ u : m.primeFactors, Fact (u : ℕ).Prime :=
    fun u => ⟨Nat.prime_of_mem_primeFactors u.2⟩
  have co : Pairwise (Function.onFun Nat.Coprime fun u : m.primeFactors => (u : ℕ)) :=
    fun u v h => (Nat.coprime_primes (pr u).out (pr v).out).mpr (fun e => h (Subtype.ext e))
  have pm : ∏ u : m.primeFactors, (u : ℕ) = m := by
    rw [Finset.prod_coe_sort m.primeFactors (fun x => x)]
    exact Nat.prod_primeFactors_of_squarefree hm
  have e : (ZMod m)ˣ ≃* ((u : m.primeFactors) → (ZMod (u : ℕ))ˣ) :=
    (Units.mapEquiv ((ZMod.ringEquivCongr pm.symm).trans
      (ZMod.prodEquivPi _ co)).toMulEquiv).trans MulEquiv.piUnits
  have c : Nat.card (Multiplicative (ZMod t)) = t := Nat.card_zmod t
  have ψ : ∀ u : {u : m.primeFactors // t ∣ (u : ℕ) - 1},
      ∃ f : Multiplicative (ZMod t) →* (ZMod (u.1 : ℕ))ˣ,
        Function.Injective f ∧ ∀ x, x ∈ f.range ↔ x ^ t = 1 := by
    intro u
    have := pr u.1
    have cu : Nat.card (ZMod (u.1 : ℕ))ˣ = (u.1 : ℕ) - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨H, hH⟩ := cyc_exists (ZMod (u.1 : ℕ))ˣ t (cu ▸ u.2)
    have : IsCyclic H := isCyclic_of_prime_card hH
    have : IsCyclic (Multiplicative (ZMod t)) := inferInstance
    let g : Multiplicative (ZMod t) ≃* H := mulEquivOfCyclicCardEq (by rw [c, hH])
    refine ⟨H.subtype.comp g.toMonoidHom, H.subtype_injective.comp g.injective, fun x => ?_⟩
    constructor
    · rintro ⟨y, rfl⟩
      rw [← map_pow]
      have : y ^ t = 1 := by
        have := pow_card_eq_one' (G := Multiplicative (ZMod t)) (x := y)
        rwa [c] at this
      rw [this, map_one]
    · intro hx
      have : x ∈ H := by
        by_cases h1 : x = 1
        · exact h1 ▸ one_mem _
        have ox : orderOf x = t := orderOf_eq_prime hx h1
        have : zpowers x = H := cyc_unique _ _ (by rw [Nat.card_zpowers, ox, hH])
        exact this ▸ mem_zpowers x
      exact ⟨g.symm ⟨x, this⟩, by simp⟩
  choose f finj fr using ψ
  let F : ({u : m.primeFactors // t ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) →*
      ((u : m.primeFactors) → (ZMod (u : ℕ))ˣ) :=
    { toFun := fun v u => if h : t ∣ (u : ℕ) - 1 then f ⟨u, h⟩ (v ⟨u, h⟩) else 1
      map_one' := by
        funext u
        by_cases h : t ∣ (u : ℕ) - 1 <;> simp [h]
      map_mul' := fun v w => by
        funext u
        by_cases h : t ∣ (u : ℕ) - 1 <;> simp [h] }
  have Fv : ∀ v (u : {u : m.primeFactors // t ∣ (u : ℕ) - 1}), F v u.1 = f u (v u) :=
    fun v u => dif_pos u.2
  refine ⟨e.symm.toMonoidHom.comp F, ?_, fun x => ?_⟩
  · refine e.symm.injective.comp (fun v w h => ?_)
    funext u
    apply finj u
    rw [← Fv, ← Fv, h]
  constructor
  · rintro ⟨v, rfl⟩
    rw [← map_pow]
    have : v ^ t = 1 := by
      funext u
      have := pow_card_eq_one' (G := Multiplicative (ZMod t)) (x := v u)
      rwa [c] at this
    rw [this, map_one]
  · intro hx
    have hu : ∀ u, (e x u) ^ t = 1 := fun u => by
      rw [← Pi.pow_apply, ← map_pow, hx, map_one, Pi.one_apply]
    have : ∀ u : {u : m.primeFactors // t ∣ (u : ℕ) - 1}, ∃ y, f u y = e x u.1 :=
      fun u => (fr u _).mpr (hu u.1)
    choose v hv using this
    refine ⟨v, ?_⟩
    change e.symm (F v) = x
    rw [MulEquiv.symm_apply_eq]
    funext u
    by_cases h : t ∣ (u : ℕ) - 1
    · rw [Fv v ⟨u, h⟩, hv]
    · have := pr u
      have d1 : orderOf (e x u) ∣ t := orderOf_dvd_of_pow_eq_one (hu u)
      have d2 : orderOf (e x u) ∣ (u : ℕ) - 1 := by
        have := orderOf_dvd_natCard (e x u)
        rwa [Nat.card_eq_fintype_card, ZMod.card_units] at this
      have : orderOf (e x u) = 1 :=
        (ht.eq_one_or_self_of_dvd _ d1).resolve_right (fun o => h (o ▸ d2))
      rw [orderOf_eq_one_iff.mp this]
      exact dif_neg h

/-- The paragraph on extending: an admissible `H` is the product of one subgroup `K t` of order
`1` or `t` of `C_t ^ c` for each prime `t` of `n = N / m`, chosen non-trivially at every prime of
`m`, and each such choice occurs exactly once. -/
lemma split_H (N m : ℕ) (hN : Squarefree N) (hm : m ∣ N) :
    ∃ φ : (t : (N / m).primeFactors) →
        ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) →* (ZMod m)ˣ,
      (∀ t, Function.Injective (φ t) ∧ ∀ x, x ∈ (φ t).range ↔ x ^ (t : ℕ) = 1) ∧
      ∃ B : {K : (t : (N / m).primeFactors) →
              Subgroup ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) //
            (∀ t, Nat.card (K t) = 1 ∨ Nat.card (K t) = (t : ℕ)) ∧
            ∀ (u : ℕ), u.Prime → ∀ d : u ∣ m,
              ∃ t, ((K t).map (φ t)).map (ZMod.unitsMap d) ≠ ⊥} →
          {H : Subgroup (ZMod m)ˣ // Good N m H},
        Function.Bijective B ∧ ∀ K, (B K).1 = ⨆ t, (K.1 t).map (φ t) := by
  have msq : Squarefree m := hN.squarefree_of_dvd hm
  have : NeZero m := ⟨msq.ne_zero⟩
  have nd : N / m ∣ N := Nat.div_dvd_of_dvd hm
  have nsq : Squarefree (N / m) := hN.squarefree_of_dvd nd
  have pr : ∀ t : (N / m).primeFactors, Fact (t : ℕ).Prime :=
    fun t => ⟨Nat.prime_of_mem_primeFactors t.2⟩
  have co : Pairwise (Function.onFun Nat.Coprime fun t : (N / m).primeFactors => (t : ℕ)) :=
    fun u v h => (Nat.coprime_primes (pr u).out (pr v).out).mpr (fun e => h (Subtype.ext e))
  have pn : ∏ t : (N / m).primeFactors, (t : ℕ) = N / m := by
    rw [Finset.prod_coe_sort (N / m).primeFactors (fun x => x)]
    exact Nat.prod_primeFactors_of_squarefree nsq
  have ex : ∀ t : (N / m).primeFactors,
      ∃ φ : ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) →*
        (ZMod m)ˣ, Function.Injective φ ∧ ∀ x, x ∈ φ.range ↔ x ^ (t : ℕ) = 1 := fun t => by
    have := pr t
    exact torsion_units m t msq
  choose φ hφ using ex
  refine ⟨φ, hφ, ?_⟩
  -- the image of an admissible choice
  have img : ∀ (K : (t : (N / m).primeFactors) →
      Subgroup ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} → Multiplicative (ZMod t))),
      (∀ t, Nat.card (K t) = 1 ∨ Nat.card (K t) = (t : ℕ)) →
      IsCyclic (⨆ t, (K t).map (φ t) : Subgroup (ZMod m)ˣ) ∧
      Nat.card (⨆ t, (K t).map (φ t) : Subgroup (ZMod m)ˣ) ∣ N / m ∧
      ∀ (t : (N / m).primeFactors) (x : (ZMod m)ˣ), x ∈ (⨆ t, (K t).map (φ t)) →
        x ^ (t : ℕ) = 1 → x ∈ (K t).map (φ t) := by
    intro K hK
    have cK : ∀ t, Nat.card ((K t).map (φ t)) = Nat.card (K t) :=
      fun t => card_map_of_injective (hφ t).1
    have dK : ∀ t, Nat.card ((K t).map (φ t)) ∣ (t : ℕ) := fun t => by
      rw [cK]
      rcases hK t with h | h <;> rw [h]
      exact one_dvd _
    have cyc : ∀ t : (N / m).primeFactors, ∃ g : (ZMod m)ˣ, zpowers g = (K t).map (φ t) := by
      intro t
      have := pr t
      have : IsCyclic ((K t).map (φ t)) := by
        rcases (Fact.out : (t : ℕ).Prime).eq_one_or_self_of_dvd _ (dK t) with h | h
        · have : Subsingleton ((K t).map (φ t)) := (Nat.card_eq_one_iff_unique.mp h).1
          infer_instance
        · exact isCyclic_of_prime_card h
      exact (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp this
    choose g hg using cyc
    have og : ∀ t, orderOf (g t) ∣ (t : ℕ) := fun t => by
      rw [← Nat.card_zpowers, hg]; exact dK t
    have cop : (↑(Finset.univ : Finset (N / m).primeFactors) : Set _).Pairwise
        fun a b => (orderOf (g a)).Coprime (orderOf (g b)) := fun a _ b _ h =>
      ((co h).coprime_dvd_left (og a)).coprime_dvd_right (og b)
    let z := ∏ t, g t
    have oz : orderOf z = ∏ t, orderOf (g t) := by
      have : ∀ s : Finset (N / m).primeFactors,
          orderOf (∏ t ∈ s, g t) = ∏ t ∈ s, orderOf (g t) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ← ih]
          apply (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime
          rw [ih]
          exact Nat.Coprime.prod_right fun t ht =>
            cop (Finset.mem_univ a) (Finset.mem_univ t) (fun e => ha (e ▸ ht))
      exact this Finset.univ
    have zS : z ∈ ⨆ t, (K t).map (φ t) := prod_mem fun t _ =>
      mem_iSup_of_mem t (hg t ▸ mem_zpowers _)
    have cS : Nat.card (⨆ t, (K t).map (φ t) : Subgroup (ZMod m)ˣ) ∣ ∏ t, orderOf (g t) := by
      have : ∀ s : Finset (N / m).primeFactors,
          Nat.card (s.sup fun t => (K t).map (φ t) : Subgroup (ZMod m)ˣ) ∣
            ∏ t ∈ s, orderOf (g t) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sup_cons, Finset.prod_cons]
          have key : ∀ A B : Subgroup (ZMod m)ˣ, Nat.card (A ⊔ B : Subgroup (ZMod m)ˣ) ∣
              Nat.card A * Nat.card B := by
            intro A B
            have sur : Function.Surjective ((Subgroup.inclusion (le_sup_left : A ≤ A ⊔ B)).coprod
                (Subgroup.inclusion (le_sup_right : B ≤ A ⊔ B))) := by
              rintro ⟨x, hx⟩
              obtain ⟨a, ha, b, hb, e⟩ := Subgroup.mem_sup.mp hx
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext e⟩
            rw [← Nat.card_prod]
            exact Subgroup.card_dvd_of_surjective sur
          refine (key _ _).trans (mul_dvd_mul ?_ ih)
          rw [← hg, Nat.card_zpowers]
      have h := this Finset.univ
      rwa [Finset.sup_univ_eq_iSup] at h
    have eS : zpowers z = ⨆ t, (K t).map (φ t) :=
      eq_of_le_of_card_ge (zpowers_le.mpr zS) (by
        rw [Nat.card_zpowers, oz]
        exact Nat.le_of_dvd (Finset.prod_pos fun t _ => (orderOf_pos _)) cS)
    refine ⟨eS ▸ inferInstance, ?_, fun t x hx xt => ?_⟩
    · exact cS.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun t _ => og t).trans (dvd_of_eq pn))
    · have := pr t
      by_cases h1 : x = 1
      · exact h1 ▸ one_mem _
      have ox : orderOf x = (t : ℕ) := orderOf_eq_prime xt h1
      have : IsCyclic (⨆ t, (K t).map (φ t) : Subgroup (ZMod m)ˣ) := eS ▸ inferInstance
      have td : (t : ℕ) ∣ orderOf (g t) := by
        have h : orderOf x ∣ ∏ s, orderOf (g s) := by
          refine dvd_trans ?_ cS
          rw [← Subgroup.orderOf_mk x hx]
          exact orderOf_dvd_natCard _
        rw [ox] at h
        obtain ⟨s, _, hs⟩ := (Fact.out : (t : ℕ).Prime).prime.exists_mem_finset_dvd h
        have : t = s := Subtype.ext ((Nat.prime_dvd_prime_iff_eq Fact.out (pr s).out).mp
          (hs.trans (og s)))
        exact this ▸ hs
      have cA : Nat.card ((K t).map (φ t)) = (t : ℕ) :=
        Nat.dvd_antisymm (dK t) (by rw [← hg, Nat.card_zpowers]; exact td)
      have le : (K t).map (φ t) ≤ ⨆ t, (K t).map (φ t) := le_iSup (fun t => (K t).map (φ t)) t
      have : zpowers x = (K t).map (φ t) :=
        sub_unique (⨆ t, (K t).map (φ t)) _ _ (zpowers_le.mpr hx) le
          (by rw [Nat.card_zpowers, ox, cA])
      exact this ▸ mem_zpowers x
  have locS : ∀ (S : (N / m).primeFactors → Subgroup (ZMod m)ˣ) (u : ℕ) (d : u ∣ m),
      (⨆ t, S t).map (ZMod.unitsMap d) ≠ ⊥ ↔ ∃ t, (S t).map (ZMod.unitsMap d) ≠ ⊥ := by
    intro S u d
    rw [Subgroup.map_iSup, Ne, iSup_eq_bot, not_forall]
  let B : {K : (t : (N / m).primeFactors) →
        Subgroup ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) //
      (∀ t, Nat.card (K t) = 1 ∨ Nat.card (K t) = (t : ℕ)) ∧
      ∀ (u : ℕ), u.Prime → ∀ d : u ∣ m, ∃ t, ((K t).map (φ t)).map (ZMod.unitsMap d) ≠ ⊥} →
      {H : Subgroup (ZMod m)ˣ // Good N m H} :=
    fun K => ⟨⨆ t, (K.1 t).map (φ t), (img K.1 K.2.1).1, (img K.1 K.2.1).2.1,
      fun u hu d => (locS _ u d).mpr (K.2.2 u hu d)⟩
  refine ⟨B, ⟨?_, ?_⟩, fun K => rfl⟩
  · intro K L h
    apply Subtype.ext
    funext t
    have e : (⨆ t, (K.1 t).map (φ t)) = ⨆ t, (L.1 t).map (φ t) := congrArg Subtype.val h
    have tor : ∀ (M : Subgroup ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} →
        Multiplicative (ZMod t))) x, x ∈ M.map (φ t) → x ^ (t : ℕ) = 1 := by
      rintro M _ ⟨y, _, rfl⟩
      exact ((hφ t).2 _).mp ⟨y, rfl⟩
    apply map_injective (hφ t).1
    apply le_antisymm
    · intro x hx
      exact (img L.1 L.2.1).2.2 t x (e ▸ le_iSup (fun t => (K.1 t).map (φ t)) t hx) (tor _ _ hx)
    · intro x hx
      exact (img K.1 K.2.1).2.2 t x (e ▸ le_iSup (fun t => (L.1 t).map (φ t)) t hx) (tor _ _ hx)
  · rintro ⟨H, cy, dv, loc⟩
    let K := fun t => H.comap (φ t)
    have mK : ∀ t, (K t).map (φ t) = (φ t).range ⊓ H := fun t => map_comap_eq _ _
    have cK : ∀ t, Nat.card (K t) = 1 ∨ Nat.card (K t) = (t : ℕ) := by
      intro t
      have := pr t
      have c1 : Nat.card (K t) = Nat.card ((K t).map (φ t)) :=
        (card_map_of_injective (hφ t).1).symm
      apply (Fact.out : (t : ℕ).Prime).eq_one_or_self_of_dvd
      have : IsCyclic ((K t).map (φ t)) := isCyclic_of_le (mK t ▸ inf_le_right : _ ≤ H)
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp this
      rw [c1, ← card_top (G := (K t).map (φ t)), ← hg, Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one]
      have : (g : (ZMod m)ˣ) ^ (t : ℕ) = 1 := ((hφ t).2 _).mp (mK t ▸ g.2 : _ ∈ _ ⊓ H).1
      exact Subtype.ext (by simpa using this)
    have eH : (⨆ t, (K t).map (φ t)) = H := by
      apply le_antisymm
      · exact iSup_le fun t => mK t ▸ inf_le_right
      intro x hx
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cy
      have gS : (g : (ZMod m)ˣ) ∈ ⨆ t, (K t).map (φ t) := by
        have og : orderOf (g : (ZMod m)ˣ) ∣ N / m := by
          refine dvd_trans ?_ dv
          rw [Subgroup.orderOf_coe]
          exact orderOf_dvd_natCard _
        -- split `g` into its parts of prime order
        have key : ∀ s : Finset (N / m).primeFactors, ∀ y ∈ H,
            y ^ (∏ t ∈ s, (t : ℕ)) = 1 → y ∈ ⨆ t, (K t).map (φ t) := by
          intro s
          induction s using Finset.cons_induction with
          | empty =>
            intro y _ h
            rw [Finset.prod_empty, pow_one] at h
            exact h ▸ one_mem _
          | cons a s ha ih =>
            intro y hy h
            rw [Finset.prod_cons] at h
            have c : (a : ℕ).Coprime (∏ t ∈ s, (t : ℕ)) :=
              Nat.Coprime.prod_right fun t ht => co (fun e => ha (e ▸ ht))
            have h1 : y ^ (∏ t ∈ s, (t : ℕ)) ∈ (K a).map (φ a) := by
              rw [mK]
              refine ⟨((hφ a).2 _).mpr ?_, pow_mem hy _⟩
              rw [← pow_mul, mul_comm]; exact h
            have h2 : y ^ (a : ℕ) ∈ ⨆ t, (K t).map (φ t) :=
              ih _ (pow_mem hy _) (by rw [← pow_mul]; exact h)
            have b := Nat.gcd_eq_gcd_ab (a : ℕ) (∏ t ∈ s, (t : ℕ))
            rw [c.gcd_eq_one, Nat.cast_one] at b
            have : y = (y ^ (a : ℕ)) ^ Nat.gcdA (a : ℕ) (∏ t ∈ s, (t : ℕ)) *
                (y ^ (∏ t ∈ s, (t : ℕ))) ^ Nat.gcdB (a : ℕ) (∏ t ∈ s, (t : ℕ)) := by
              rw [← zpow_natCast y, ← zpow_natCast y (∏ t ∈ s, (t : ℕ)), ← zpow_mul, ← zpow_mul,
                ← zpow_add, ← b, zpow_one]
            rw [this]
            exact mul_mem (zpow_mem h2 _)
              (zpow_mem (le_iSup (fun t => (K t).map (φ t)) a h1) _)
        refine key Finset.univ _ g.2 ?_
        rw [pn]
        exact orderOf_dvd_iff_pow_eq_one.mp og
      have : (⟨x, hx⟩ : H) ∈ zpowers g := hg ▸ mem_top _
      obtain ⟨k, hk⟩ := this
      have : (g : (ZMod m)ˣ) ^ k = x := by simpa using congrArg Subtype.val hk
      exact this ▸ zpow_mem gS k
    refine ⟨⟨K, cK, fun u hu d => (locS _ u d).mp ?_⟩, Subtype.ext eH⟩
    rw [eH]
    exact loc u hu d

/-- x.grp.extensions.all-sylow-cyclic.15.solution -/
theorem counting_squarefree :
    (∀ (N : ℕ), Squarefree N → ∀ (G : Type u) [Group G], Nat.card G = N → IsZGroup G) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → Count.{u} (p * q) (1 + ind p (q - 1))) ∧
    (∀ p q s : ℕ, p.Prime → q.Prime → s.Prime → p < q → q < s →
      Count.{u} (p * q * s) (formula p q s)) ∧
    Count.{u} 30 4 ∧ Count.{u} 42 6 ∧ Count.{u} 273 5 ∧ Count.{u} 182 4 ∧
    (∀ N : ℕ, Squarefree N → Count.{u} N (∑ m ∈ N.divisors, cnt N m)) ∧
    (∀ (t c : ℕ) [Fact t.Prime],
      Nat.card {H : Subgroup (Fin c → Multiplicative (ZMod t)) // Nat.card H = t} * (t - 1) =
        t ^ c - 1) ∧
    (∀ N m : ℕ, Squarefree N → m ∣ N →
      ∃ φ : (t : (N / m).primeFactors) →
          ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} → Multiplicative (ZMod t)) →* (ZMod m)ˣ,
        (∀ t, Function.Injective (φ t) ∧ ∀ x, x ∈ (φ t).range ↔ x ^ (t : ℕ) = 1) ∧
        ∃ B : {K : (t : (N / m).primeFactors) →
                Subgroup ({u : m.primeFactors // (t : ℕ) ∣ (u : ℕ) - 1} →
                  Multiplicative (ZMod t)) //
              (∀ t, Nat.card (K t) = 1 ∨ Nat.card (K t) = (t : ℕ)) ∧
              ∀ (u : ℕ), u.Prime → ∀ d : u ∣ m,
                ∃ t, ((K t).map (φ t)).map (ZMod.unitsMap d) ≠ ⊥} →
            {H : Subgroup (ZMod m)ˣ // Good N m H},
          Function.Bijective B ∧ ∀ K, (B K).1 = ⨆ t, (K.1 t).map (φ t)) := by
  refine ⟨fun N h G _ c => IsZGroup.of_squarefree (c.symm ▸ h), count_pq, count_pqs,
    ?_, ?_, ?_, ?_, count_sum, fun t c _ => subgroups_of_power t c, split_H⟩
  · exact count_pqs 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact count_pqs 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact count_pqs 3 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact count_pqs 2 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### x.grp.extensions.all-sylow-cyclic.16.solution -/

/-- x.grp.extensions.all-sylow-cyclic.16.solution -/
theorem zgroup_same_order_conjugate (G : Type u) [Group G] [Finite G] [IsZGroup G]
    (H1 H2 : Subgroup G) (h : Nat.card H1 = Nat.card H2) :
    ∃ x : G, H1.map (MulAut.conj x).toMonoidHom = H2 := by
  let A := commutator G
  have cycA : IsCyclic A := IsZGroup.isCyclic_commutator G
  have cop : (Nat.card A).Coprime A.index := IsZGroup.coprime_commutator_index G
  have cycQ : IsCyclic (G ⧸ A) := IsZGroup.isCyclic_abelianization (G := G)
  have nA : A.Normal := inferInstanceAs (commutator G).Normal
  let f := QuotientGroup.mk' A
  have part : ∀ H : Subgroup G, ∃ A1 K : Subgroup G, A1 ≤ A ∧ K ≤ H ∧
      Nat.card A1 = (Nat.card H).gcd (Nat.card A) ∧
      Nat.card A1 * Nat.card K = Nat.card H ∧ (Nat.card K) ∣ A.index ∧ A1 ⊔ K = H := by
    intro H
    let B := A.subgroupOf H
    have : IsCyclic B := by
      have e := subgroupOfEquivOfLe (inf_le_left : H ⊓ A ≤ H)
      rw [inf_subgroupOf_left] at e
      have : IsCyclic (H ⊓ A : Subgroup G) := isCyclic_of_le inf_le_right
      exact isCyclic_of_surjective e.symm e.symm.surjective
    have : B.Normal := inferInstance
    have cB : Nat.card B = Nat.card (H ⊓ A : Subgroup G) := by
      have e := subgroupOfEquivOfLe (inf_le_left : H ⊓ A ≤ H)
      rw [inf_subgroupOf_left] at e
      exact Nat.card_congr e.toEquiv
    have d1 : Nat.card B ∣ Nat.card A := cB ▸ card_dvd_of_le inf_le_right
    have d2 : B.index ∣ A.index := relIndex_dvd_index_of_normal A H
    have cp : (Nat.card B).Coprime B.index := (cop.coprime_dvd_left d1).coprime_dvd_right d2
    let _ := IsCyclic.commGroup (α := B)
    have : IsMulCommutative B := ⟨⟨fun x y => mul_comm x y⟩⟩
    obtain ⟨K, hK⟩ :=
      (Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall.average B cp).1
    have cK : Nat.card K = B.index := hK.symm.index_eq_card.symm
    have tot : Nat.card B * B.index = Nat.card H := B.card_mul_index
    have gc : Nat.card B = (Nat.card H).gcd (Nat.card A) := by
      rw [← tot, Nat.Coprime.gcd_mul_right_cancel _ (cop.coprime_dvd_right d2).symm,
        Nat.gcd_eq_left d1]
    have cA1 : Nat.card (B.map H.subtype) = Nat.card B := card_map_of_injective H.subtype_injective
    have cK1 : Nat.card (K.map H.subtype) = Nat.card K := card_map_of_injective H.subtype_injective
    refine ⟨B.map H.subtype, K.map H.subtype, ?_, map_subtype_le K, by rw [cA1, gc],
      by rw [cA1, cK1, cK, tot], by rw [cK1, cK]; exact d2, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · rw [← Subgroup.map_sup, hK.sup_eq_top, ← MonoidHom.range_eq_map, range_subtype]
  obtain ⟨A1, K1, a1, k1, c1, t1, d1, s1⟩ := part H1
  obtain ⟨A2, K2, a2, k2, c2, t2, d2, s2⟩ := part H2
  have eA : A1 = A2 := sub_unique A A1 A2 a1 a2 (by rw [c1, c2, h])
  subst eA
  have cK : Nat.card K1 = Nat.card K2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A1))
    rw [t1, t2, h]
  have copK : ∀ K : Subgroup G, Nat.card K ∣ A.index → (Nat.card A).Coprime (Nat.card K) :=
    fun K d => cop.coprime_dvd_right d
  have img : ∀ K : Subgroup G, Nat.card K ∣ A.index → Nat.card (K.map f) = Nat.card K := by
    intro K d
    have i : Function.Injective (f.comp K.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
      change A.subgroupOf K = ⊥
      rw [subgroupOf_eq_bot]
      exact disjoint_of_coprime_natCard (copK K d)
    have e : (f.comp K.subtype).range = K.map f := by
      rw [MonoidHom.range_comp, range_subtype]
    rw [← e]
    exact (Nat.card_congr (MonoidHom.ofInjective i).toEquiv).symm
  have eL : A ⊔ K1 = A ⊔ K2 := by
    have e : K1.map f = K2.map f := cyc_unique _ _ (by rw [img K1 d1, img K2 d2, cK])
    have := congrArg (Subgroup.comap f) e
    rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk', sup_comm, sup_comm K2] at this
  let L := A ⊔ K1
  let B := A.subgroupOf L
  have cB : Nat.card B = Nat.card A :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_left : A ≤ L)).toEquiv
  have cL : Nat.card L = Nat.card A * Nat.card K1 := card_sup A K1 (copK K1 d1)
  have iB : B.index = Nat.card K1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A))
    rw [← cL, ← cB]
    exact B.card_mul_index
  have cp : (Nat.card B).Coprime B.index := by rw [cB, iB]; exact copK K1 d1
  have : IsCyclic B := by
    have e := (subgroupOfEquivOfLe (le_sup_left : A ≤ L)).symm
    exact isCyclic_of_surjective e e.surjective
  let _ := IsCyclic.commGroup (α := B)
  have : IsMulCommutative B := ⟨⟨fun x y => mul_comm x y⟩⟩
  have : B.Normal := inferInstanceAs (A.subgroupOf L).Normal
  have l1 : K1 ≤ L := le_sup_right
  have l2 : K2 ≤ L := le_sup_right.trans eL.ge
  have comp : ∀ K : Subgroup G, K ≤ L → Nat.card K = Nat.card K1 →
      B.IsComplement' (K.subgroupOf L) := by
    intro K le c
    apply (Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall.by_order B cp _).mpr
    rw [iB, ← c]
    exact Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
  obtain ⟨⟨x, hx⟩, e⟩ :=
    (Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall.average B cp).2.1 _ _
      (comp K1 l1 rfl) (comp K2 l2 cK.symm)
  have xA : (x : G) ∈ A := hx
  have eK : K1.map (MulAut.conj (x : G)).toMonoidHom = K2 := by
    have := congrArg (Subgroup.map L.subtype) e
    rw [map_subgroupOf_eq_of_le l2, map_map] at this
    conv_rhs => rw [← this]
    conv_lhs => rw [← map_subgroupOf_eq_of_le l1, map_map]
    rfl
  refine ⟨x, ?_⟩
  have := sub_normal A A1 a1
  have eA1 : A1.map (MulAut.conj (x : G)).toMonoidHom = A1 := by
    apply sub_unique A
    · rintro _ ⟨y, hy, rfl⟩
      exact nA.conj_mem y (a1 hy) _
    · exact a1
    · exact card_map_of_injective (MulAut.conj (x : G)).injective
  rw [← s1, ← s2, Subgroup.map_sup, eA1, eK]

/-! ### x.grp.extensions.burnside-normal-complement.01.solution -/

section Twelve

variable {G : Type*} [Group G] [Finite G]

/-- `P` lies in the centre of its normaliser. -/
def Central (P : Subgroup G) : Prop :=
  ∀ g ∈ normalizer (P : Set G), ∀ x ∈ P, g * x = x * g

/-- `G` has a normal complement of `P`. -/
def HasComplement (P : Subgroup G) : Prop := ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' P

lemma syl_card2 (h : Nat.card G = 12) (P : Sylow 2 G) : Nat.card P = 4 := by
  have d : 2 ^ 2 ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card (by rw [h]; decide)
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have dg : 2 ^ k ∣ 12 := h ▸ hk ▸ P.toSubgroup.card_subgroup_dvd_card
  have : k < 3 := by
    by_contra c
    have := (pow_dvd_pow 2 (not_lt.mp c)).trans dg
    norm_num at this
  have k2 : 2 ≤ k := by
    rw [hk] at d
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp d
  change Nat.card P.toSubgroup = 4
  rw [hk, show k = 2 by omega]
  norm_num

lemma syl_card3 (h : Nat.card G = 12) (P : Sylow 3 G) : Nat.card P = 3 := by
  have d : 3 ^ 1 ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card (by rw [h]; decide)
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have dg : 3 ^ k ∣ 12 := h ▸ hk ▸ P.toSubgroup.card_subgroup_dvd_card
  have : k < 2 := by
    by_contra c
    have := (pow_dvd_pow 3 (not_lt.mp c)).trans dg
    norm_num at this
  have k1 : 1 ≤ k := by
    rw [hk] at d
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp d
  change Nat.card P.toSubgroup = 3
  rw [hk, show k = 1 by omega, pow_one]

omit [Finite G] in
lemma norm_mul {p : ℕ} [Fact p.Prime] [Finite (Sylow p G)] (P : Sylow p G) :
    Nat.card (normalizer (P : Set G)) * Nat.card (Sylow p G) = Nat.card G := by
  rw [P.card_eq_index_normalizer]
  exact card_mul_index _

lemma exists_syl {p : ℕ} [Fact p.Prime] (S : Subgroup G) (hS : IsPGroup p S)
    (c : ∀ P : Sylow p G, Nat.card P = Nat.card S) : ∃ P : Sylow p G, (P : Subgroup G) = S := by
  obtain ⟨P, hP⟩ := hS.exists_le_sylow
  exact ⟨P, (eq_of_le_of_card_ge hP (c P).le).symm⟩

lemma one_sylow {p : ℕ} [Fact p.Prime] (S : Subgroup G) [S.Normal] (hS : IsPGroup p S)
    (c : ∀ P : Sylow p G, Nat.card P = Nat.card S) : Nat.card (Sylow p G) = 1 := by
  obtain ⟨P, hP⟩ := exists_syl S hS c
  have : (P : Subgroup G).Normal := hP ▸ inferInstance
  have := P.unique_of_normal this
  exact Nat.card_unique

lemma not_one {p : ℕ} [Fact p.Prime] (S : Subgroup G) (hS : IsPGroup p S)
    (c : ∀ P : Sylow p G, Nat.card P = Nat.card S) (g x : G) (hx : x ∈ S)
    (hg : g * x * g⁻¹ ∉ S) : Nat.card (Sylow p G) ≠ 1 := by
  intro h1
  obtain ⟨P, hP⟩ := exists_syl S hS c
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have : (P : Subgroup G).Normal := P.normal_of_subsingleton
  rw [hP] at this
  exact hg (this.conj_mem x hx g)

/-- Three Sylow 2-subgroups. -/
lemma three (h : Nat.card G = 12) (ne : Nat.card (Sylow 2 G) ≠ 1) :
    Nat.card (Sylow 2 G) = 3 := by
  let P : Sylow 2 G := default
  have d := P.card_dvd_index
  have i : (P : Subgroup G).index = 3 := by
    have := (P : Subgroup G).card_mul_index
    have c := syl_card2 h P
    change Nat.card (P : Subgroup G) = 4 at c
    rw [c, h] at this
    omega
  rw [i] at d
  exact ((Nat.dvd_prime Nat.prime_three).mp d).resolve_left ne

/-- Four Sylow 3-subgroups. -/
lemma four (h : Nat.card G = 12) (ne : Nat.card (Sylow 3 G) ≠ 1) :
    Nat.card (Sylow 3 G) = 4 := by
  let P : Sylow 3 G := default
  have d := P.card_dvd_index
  have i : (P : Subgroup G).index = 4 := by
    have := (P : Subgroup G).card_mul_index
    have c := syl_card3 h P
    change Nat.card (P : Subgroup G) = 3 at c
    rw [c, h] at this
    omega
  rw [i] at d
  have m := card_sylow_modEq_one 3 G
  have le := Nat.le_of_dvd (by norm_num) d
  have pos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
  unfold Nat.ModEq at m
  have : Nat.card (Sylow 3 G) ≠ 2 := fun e => by rw [e] at m; norm_num at m
  have : Nat.card (Sylow 3 G) ≠ 3 := fun e => by rw [e] at m; norm_num at m
  omega

/-- A normaliser no bigger than an abelian `P` centralises `P`. -/
lemma central_self (P : Subgroup G) (e : Nat.card (normalizer (P : Set G)) = Nat.card P)
    (ab : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) : Central P := by
  have eq : P = normalizer (P : Set G) := eq_of_le_of_card_ge le_normalizer e.le
  intro g hg x hx
  rw [← eq] at hg
  exact ab g hg x hx

omit [Finite G] in
lemma comm4 (P : Subgroup G) (h : Nat.card P = 4) : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := by
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := P) (by rw [h]; norm_num)
  intro x hx y hy
  exact congrArg Subtype.val (this.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

omit [Finite G] in
lemma comm3 (P : Subgroup G) (h : Nat.card P = 3) : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := by
  have : IsCyclic P := isCyclic_of_prime_card (p := 3) h
  let _ := IsCyclic.commGroup (α := P)
  intro x hx y hy
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : P) ⟨y, hy⟩)

lemma compl (N P : Subgroup G) (h : Nat.card N * Nat.card P = Nat.card G)
    (c : (Nat.card N).Coprime (Nat.card P)) : N.IsComplement' P :=
  isComplement'_of_card_mul_and_disjoint h (disjoint_of_coprime_natCard c)

/-- One row of the table: the Sylow `p`-subgroups have order `k`, are cyclic or not as `cyc`
says, have normaliser of order `n`, and are central in it or not as `c` says. -/
def Row (G : Type*) [Group G] (p k n : ℕ) (cyc c : Prop) : Prop :=
  Nonempty (Sylow p G) ∧ ∀ P : Sylow p G, Nat.card P = k ∧ (IsCyclic P ↔ cyc) ∧
    Nat.card (normalizer (P : Set G)) = n ∧ (Central (P : Subgroup G) ↔ c)

end Twelve

/-- The two rows of an abelian group of order 12. -/
lemma abelian_rows (G : Type*) [CommGroup G] [Finite G] (h : Nat.card G = 12) (N2 N3 : Subgroup G)
    (c2 : Nat.card N2 = 3) (c3 : Nat.card N3 = 4) (cyc2 : Prop)
    (h2 : ∀ P : Sylow 2 G, IsCyclic P ↔ cyc2) :
    (Row G 2 4 12 cyc2 True ∧ ∀ P : Sylow 2 G, N2.Normal ∧ N2.IsComplement' P.toSubgroup) ∧
    (Row G 3 3 12 True True ∧ ∀ P : Sylow 3 G, N3.Normal ∧ N3.IsComplement' P.toSubgroup) := by
  have nt : ∀ P : Subgroup G, Nat.card (normalizer (P : Set G)) = 12 := by
    intro P
    rw [normalizer_eq_top, card_top, h]
  have ct : ∀ P : Subgroup G, Central P := fun P g _ x _ => mul_comm g x
  refine ⟨⟨⟨inferInstance, fun P => ⟨syl_card2 h P, h2 P, nt _, iff_true_intro (ct _)⟩⟩, ?_⟩,
    ⟨⟨inferInstance, fun P => ⟨syl_card3 h P,
      iff_true_intro (isCyclic_of_prime_card (p := 3) (syl_card3 h P)), nt _,
      iff_true_intro (ct _)⟩⟩, ?_⟩⟩
  · intro P
    have c : Nat.card (P : Subgroup G) = 4 := syl_card2 h P
    exact ⟨inferInstance, compl _ _ (by rw [c2, c, h]) (by rw [c2, c]; decide)⟩
  · intro P
    have c : Nat.card (P : Subgroup G) = 3 := syl_card3 h P
    exact ⟨inferInstance, compl _ _ (by rw [c3, c, h]) (by rw [c3, c]; decide)⟩

/-- A subgroup given by a finite list. -/
def listSub {G : Type*} [Group G] [DecidableEq G] (l : List G) (h1 : (1 : G) ∈ l)
    (hm : ∀ a ∈ l, ∀ b ∈ l, a * b ∈ l) (hi : ∀ a ∈ l, a⁻¹ ∈ l) : Subgroup G where
  carrier := {x | x ∈ l}
  one_mem' := h1
  mul_mem' := fun a b => hm _ a _ b
  inv_mem' := fun a => hi _ a

lemma listSub_card {G : Type*} [Group G] [DecidableEq G] (l : List G) (h1 hm hi) (nd : l.Nodup) :
    Nat.card (listSub l h1 hm hi) = l.length := by
  have : Nat.card (listSub l h1 hm hi) = Nat.card {x // x ∈ l.toFinset} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => by rw [List.mem_toFinset]; rfl))
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup nd]

lemma a4_rows :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (Row (alternatingGroup (Fin 4)) 2 4 12 False False ∧
      ∀ P : Sylow 2 (alternatingGroup (Fin 4)), ¬ HasComplement P.toSubgroup) ∧
    (Row (alternatingGroup (Fin 4)) 3 3 3 True True ∧
      ∃ V : Subgroup (alternatingGroup (Fin 4)), V.Normal ∧ Nat.card V = 4 ∧ ¬ IsCyclic V ∧
        ∀ P : Sylow 3 (alternatingGroup (Fin 4)), V.IsComplement' P.toSubgroup) := by
  let G := alternatingGroup (Fin 4)
  have h : Nat.card G = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  let l : List G := [1, ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]
  let V := listSub l (by decide) (by decide) (by decide)
  have cV : Nat.card V = 4 := listSub_card l _ _ _ (by decide)
  have sq : ∀ v ∈ l, v * v = 1 := by decide
  have nV : V.Normal := by
    have key : ∀ x ∈ l, ∀ g : G, g * x * g⁻¹ ∈ l := by decide
    exact ⟨fun x hx g => key x hx g⟩
  have ncV : ¬ IsCyclic V := by
    intro c
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
    have : g ^ 2 = 1 := by
      rw [pow_two]
      exact Subtype.ext (sq g.1 g.2)
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg, cV] at this
    norm_num at this
  have pV : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by rw [cV]; norm_num)
  let t : G := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have ot : orderOf t = 3 := orderOf_eq_prime (by decide) (by decide)
  have cT : Nat.card (zpowers t) = 3 := by rw [Nat.card_zpowers, ot]
  have pT : IsPGroup 3 (zpowers t) := IsPGroup.of_card (n := 1) (by rw [cT, pow_one])
  have n4 : Nat.card (Sylow 3 G) = 4 := by
    refine four h (not_one (zpowers t) pT (fun P => (syl_card3 h P).trans cT.symm)
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ t (mem_zpowers _) ?_)
    intro m
    have c : (⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ : G) * t *
        (⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ : G)⁻¹ ∈ zpowers t := m
    have : Fintype (zpowers t) := Fintype.ofFinite _
    rw [mem_zpowers_iff_mem_range_orderOf, ot] at c
    revert c
    decide
  have one2 : Nat.card (Sylow 2 G) = 1 :=
    one_sylow V pV (fun P => (syl_card2 h P).trans cV.symm)
  refine ⟨h, ⟨⟨inferInstance, fun P => ?_⟩, ?_⟩, ⟨⟨inferInstance, fun P => ?_⟩, V, nV, cV, ncV, ?_⟩⟩
  · have c4 : Nat.card (P : Subgroup G) = 4 := syl_card2 h P
    have eP : (P : Subgroup G) = V := by
      obtain ⟨Q, hQ⟩ := exists_syl V pV (fun P => (syl_card2 h P).trans cV.symm)
      have : Subsingleton (Sylow 2 G) := (Nat.card_eq_one_iff_unique.mp one2).1
      rw [Subsingleton.elim P Q, hQ]
    have nt : normalizer ((P : Subgroup G) : Set G) = ⊤ := by
      rw [eP]; exact V.normalizer_eq_top
    refine ⟨c4, iff_false_intro ?_, ?_, iff_false_intro ?_⟩
    · rw [eP]; exact ncV
    · change Nat.card (normalizer ((P : Subgroup G) : Set G)) = 12
      rw [nt, card_top, h]
    · intro cen
      rw [Central, nt, eP] at cen
      have := cen t (mem_top _) ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
        (show _ ∈ l by decide)
      revert this
      decide
  · rintro P ⟨N, nN, c⟩
    have c3 : Nat.card N = 3 := by
      have := c.card_mul_card
      have c4 : Nat.card (P : Subgroup G) = 4 := syl_card2 h P
      rw [c4, h] at this
      omega
    have := one_sylow (p := 3) N (IsPGroup.of_card (n := 1) (by rw [c3, pow_one]))
      (fun Q => (syl_card3 h Q).trans c3.symm)
    exact absurd (this.symm.trans n4) (by norm_num)
  · have c3 : Nat.card (P : Subgroup G) = 3 := syl_card3 h P
    have nc : Nat.card (normalizer ((P : Subgroup G) : Set G)) = 3 := by
      have := norm_mul P
      rw [n4, h] at this
      change Nat.card (normalizer ((P : Subgroup G) : Set G)) * 4 = 12 at this
      omega
    exact ⟨c3, iff_true_intro (isCyclic_of_prime_card (p := 3) (syl_card3 h P)), nc,
      iff_true_intro (central_self _ (nc.trans c3.symm) (comm3 _ c3))⟩
  · intro P
    have c3 : Nat.card (P : Subgroup G) = 3 := syl_card3 h P
    exact compl _ _ (by rw [cV, c3, h]) (by rw [cV, c3]; decide)

open DihedralGroup in
lemma d6_rows :
    Nat.card (DihedralGroup 6) = 12 ∧
    (Row (DihedralGroup 6) 2 4 4 False True ∧
      (zpowers (r 2 : DihedralGroup 6)).Normal ∧
      Nat.card (zpowers (r 2 : DihedralGroup 6)) = 3 ∧
      ∀ P : Sylow 2 (DihedralGroup 6), (zpowers (r 2)).IsComplement' P.toSubgroup) ∧
    (Row (DihedralGroup 6) 3 3 12 True False ∧
      (∀ P : Sylow 3 (DihedralGroup 6), P.toSubgroup = zpowers (r 2)) ∧
      ∀ P : Sylow 3 (DihedralGroup 6), ¬ HasComplement P.toSubgroup) := by
  have h : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have o3 : orderOf (r 2 : DihedralGroup 6) = 3 := orderOf_eq_prime (by decide) (by decide)
  let l : List (DihedralGroup 6) := [1, r 2, r 4]
  let R := listSub l (by decide) (by decide) (by decide)
  have cR : Nat.card R = 3 := listSub_card l _ _ _ (by decide)
  have eR : zpowers (r 2 : DihedralGroup 6) = R :=
    eq_of_le_of_card_ge (zpowers_le.mpr (show _ ∈ l by decide))
      (by rw [cR, Nat.card_zpowers, o3])
  have nR : (zpowers (r 2 : DihedralGroup 6)).Normal := by
    rw [eR]
    have key : ∀ x ∈ l, ∀ g : DihedralGroup 6, g * x * g⁻¹ ∈ l := by decide
    exact ⟨fun x hx g => key x hx g⟩
  have cT : Nat.card (zpowers (r 2 : DihedralGroup 6)) = 3 := by rw [eR, cR]
  have pT : IsPGroup 3 (zpowers (r 2 : DihedralGroup 6)) :=
    IsPGroup.of_card (n := 1) (by rw [cT, pow_one])
  let m : List (DihedralGroup 6) := [1, r 3, sr 0, sr 3]
  let V := listSub m (by decide) (by decide) (by decide)
  have cV : Nat.card V = 4 := listSub_card m _ _ _ (by decide)
  have sq : ∀ v ∈ m, v * v = 1 := by decide
  have ncV : ¬ IsCyclic V := by
    intro c
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
    have : g ^ 2 = 1 := by
      rw [pow_two]
      exact Subtype.ext (sq g.1 g.2)
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg, cV] at this
    norm_num at this
  have pV : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by rw [cV]; norm_num)
  have n3 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 :=
    three h (not_one V pV (fun P => (syl_card2 h P).trans cV.symm) (r 1) (sr 0)
      (show _ ∈ m by decide) (show ¬ _ ∈ m by decide))
  have one3 : Nat.card (Sylow 3 (DihedralGroup 6)) = 1 :=
    one_sylow _ pT (fun P => (syl_card3 h P).trans cT.symm)
  have eP : ∀ P : Sylow 3 (DihedralGroup 6), P.toSubgroup = zpowers (r 2) := by
    intro P
    obtain ⟨Q, hQ⟩ := exists_syl _ pT (fun P => (syl_card3 h P).trans cT.symm)
    have : Subsingleton (Sylow 3 (DihedralGroup 6)) := (Nat.card_eq_one_iff_unique.mp one3).1
    rw [Subsingleton.elim P Q, hQ]
  refine ⟨h, ⟨⟨inferInstance, fun P => ?_⟩, nR, cT, ?_⟩,
    ⟨⟨inferInstance, fun P => ?_⟩, eP, ?_⟩⟩
  · have c4 : Nat.card (P : Subgroup (DihedralGroup 6)) = 4 := syl_card2 h P
    have nc : Nat.card (normalizer (P.toSubgroup : Set (DihedralGroup 6))) = 4 := by
      have := norm_mul P
      rw [n3, h] at this
      change Nat.card (normalizer (P.toSubgroup : Set (DihedralGroup 6))) * 3 = 12 at this
      omega
    obtain ⟨Q, hQ⟩ := exists_syl V pV (fun P => (syl_card2 h P).trans cV.symm)
    refine ⟨c4, iff_false_intro (fun c => ncV ?_), nc,
      iff_true_intro (central_self _ (nc.trans c4.symm) (comm4 _ c4))⟩
    have : IsCyclic Q := (P.equiv Q).isCyclic.mp c
    change IsCyclic (Q : Subgroup (DihedralGroup 6)) at this
    rwa [hQ] at this
  · intro P
    have c4 : Nat.card (P : Subgroup (DihedralGroup 6)) = 4 := syl_card2 h P
    exact compl _ _ (by rw [cT, c4, h]) (by rw [cT, c4]; decide)
  · have c3 : Nat.card (P : Subgroup (DihedralGroup 6)) = 3 := syl_card3 h P
    have nt : normalizer (P.toSubgroup : Set (DihedralGroup 6)) = ⊤ := by
      rw [eP]; exact normalizer_eq_top _
    refine ⟨c3, iff_true_intro (isCyclic_of_prime_card (p := 3) (syl_card3 h P)), ?_,
      iff_false_intro ?_⟩
    · change Nat.card (normalizer (P.toSubgroup : Set (DihedralGroup 6))) = 12
      rw [nt, card_top, h]
    · intro cen
      rw [Central, nt, eP] at cen
      have := cen (sr 0) (mem_top _) (r 2) (mem_zpowers _)
      revert this
      decide
  · rintro P ⟨N, nN, c⟩
    have c4 : Nat.card N = 4 := by
      have := c.card_mul_card
      have c3 : Nat.card (P : Subgroup (DihedralGroup 6)) = 3 := syl_card3 h P
      rw [c3, h] at this
      omega
    have := one_sylow (p := 2) N (IsPGroup.of_card (n := 2) (by rw [c4]; norm_num))
      (fun Q => (syl_card2 h Q).trans c4.symm)
    omega

open QuaternionGroup in
lemma dic3_rows :
    let c : QuaternionGroup 3 := a 2
    let d : QuaternionGroup 3 := xa 0
    (Nat.card (QuaternionGroup 3) = 12 ∧ c ^ 3 = 1 ∧ d ^ 4 = 1 ∧ d * c * d⁻¹ = c⁻¹ ∧
      orderOf c = 3 ∧ orderOf d = 4 ∧ closure {c, d} = ⊤) ∧
    (Row (QuaternionGroup 3) 2 4 4 True True ∧
      (∃ P : Sylow 2 (QuaternionGroup 3), P.toSubgroup = zpowers d) ∧
      (zpowers c).Normal ∧ Nat.card (zpowers c) = 3 ∧
      ∀ P : Sylow 2 (QuaternionGroup 3), (zpowers c).IsComplement' P.toSubgroup) ∧
    (Row (QuaternionGroup 3) 3 3 12 True False ∧
      (∀ P : Sylow 3 (QuaternionGroup 3), P.toSubgroup = zpowers c) ∧
      ∀ P : Sylow 3 (QuaternionGroup 3), ¬ HasComplement P.toSubgroup) := by
  intro c d
  have h : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have o3 : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
  have o4 : orderOf d = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have gen : closure {c, d} = ⊤ := by
    apply eq_top_of_card_eq
    have d3 : 3 ∣ Nat.card (closure {c, d}) := by
      have := card_dvd_of_le (show zpowers c ≤ closure {c, d} from
        zpowers_le.mpr (subset_closure (by simp)))
      rwa [Nat.card_zpowers, o3] at this
    have d4 : 4 ∣ Nat.card (closure {c, d}) := by
      have := card_dvd_of_le (show zpowers d ≤ closure {c, d} from
        zpowers_le.mpr (subset_closure (by simp)))
      rwa [Nat.card_zpowers, o4] at this
    have le := (closure {c, d}).card_le_card_group
    have pos : 0 < Nat.card (closure {c, d}) := Nat.card_pos
    omega
  let l : List (QuaternionGroup 3) := [1, a 2, a 4]
  let R := listSub l (by decide) (by decide) (by decide)
  have cR : Nat.card R = 3 := listSub_card l _ _ _ (by decide)
  have eR : zpowers c = R :=
    eq_of_le_of_card_ge (zpowers_le.mpr (show c ∈ l by decide))
      (by rw [cR, Nat.card_zpowers, o3])
  have nR : (zpowers c).Normal := by
    rw [eR]
    have key : ∀ x ∈ l, ∀ g : QuaternionGroup 3, g * x * g⁻¹ ∈ l := by decide
    exact ⟨fun x hx g => key x hx g⟩
  have cT : Nat.card (zpowers c) = 3 := by rw [eR, cR]
  have pT : IsPGroup 3 (zpowers c) := IsPGroup.of_card (n := 1) (by rw [cT, pow_one])
  let m : List (QuaternionGroup 3) := [1, xa 0, a 3, xa 3]
  let V := listSub m (by decide) (by decide) (by decide)
  have cV : Nat.card V = 4 := listSub_card m _ _ _ (by decide)
  have cD : Nat.card (zpowers d) = 4 := by rw [Nat.card_zpowers, o4]
  have eV : zpowers d = V :=
    eq_of_le_of_card_ge (zpowers_le.mpr (show d ∈ m by decide)) (by rw [cV, cD])
  have pD : IsPGroup 2 (zpowers d) := IsPGroup.of_card (n := 2) (by rw [cD]; norm_num)
  have n3 : Nat.card (Sylow 2 (QuaternionGroup 3)) = 3 := by
    refine three h (not_one (zpowers d) pD (fun P => (syl_card2 h P).trans cD.symm) c d
      (mem_zpowers _) ?_)
    rw [eV]
    exact (show ¬ c * d * c⁻¹ ∈ m by decide)
  have one3 : Nat.card (Sylow 3 (QuaternionGroup 3)) = 1 :=
    one_sylow _ pT (fun P => (syl_card3 h P).trans cT.symm)
  have eP : ∀ P : Sylow 3 (QuaternionGroup 3), P.toSubgroup = zpowers c := by
    intro P
    obtain ⟨Q, hQ⟩ := exists_syl _ pT (fun P => (syl_card3 h P).trans cT.symm)
    have : Subsingleton (Sylow 3 (QuaternionGroup 3)) := (Nat.card_eq_one_iff_unique.mp one3).1
    rw [Subsingleton.elim P Q, hQ]
  obtain ⟨Q, hQ⟩ := exists_syl (zpowers d) pD (fun P => (syl_card2 h P).trans cD.symm)
  refine ⟨⟨h, by decide, by decide, by decide, o3, o4, gen⟩,
    ⟨⟨inferInstance, fun P => ?_⟩, ⟨Q, hQ⟩, nR, cT, ?_⟩,
    ⟨⟨inferInstance, fun P => ?_⟩, eP, ?_⟩⟩
  · have c4 : Nat.card (P : Subgroup (QuaternionGroup 3)) = 4 := syl_card2 h P
    have nc : Nat.card (normalizer (P.toSubgroup : Set (QuaternionGroup 3))) = 4 := by
      have := norm_mul P
      rw [n3, h] at this
      change Nat.card (normalizer (P.toSubgroup : Set (QuaternionGroup 3))) * 3 = 12 at this
      omega
    refine ⟨c4, iff_true_intro ?_, nc,
      iff_true_intro (central_self _ (nc.trans c4.symm) (comm4 _ c4))⟩
    have : IsCyclic Q := by
      rw [hQ]; infer_instance
    exact (P.equiv Q).isCyclic.mpr this
  · intro P
    have c4 : Nat.card (P : Subgroup (QuaternionGroup 3)) = 4 := syl_card2 h P
    exact compl _ _ (by rw [cT, c4, h]) (by rw [cT, c4]; decide)
  · have c3 : Nat.card (P : Subgroup (QuaternionGroup 3)) = 3 := syl_card3 h P
    have nt : normalizer (P.toSubgroup : Set (QuaternionGroup 3)) = ⊤ := by
      rw [eP]; exact normalizer_eq_top _
    refine ⟨c3, iff_true_intro (isCyclic_of_prime_card (p := 3) (syl_card3 h P)), ?_,
      iff_false_intro ?_⟩
    · change Nat.card (normalizer (P.toSubgroup : Set (QuaternionGroup 3))) = 12
      rw [nt, card_top, h]
    · intro cen
      rw [Central, nt, eP] at cen
      have := cen d (mem_top _) c (mem_zpowers _)
      revert this
      decide
  · rintro P ⟨N, nN, k⟩
    have c4 : Nat.card N = 4 := by
      have := k.card_mul_card
      have c3 : Nat.card (P : Subgroup (QuaternionGroup 3)) = 3 := syl_card3 h P
      rw [c3, h] at this
      omega
    have := one_sylow (p := 2) N (IsPGroup.of_card (n := 2) (by rw [c4]; norm_num))
      (fun Q => (syl_card2 h Q).trans c4.symm)
    omega

open QuaternionGroup DihedralGroup in
/-- x.grp.extensions.burnside-normal-complement.01.solution -/
theorem table_order_twelve :
    (∃ N2 N3 : Subgroup (Multiplicative (ZMod 12)), Nat.card N2 = 3 ∧ Nat.card N3 = 4 ∧
      (Row (Multiplicative (ZMod 12)) 2 4 12 True True ∧
        ∀ P : Sylow 2 (Multiplicative (ZMod 12)), N2.Normal ∧ N2.IsComplement' P.toSubgroup) ∧
      (Row (Multiplicative (ZMod 12)) 3 3 12 True True ∧
        ∀ P : Sylow 3 (Multiplicative (ZMod 12)), N3.Normal ∧ N3.IsComplement' P.toSubgroup)) ∧
    (∃ N2 N3 : Subgroup (Multiplicative (ZMod 2 × ZMod 6)), Nat.card N2 = 3 ∧ Nat.card N3 = 4 ∧
      (Row (Multiplicative (ZMod 2 × ZMod 6)) 2 4 12 False True ∧
        ∀ P : Sylow 2 (Multiplicative (ZMod 2 × ZMod 6)), N2.Normal ∧ N2.IsComplement' P.toSubgroup) ∧
      (Row (Multiplicative (ZMod 2 × ZMod 6)) 3 3 12 True True ∧
        ∀ P : Sylow 3 (Multiplicative (ZMod 2 × ZMod 6)), N3.Normal ∧ N3.IsComplement' P.toSubgroup)) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (Row (alternatingGroup (Fin 4)) 2 4 12 False False ∧
        ∀ P : Sylow 2 (alternatingGroup (Fin 4)), ¬ HasComplement P.toSubgroup) ∧
      (Row (alternatingGroup (Fin 4)) 3 3 3 True True ∧
        ∃ V : Subgroup (alternatingGroup (Fin 4)), V.Normal ∧ Nat.card V = 4 ∧ ¬ IsCyclic V ∧
          ∀ P : Sylow 3 (alternatingGroup (Fin 4)), V.IsComplement' P.toSubgroup)) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧
      (Row (DihedralGroup 6) 2 4 4 False True ∧
        (zpowers (r 2 : DihedralGroup 6)).Normal ∧
        Nat.card (zpowers (r 2 : DihedralGroup 6)) = 3 ∧
        ∀ P : Sylow 2 (DihedralGroup 6), (zpowers (r 2)).IsComplement' P.toSubgroup) ∧
      (Row (DihedralGroup 6) 3 3 12 True False ∧
        (∀ P : Sylow 3 (DihedralGroup 6), P.toSubgroup = zpowers (r 2)) ∧
        ∀ P : Sylow 3 (DihedralGroup 6), ¬ HasComplement P.toSubgroup)) ∧
    (let c : QuaternionGroup 3 := a 2
      let d : QuaternionGroup 3 := xa 0
      (Nat.card (QuaternionGroup 3) = 12 ∧ c ^ 3 = 1 ∧ d ^ 4 = 1 ∧ d * c * d⁻¹ = c⁻¹ ∧
        orderOf c = 3 ∧ orderOf d = 4 ∧ closure {c, d} = ⊤) ∧
      (Row (QuaternionGroup 3) 2 4 4 True True ∧
        (∃ P : Sylow 2 (QuaternionGroup 3), P.toSubgroup = zpowers d) ∧
        (zpowers c).Normal ∧ Nat.card (zpowers c) = 3 ∧
        ∀ P : Sylow 2 (QuaternionGroup 3), (zpowers c).IsComplement' P.toSubgroup) ∧
      (Row (QuaternionGroup 3) 3 3 12 True False ∧
        (∀ P : Sylow 3 (QuaternionGroup 3), P.toSubgroup = zpowers c) ∧
        ∀ P : Sylow 3 (QuaternionGroup 3), ¬ HasComplement P.toSubgroup)) := by
  refine ⟨?_, ?_, a4_rows, d6_rows, dic3_rows⟩
  · let G := Multiplicative (ZMod 12)
    have h : Nat.card G = 12 := Nat.card_zmod 12
    let N2 : Subgroup G := zpowers (Multiplicative.ofAdd 4)
    let N3 : Subgroup G := zpowers (Multiplicative.ofAdd 3)
    have c2 : Nat.card N2 = 3 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    have c3 : Nat.card N3 = 4 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have cyc : ∀ P : Sylow 2 G, IsCyclic P ↔ True := fun P =>
      iff_true_intro (inferInstanceAs (IsCyclic (P : Subgroup G)))
    exact ⟨N2, N3, c2, c3, abelian_rows G h N2 N3 c2 c3 True cyc⟩
  · let G := Multiplicative (ZMod 2 × ZMod 6)
    have h : Nat.card G = 12 := by
      rw [Nat.card_eq_fintype_card]; rfl
    let l : List G := [Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (0, 3),
      Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 3)]
    let V := listSub l (by decide) (by decide) (by decide)
    have cV : Nat.card V = 4 := listSub_card l _ _ _ (by decide)
    have sq : ∀ v ∈ l, v * v = 1 := by decide
    let N2 : Subgroup G := zpowers (Multiplicative.ofAdd (0, 2))
    have c2 : Nat.card N2 = 3 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    have ncV : ¬ IsCyclic V := by
      intro c
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
      have : g ^ 2 = 1 := by
        rw [pow_two]
        exact Subtype.ext (sq g.1 g.2)
      have := orderOf_dvd_of_pow_eq_one this
      rw [hg, cV] at this
      norm_num at this
    have pV : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by rw [cV]; norm_num)
    have cyc : ∀ P : Sylow 2 G, IsCyclic P ↔ False := by
      intro P
      refine iff_false_intro (fun c => ncV ?_)
      obtain ⟨Q, hQ⟩ := exists_syl V pV (fun P => (syl_card2 h P).trans cV.symm)
      have : IsCyclic Q := (P.equiv Q).isCyclic.mp c
      change IsCyclic (Q : Subgroup G) at this
      rwa [hQ] at this
    exact ⟨N2, V, c2, cV, abelian_rows G h N2 V c2 cV False cyc⟩

end Arche.Lessons.Sol.L5.B1
