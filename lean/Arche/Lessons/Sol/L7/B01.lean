import Mathlib

/-!
Certificates for eight worked solutions (batch L7 B01): indecomposable groups 12 to 17 and
Jordan–Hölder 1 and 2.
-/

namespace Arche.Lessons.Sol.L7.B01

open scoped commutatorElement

/-- Indecomposable: non-trivial, and no splitting into two non-trivial normal subgroups. -/
def Indec (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ H K : Subgroup G, H.Normal → K.Normal → H ⊓ K = ⊥ → H ⊔ K = ⊤ → H = ⊥ ∨ K = ⊥

lemma cyc_le {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (A B : Subgroup Q)
    (h : Nat.card A ∣ Nat.card B) : A ≤ B := by
  classical
  have := Fintype.ofFinite Q
  set d := Nat.card B with hd
  have hdpos : 0 < d := Nat.card_pos
  let S : Finset Q := Finset.univ.filter fun x => x ^ d = 1
  have hBS : (B : Set Q).toFinset ⊆ S := by
    intro x hx
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hx
    have : (⟨x, hx⟩ : B) ^ d = 1 := pow_card_eq_one'
    simpa [S] using congrArg Subtype.val this
  have hcard : (B : Set Q).toFinset.card = d := by
    rw [Set.toFinset_card, hd, Nat.card_eq_fintype_card]; rfl
  have heq : (B : Set Q).toFinset = S :=
    Finset.eq_of_subset_of_card_le hBS (hcard ▸ IsCyclic.card_pow_eq_one_le hdpos)
  intro x hx
  have : (⟨x, hx⟩ : A) ^ d = 1 := by
    obtain ⟨k, hk⟩ := h
    rw [hk, pow_mul, pow_card_eq_one', one_pow]
  have : x ∈ S := by simpa [S] using congrArg Subtype.val this
  rw [← heq] at this
  simpa using this

lemma chain {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (hq : IsPrimePow (Nat.card Q))
    (A B : Subgroup Q) : A ≤ B ∨ B ≤ A := by
  obtain ⟨p, n, hp, _, hn⟩ := hq
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp').mp (hn ▸ Subgroup.card_subgroup_dvd_card A)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp').mp (hn ▸ Subgroup.card_subgroup_dvd_card B)
  rcases le_total a b with h | h
  · exact .inl (cyc_le A B (by rw [ha, hb]; exact pow_dvd_pow p h))
  · exact .inr (cyc_le B A (by rw [ha, hb]; exact pow_dvd_pow p h))

lemma part12a (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G]
    [IsCyclic (Group.Abelianization G)] (hq : IsPrimePow (Nat.card (Group.Abelianization G))) : Indec G := by
  have : Finite (Group.Abelianization G) := Nat.finite_of_card_ne_zero hq.one_lt.ne_bot
  refine ⟨inferInstance, ?_⟩
  intro H K hH hK hd hs
  have key : ∀ H K : Subgroup G, H.Normal → K.Normal → H ⊓ K = ⊥ → H ⊔ K = ⊤ →
      H.map (Group.Abelianization.of) ≤ K.map (Group.Abelianization.of) → H = ⊥ := by
    intro H K hH hK hd hs hle
    have hsurj : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
      QuotientGroup.mk_surjective
    have h1 : K.map (Group.Abelianization.of : G →* Group.Abelianization G) = ⊤ := by
      have := congrArg (Subgroup.map (Group.Abelianization.of : G →* Group.Abelianization G)) hs
      rw [Subgroup.map_sup, sup_eq_right.mpr hle, Subgroup.map_top_of_surjective _ hsurj] at this
      exact this
    have h2 : K ⊔ commutator G = ⊤ := by
      have := congrArg (Subgroup.comap (Group.Abelianization.of : G →* Group.Abelianization G)) h1
      rwa [Subgroup.comap_map_eq, Group.Abelianization.ker_of, Subgroup.comap_top] at this
    have hsm : Function.Surjective (QuotientGroup.mk' K) := QuotientGroup.mk'_surjective K
    have h3 : commutator (G ⧸ K) = ⊤ := by
      have e1 : (commutator G).map (QuotientGroup.mk' K) = commutator (G ⧸ K) := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective _ hsm]
      have := congrArg (Subgroup.map (QuotientGroup.mk' K)) h2
      rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
        Subgroup.map_top_of_surjective _ hsm, e1] at this
    have h4 : Subsingleton (G ⧸ K) := by
      by_contra h
      rw [not_subsingleton_iff_nontrivial] at h
      have := Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ K)
      rw [h3] at this
      exact lt_irrefl _ this
    have h5 : K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [← QuotientGroup.eq_one_iff]
      exact Subsingleton.elim _ _
    rwa [h5, inf_top_eq] at hd
  rcases chain hq (H.map Group.Abelianization.of) (K.map Group.Abelianization.of) with h | h
  · exact .inl (key H K hH hK hd hs h)
  · exact .inr (key K H hK hH (inf_comm H K ▸ hd) (sup_comm H K ▸ hs) h)

lemma solv_of_comm_commutator (G : Type*) [Group G]
    (h : ∀ a ∈ commutator G, ∀ b ∈ commutator G, a * b = b * a) : Group.IsSolvable G := by
  have : Group.IsSolvable (commutator G) :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (h a a.2 b b.2)
  have : Group.IsSolvable (Group.Abelianization G) := Group.isSolvable_of_comm fun a b => mul_comm a b
  refine Group.isSolvable_of_ker_le_range (commutator G).subtype
    (Group.Abelianization.of : G →* Group.Abelianization G) ?_
  rw [Group.Abelianization.ker_of, Subgroup.range_subtype]

abbrev S4 := Equiv.Perm (Fin 4)
abbrev A4 := alternatingGroup (Fin 4)

def V : Subgroup A4 where
  carrier := {x | x * x = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← mul_inv_rev, ha, inv_one]

instance : DecidablePred (· ∈ V) := fun x => inferInstanceAs (Decidable (x * x = 1))

lemma commA4 : commutator A4 = V := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have : ∀ a b : A4, ⁅a, b⁆ ∈ V := by decide +kernel
    exact this a b
  · intro v hv
    have : ∀ v : A4, v ∈ V → ∃ a b : A4, ⁅a, b⁆ = v := by decide +kernel
    obtain ⟨a, b, h⟩ := this v hv
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma solvA4 : Group.IsSolvable A4 := by
  apply solv_of_comm_commutator
  rw [commA4]
  have : ∀ a b : A4, a ∈ V → b ∈ V → a * b = b * a := by decide +kernel
  exact fun a ha b hb => this a b ha hb

lemma cardA4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma idxA4 : (commutator A4).index = 3 := by
  have h := Subgroup.card_mul_index V
  have hV : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [hV, cardA4] at h
  rw [commA4]; omega

lemma commS4 : commutator S4 = alternatingGroup (Fin 4) := by
  apply le_antisymm
  · exact Group.Abelianization.commutator_le_ker (Equiv.Perm.sign : S4 →* ℤˣ)
  · intro v hv
    have : ∀ v : S4, Equiv.Perm.sign v = 1 → ∃ a b : S4, ⁅a, b⁆ = v := by decide +kernel
    obtain ⟨a, b, h⟩ := this v (Equiv.Perm.mem_alternatingGroup.mp hv)
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma solvS4 : Group.IsSolvable S4 := by
  have := solvA4
  have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm fun a b => mul_comm a b
  refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 4)).subtype
    (Equiv.Perm.sign : S4 →* ℤˣ) ?_
  rw [Subgroup.range_subtype]
  exact le_of_eq rfl

lemma idxS4 : (commutator S4).index = 2 := by
  rw [commS4]; exact alternatingGroup.index_eq_two

lemma indec_of_index (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] (p : ℕ)
    (hp : p.Prime) (h : (commutator G).index = p) : Indec G := by
  have hc : Nat.card (Group.Abelianization G) = p := h
  have := Fact.mk hp
  have : IsCyclic (Group.Abelianization G) := isCyclic_of_prime_card hc
  exact part12a G (hc ▸ hp.isPrimePow)

lemma order21 (G : Type*) [Group G] (hG : Nat.card G = 21) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    Group.IsSolvable G ∧ (commutator G).index = 3 ∧ Nat.card (commutator G) = 7 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  have := Fact.mk (show Nat.Prime 3 by norm_num)
  obtain P : Sylow 7 G := Classical.arbitrary _
  have hP : Nat.card P = 7 := by
    rw [P.card_eq_multiplicity, hG]
    have : (21 : ℕ).factorization 7 = 1 := by
      rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization (show Nat.Prime 3 by norm_num),
        Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]
    rw [this, pow_one]
  have hidx : (P : Subgroup G).index = 3 := by
    have h := Subgroup.card_mul_index (P : Subgroup G)
    rw [hG] at h
    change Nat.card P * _ = 21 at h
    rw [hP] at h; omega
  have hPn : (P : Subgroup G).Normal := by
    have h1 := card_sylow_modEq_one 7 G
    have h2 := P.card_dvd_index
    rw [hidx] at h2
    have h3 : Nat.card (Sylow 7 G) = 1 := by
      rcases (Nat.dvd_prime (by norm_num)).mp h2 with h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (by decide)
    have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp h3).1
    exact P.normal_of_subsingleton
  have hq : Nat.card (G ⧸ (P : Subgroup G)) = 3 := hidx
  have hcyc : IsCyclic (G ⧸ (P : Subgroup G)) := isCyclic_of_prime_card hq
  have hqc : ∀ a b : G ⧸ (P : Subgroup G), a * b = b * a := by
    let := IsCyclic.commGroup (α := G ⧸ (P : Subgroup G))
    exact fun a b => mul_comm a b
  have hle : commutator G ≤ P := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (P : Subgroup G) ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hqc _ _
  have hne : commutator G ≠ ⊥ := by
    intro h
    apply hnc
    intro a b
    have : ⁅a, b⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  have hc7 : Nat.card (commutator G) = 7 := by
    have := Subgroup.card_dvd_of_le hle
    change _ ∣ Nat.card P at this
    rw [hP] at this
    rcases (Nat.dvd_prime (by norm_num)).mp this with h | h
    · exact absurd (Subgroup.eq_bot_of_card_eq _ h) hne
    · exact h
  have hcom : commutator G = P := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hc7]
    exact hP.le
  refine ⟨?_, ?_, hc7⟩
  · apply solv_of_comm_commutator
    have : IsCyclic (commutator G) := isCyclic_of_prime_card hc7
    let := IsCyclic.commGroup (α := commutator G)
    intro a ha b hb
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : commutator G) ⟨b, hb⟩)
  · rw [hcom, hidx]

abbrev C7 := Multiplicative (ZMod 7)
abbrev C3 := Multiplicative (ZMod 3)

def dbl : MulAut C7 where
  toFun x := Multiplicative.ofAdd (2 * x.toAdd)
  invFun x := Multiplicative.ofAdd (4 * x.toAdd)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

lemma dbl3 : dbl ^ 3 = 1 := by
  apply MulEquiv.ext
  unfold dbl
  decide

def act : C3 →* MulAut C7 where
  toFun z := dbl ^ z.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ dbl3]

lemma exists21 : ∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ a b : G, a * b = b * a := by
  refine ⟨C7 ⋊[act] C3, inferInstance, ?_, ?_⟩
  · rw [SemidirectProduct.card]
    simp [Nat.card_eq_fintype_card]
  · intro h
    have := congrArg SemidirectProduct.left
      (h (SemidirectProduct.inr (Multiplicative.ofAdd 1))
        (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, one_mul, mul_one] at this
    revert this
    unfold act dbl
    decide

abbrev A5 := alternatingGroup (Fin 5)

lemma commA5 : commutator A5 = ⊤ := by
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hn : (commutator A5).Normal := inferInstance
  rcases hn.eq_bot_or_eq_top with h | h
  · have hc : ∀ a b : A5, a * b = b * a := by
      intro a b
      have : ⁅a, b⁆ ∈ commutator A5 :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rwa [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact absurd hc (by decide +kernel)
  · exact h

/-- x.grp.series.indecomposable-groups.12.solution -/
theorem indecomposable_12 :
    (∀ (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] [IsCyclic (Group.Abelianization G)],
      IsPrimePow (Nat.card (Group.Abelianization G)) → Indec G) ∧
    (Group.IsSolvable S4 ∧ commutator S4 = alternatingGroup (Fin 4) ∧ (commutator S4).index = 2 ∧
      Indec S4) ∧
    (Group.IsSolvable A4 ∧ commutator A4 = V ∧ (∀ x : A4, x ∈ V ↔ x * x = 1) ∧
      (commutator A4).index = 3 ∧ Indec A4) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 21 → (¬ ∀ a b : G, a * b = b * a) →
      Group.IsSolvable G ∧ Nat.card (commutator G) = 7 ∧ (commutator G).index = 3 ∧ Indec G) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ a b : G, a * b = b * a) ∧
    (commutator A5 = ⊤ ∧
      commutator (A5 × Multiplicative (ZMod 2)) = (⊤ : Subgroup A5).prod ⊥ ∧
      Nat.card (Group.Abelianization (A5 × Multiplicative (ZMod 2))) = 2 ∧
      IsCyclic (Group.Abelianization (A5 × Multiplicative (ZMod 2))) ∧
      ¬ Group.IsSolvable (A5 × Multiplicative (ZMod 2)) ∧
      ¬ Indec (A5 × Multiplicative (ZMod 2))) := by
  refine ⟨?_, ?_, ?_, ?_, exists21, ?_⟩
  · intro G _ _ _ _ h
    exact part12a G h
  · have := solvS4
    exact ⟨this, commS4, idxS4, indec_of_index S4 2 Nat.prime_two idxS4⟩
  · have := solvA4
    have : Nontrivial A4 := Finite.one_lt_card_iff_nontrivial.mp (by rw [cardA4]; norm_num)
    exact ⟨‹_›, commA4, fun _ => Iff.rfl, idxA4, indec_of_index A4 3 Nat.prime_three idxA4⟩
  · intro G _ hG hnc
    obtain ⟨h1, h2, h3⟩ := order21 G hG hnc
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact ⟨h1, h3, h2, indec_of_index G 3 Nat.prime_three h2⟩
  · have hcomm : commutator (A5 × Multiplicative (ZMod 2)) = (⊤ : Subgroup A5).prod ⊥ := by
      apply le_antisymm
      · have := Group.Abelianization.commutator_le_ker
          (MonoidHom.snd A5 (Multiplicative (ZMod 2)))
        refine this.trans ?_
        intro x hx
        exact ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr hx⟩
      · rintro ⟨a, b⟩ ⟨_, hb⟩
        have hb : b = 1 := Subgroup.mem_bot.mp hb
        subst hb
        have ha : a ∈ commutator A5 := by rw [commA5]; trivial
        have : (commutator A5).map (MonoidHom.inl A5 (Multiplicative (ZMod 2))) ≤
            commutator (A5 × Multiplicative (ZMod 2)) := by
          rw [commutator_def, commutator_def, Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        exact this ⟨a, ha, rfl⟩
    have hcard : Nat.card (Group.Abelianization (A5 × Multiplicative (ZMod 2))) = 2 := by
      change (commutator (A5 × Multiplicative (ZMod 2))).index = 2
      rw [hcomm, Subgroup.index_prod]
      simp
    have := Fact.mk Nat.prime_two
    refine ⟨commA5, hcomm, hcard, isCyclic_of_prime_card hcard, ?_, ?_⟩
    · intro h
      have : Group.IsSolvable A5 := Group.isSolvable_of_isSolvable_injective
        (f := MonoidHom.inl A5 (Multiplicative (ZMod 2))) (fun a b h => (Prod.ext_iff.mp h).1)
      have : Nontrivial A5 := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [Nat.card_eq_fintype_card]; decide +kernel)
      have := Group.IsSolvable.commutator_lt_top_of_nontrivial A5
      rw [commA5] at this
      exact lt_irrefl _ this
    · intro h
      have h1 := h.2 ((⊤ : Subgroup A5).prod ⊥) ((⊥ : Subgroup A5).prod ⊤)
        inferInstance inferInstance
        (by
          rw [eq_bot_iff]
          rintro x ⟨⟨_, h2⟩, ⟨h1, _⟩⟩
          exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp h1) (Subgroup.mem_bot.mp h2)))
        (by
          rw [eq_top_iff]
          rintro ⟨a, b⟩ _
          have : ((a, b) : A5 × Multiplicative (ZMod 2)) = (a, 1) * (1, b) := by simp
          rw [this]
          exact Subgroup.mul_mem_sup ⟨trivial, Subgroup.mem_bot.mpr rfl⟩
            ⟨Subgroup.mem_bot.mpr rfl, trivial⟩)
      have : Nontrivial A5 := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [Nat.card_eq_fintype_card]; decide +kernel)
      rcases h1 with h1 | h1
      · obtain ⟨a, ha⟩ := exists_ne (1 : A5)
        have : ((a, 1) : A5 × Multiplicative (ZMod 2)) ∈ (⊤ : Subgroup A5).prod ⊥ :=
          ⟨trivial, Subgroup.mem_bot.mpr rfl⟩
        rw [h1, Subgroup.mem_bot] at this
        exact ha (Prod.ext_iff.mp this).1
      · have : ((1, Multiplicative.ofAdd 1) : A5 × Multiplicative (ZMod 2)) ∈
            (⊥ : Subgroup A5).prod ⊤ := ⟨Subgroup.mem_bot.mpr rfl, trivial⟩
        rw [h1, Subgroup.mem_bot] at this
        exact one_ne_zero (α := ZMod 2) (ofAdd_eq_one.mp (Prod.ext_iff.mp this).2)

/-! ### Internal direct products of several subgroups -/

lemma card_sup_mul_inf {G : Type*} [Group G] [Finite G] (A B : Subgroup G) [B.Normal] :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  have h1 : Nat.card B * B.relIndex (A ⊔ B) = Nat.card (A ⊔ B : Subgroup G) := by
    have := Subgroup.card_mul_index (B.subgroupOf (A ⊔ B))
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : B ≤ A ⊔ B)).toEquiv] at this
  have h2 : Nat.card (A ⊓ B : Subgroup G) * B.relIndex A = Nat.card A := by
    have := Subgroup.card_mul_index (B.subgroupOf A)
    have e : Nat.card (B.subgroupOf A) = Nat.card (A ⊓ B : Subgroup G) := by
      rw [← Subgroup.inf_subgroupOf_left]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : A ⊓ B ≤ A)).toEquiv
    rwa [e] at this
  rw [Subgroup.relIndex_sup_right] at h1
  rw [← h1, ← h2]; ring

lemma card_finsetSup_le {G : Type*} [Group G] [Finite G] {ι : Type*} [DecidableEq ι]
    (H : ι → Subgroup G) (hn : ∀ i, (H i).Normal) (s : Finset ι) :
    (s.sup H).Normal ∧ Nat.card (s.sup H : Subgroup G) ≤ ∏ i ∈ s, Nat.card (H i) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨?_, ?_⟩
    · rw [Finset.sup_empty]; infer_instance
    · simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih
    have := hn a
    rw [Finset.sup_insert, Finset.prod_insert ha]
    refine ⟨inferInstance, ?_⟩
    have h := card_sup_mul_inf (H a) (s.sup H)
    have : 0 < Nat.card (H a ⊓ s.sup H : Subgroup G) := Nat.card_pos
    calc Nat.card (H a ⊔ s.sup H : Subgroup G)
        ≤ Nat.card (H a ⊔ s.sup H : Subgroup G) * Nat.card (H a ⊓ s.sup H : Subgroup G) :=
          Nat.le_mul_of_pos_right _ this
      _ = _ := h
      _ ≤ _ := Nat.mul_le_mul_left _ h2

structure Good {G : Type*} [Group G] {r : ℕ} (H : Fin r → Subgroup G) : Prop where
  normal : ∀ i, (H i).Normal
  ne : ∀ i, H i ≠ ⊥
  gen : ⨆ i, H i = ⊤
  card : ∏ i, Nat.card (H i) = Nat.card G

lemma Good.indep {G : Type*} [Group G] [Finite G] {r : ℕ} {H : Fin r → Subgroup G} (h : Good H) :
    iSupIndep H := by
  intro i
  set s := Finset.univ.erase i with hs
  have e : (⨆ j, ⨆ _ : j ≠ i, H j) = s.sup H := by
    rw [Finset.sup_eq_iSup]
    simp [hs]
  rw [e, disjoint_iff]
  obtain ⟨hn, hle⟩ := card_finsetSup_le H h.normal s
  have htop : H i ⊔ s.sup H = ⊤ := by
    rw [← h.gen, ← Finset.sup_univ_eq_iSup, ← Finset.insert_erase (Finset.mem_univ i),
      Finset.sup_insert]
  have h1 := card_sup_mul_inf (H i) (s.sup H)
  rw [htop, Subgroup.card_top, ← h.card, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← hs] at h1
  have h2 : Nat.card (H i ⊓ s.sup H : Subgroup G) ≤ 1 := by
    have h3 := h1.le.trans (Nat.mul_le_mul_left (Nat.card (H i)) hle)
    refine Nat.le_of_mul_le_mul_left (c := Nat.card (H i) * ∏ j ∈ s, Nat.card (H j)) ?_
      (Nat.mul_pos Nat.card_pos (Finset.prod_pos fun _ _ => Nat.card_pos))
    rwa [mul_one]
  exact Subgroup.eq_bot_of_card_le _ h2

lemma Good.bound {G : Type*} [Group G] [Finite G] {r : ℕ} {H : Fin r → Subgroup G} (h : Good H) :
    r ≤ (Nat.card G).primeFactorsList.length := by
  have key : ∀ s : Finset (Fin r), s.card ≤ (∏ i ∈ s, Nat.card (H i)).primeFactorsList.length := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      have h2 : 1 < Nat.card (H a) := (Subgroup.one_lt_card_iff_ne_bot _).mpr (h.ne a)
      have h3 : (∏ i ∈ s, Nat.card (H i)) ≠ 0 :=
        (Finset.prod_pos fun _ _ => Nat.card_pos).ne'
      rw [(Nat.perm_primeFactorsList_mul (by omega) h3).length_eq, List.length_append]
      have h4 : 0 < (Nat.card (H a)).primeFactorsList.length := by
        rw [List.length_pos_iff, Ne, Nat.primeFactorsList_eq_nil]; omega
      omega
  have := key Finset.univ
  rwa [h.card, Finset.card_univ, Fintype.card_fin] at this

lemma Good.split {G : Type*} [Group G] [Finite G] {r : ℕ} {H : Fin r → Subgroup G} (h : Good H)
    (i : Fin r) (hi : ¬ Indec (H i)) : ∃ H' : Fin (r + 1) → Subgroup G, Good H' := by
  have hnt : Nontrivial (H i) := (Subgroup.nontrivial_iff_ne_bot _).mpr (h.ne i)
  have : ∃ A B : Subgroup (H i), A.Normal ∧ B.Normal ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧ A ≠ ⊥ ∧ B ≠ ⊥ := by
    by_contra hc
    apply hi
    refine ⟨hnt, fun A B hA hB h1 h2 => ?_⟩
    by_contra h3
    rw [not_or] at h3
    exact hc ⟨A, B, hA, hB, h1, h2, h3.1, h3.2⟩
  obtain ⟨A, B, hA, hB, hd, hs, hA0, hB0⟩ := this
  set A' := A.map (H i).subtype with hA'
  set B' := B.map (H i).subtype with hB'
  have inj : Function.Injective (H i).subtype := Subtype.val_injective
  have hsup : A' ⊔ B' = H i := by
    rw [hA', hB', ← Subgroup.map_sup, hs, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hcen : ∀ j, j ≠ i → ∀ x ∈ H j, ∀ y ∈ H i, Commute x y := by
    intro j hj x hx y hy
    exact Subgroup.commute_of_normal_of_disjoint _ _ (h.normal j) (h.normal i)
      (h.indep.pairwiseDisjoint hj) x y hx hy
  have hnorm : ∀ C : Subgroup (H i), C.Normal → (C.map (H i).subtype).Normal := by
    intro C hC
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h.gen, iSup_le_iff]
    intro j g hg
    rw [Subgroup.mem_normalizer_iff]
    have conj : ∀ (g : G), g ∈ H j → ∀ x ∈ C.map (H i).subtype,
        g * x * g⁻¹ ∈ C.map (H i).subtype := by
      intro g hg x hx
      obtain ⟨c, hc, rfl⟩ := hx
      by_cases hj : j = i
      · subst hj
        exact ⟨⟨g, hg⟩ * c * ⟨g, hg⟩⁻¹, hC.conj_mem c hc _, rfl⟩
      · have := hcen j hj g hg c c.2
        change g * (c : G) * g⁻¹ ∈ _
        rw [this.eq, mul_inv_cancel_right]
        exact ⟨c, hc, rfl⟩
    intro x
    refine ⟨conj g hg x, fun hx => ?_⟩
    have := conj g⁻¹ (inv_mem hg) _ hx
    simpa [mul_assoc] using this
  have hcard : Nat.card A' * Nat.card B' = Nat.card (H i) := by
    have := card_sup_mul_inf A B
    rw [hd, hs, Subgroup.card_top, Subgroup.card_bot, mul_one] at this
    rw [this, hA', hB', Subgroup.card_map_of_injective inj, Subgroup.card_map_of_injective inj]
  refine ⟨Fin.cons B' (Function.update H i A'), ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact hnorm B hB
    · intro k
      rw [Fin.cons_succ]
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact hnorm A hA
      · rw [Function.update_of_ne hk]; exact h.normal k
  · intro j
    refine Fin.cases ?_ ?_ j
    · rw [Fin.cons_zero, hB', Ne, Subgroup.map_eq_bot_iff_of_injective _ inj]; exact hB0
    · intro k
      rw [Fin.cons_succ]
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, hA', Ne, Subgroup.map_eq_bot_iff_of_injective _ inj]; exact hA0
      · rw [Function.update_of_ne hk]; exact h.ne k
  · rw [eq_top_iff, ← h.gen, iSup_le_iff]
    intro k
    have le0 := le_iSup (Fin.cons B' (Function.update H i A') : Fin (r + 1) → Subgroup G)
    by_cases hk : k = i
    · subst hk
      rw [← hsup]
      refine sup_le ?_ ?_
      · have := le0 k.succ
        rwa [Fin.cons_succ, Function.update_self] at this
      · have := le0 0
        rwa [Fin.cons_zero] at this
    · have := le0 k.succ
      rwa [Fin.cons_succ, Function.update_of_ne hk] at this
  · rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← h.card, ← Finset.mul_prod_erase Finset.univ (fun k => Nat.card (H k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => Nat.card (Function.update H i A' k))
        (Finset.mem_univ i), Function.update_self]
    have : ∏ x ∈ Finset.univ.erase i, Nat.card (Function.update H i A' x) =
        ∏ x ∈ Finset.univ.erase i, Nat.card (H x) :=
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [this, ← hcard]; ring

lemma prod_card_of_indep {G : Type*} [Group G] [Finite G] {r : ℕ} (H : Fin r → Subgroup G)
    (hn : ∀ i, (H i).Normal) (hi : iSupIndep H) (hg : ⨆ i, H i = ⊤) :
    ∏ i, Nat.card (H i) = Nat.card G := by
  classical
  have hc : Pairwise fun i j => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y := by
    intro i j hij x y hx hy
    exact Subgroup.commute_of_normal_of_disjoint _ _ (hn i) (hn j) (hi.pairwiseDisjoint hij)
      x y hx hy
  have hb : Function.Bijective (Subgroup.noncommPiCoprod hc) := by
    refine ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep hi, ?_⟩
    rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, hg]
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_pi]

/-- x.grp.series.indecomposable-groups.13.solution -/
theorem indecomposable_13 (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    (∃ (r : ℕ) (H : Fin r → Subgroup G), 0 < r ∧ (∀ i, (H i).Normal) ∧ (∀ i, Indec (H i)) ∧
      iSupIndep H ∧ ⨆ i, H i = ⊤) ∧
    (∀ (r : ℕ) (H : Fin r → Subgroup G), (∀ i, (H i).Normal) → (∀ i, H i ≠ ⊥) →
      iSupIndep H → ⨆ i, H i = ⊤ → r ≤ (Nat.card G).primeFactorsList.length) := by
  classical
  refine ⟨?_, fun r H h1 h2 h3 h4 =>
    Good.bound ⟨h1, h2, h4, prod_card_of_indep H h1 h3 h4⟩⟩
  let P : ℕ → Prop := fun r => ∃ H : Fin r → Subgroup G, Good H
  have P1 : P 1 := by
    refine ⟨fun _ => ⊤, fun _ => inferInstance, fun _ => ?_, ?_, ?_⟩
    · exact fun h => (top_ne_bot (α := Subgroup G)) h
    · exact iSup_const
    · simp
  set N := (Nat.card G).primeFactorsList.length with hN
  have h1N : 1 ≤ N := by
    obtain ⟨H, h⟩ := P1
    exact h.bound
  set m := Nat.findGreatest P N with hm
  have Pm : P m := Nat.findGreatest_spec h1N P1
  have m1 : 1 ≤ m := Nat.le_findGreatest h1N P1
  obtain ⟨H, h⟩ := Pm
  refine ⟨m, H, m1, h.normal, fun i => ?_, h.indep, h.gen⟩
  by_contra hi
  obtain ⟨H', h'⟩ := h.split i hi
  have : m + 1 ≤ m := Nat.le_findGreatest (P := P) h'.bound ⟨H', h'⟩
  omega

/-! ### Exercise 14 -/

section E14

variable (p : ℕ) [hp : Fact p.Prime]

abbrev Gp := ZMod p × ZMod (p ^ 2)

def hgen (t : ZMod p) : Gp p := (1, (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2)))
def kgen (s : ZMod p) : Gp p := (s, 1)

abbrev red : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

omit hp in
lemma p_sq_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← pow_two]; exact ZMod.natCast_self _

lemma p_ne_zero : (p : ZMod (p ^ 2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hp.out.pos h
  have h2 := hp.out.one_lt
  nlinarith

lemma mul_red_zero (m : ZMod (p ^ 2)) (h : red p m = 0) : ∃ c : ℕ, m = (p : ZMod (p ^ 2)) * c := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : ((m.val : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]

lemma order_h (t : ZMod p) : addOrderOf (hgen p t) = p := by
  apply addOrderOf_eq_prime
  · ext
    · simp [hgen]
    · rw [Prod.smul_snd, nsmul_eq_mul]
      simp only [hgen, Prod.snd_zero]
      rw [← mul_assoc, p_sq_zero, zero_mul]
  · intro h
    have := congrArg Prod.fst h
    exact one_ne_zero (α := ZMod p) this

lemma order_k (s : ZMod p) : addOrderOf (kgen p s) = p ^ 2 := by
  apply addOrderOf_eq_prime_pow
  · intro h
    have := congrArg Prod.snd h
    rw [pow_one, Prod.smul_snd, nsmul_eq_mul] at this
    simp only [kgen, Prod.snd_zero, mul_one] at this
    exact p_ne_zero p this
  · ext
    · simp [kgen, pow_two]
    · rw [Prod.smul_snd, nsmul_eq_mul]
      simp only [kgen, Prod.snd_zero, mul_one]
      exact ZMod.natCast_self _

abbrev Hs (t : ZMod p) : AddSubgroup (Gp p) := AddSubgroup.zmultiples (hgen p t)
abbrev Ks (s : ZMod p) : AddSubgroup (Gp p) := AddSubgroup.zmultiples (kgen p s)

lemma card_H (t : ZMod p) : Nat.card (Hs p t) = p := by
  rw [Nat.card_zmultiples, order_h]
lemma card_K (s : ZMod p) : Nat.card (Ks p s) = p ^ 2 := by
  rw [Nat.card_zmultiples, order_k]

lemma compl_HK (t s : ZMod p) : IsCompl (Hs p t) (Ks p s) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  constructor
  · rw [AddSubgroup.disjoint_def]
    intro x hx hy
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    have h1 := congrArg Prod.fst hm
    have h2 := congrArg Prod.snd hm
    rw [Prod.smul_fst, Prod.smul_fst, zsmul_eq_mul, zsmul_eq_mul] at h1
    rw [Prod.smul_snd, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul] at h2
    simp only [hgen, kgen, mul_one] at h1 h2
    have h3 := congrArg (red p) h2
    simp only [map_mul, map_intCast, map_natCast, ZMod.natCast_self, zero_mul, mul_zero] at h3
    rw [h3, zero_mul] at h1
    have h4 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1.symm
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, order_h]
    exact h4
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, y⟩ _
    set n : ℕ := (x - red p y * s).val with hn
    set m : ℕ := (y - n * ((p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2)))).val with hm
    have e : (x, y) = n • hgen p t + m • kgen p s := by
      have hm' : (m : ZMod (p ^ 2)) =
          y - n * ((p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2))) := by
        rw [hm, ZMod.natCast_zmod_val]
      have hmred : (m : ZMod p) = red p y := by
        have := congrArg (red p) hm'
        simpa only [map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul, mul_zero,
          sub_zero] using this
      ext
      · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, nsmul_eq_mul, nsmul_eq_mul]
        simp only [hgen, kgen]
        rw [hmred, hn, ZMod.natCast_zmod_val]; ring
      · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
        simp only [hgen, kgen]
        rw [hm']; ring
    rw [e]
    exact AddSubgroup.add_mem_sup (nsmul_mem (AddSubgroup.mem_zmultiples _) _)
      (nsmul_mem (AddSubgroup.mem_zmultiples _) _)

lemma card_compl {H K : AddSubgroup (Gp p)} (h : IsCompl H K) :
    Nat.card H * Nat.card K = p ^ 3 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hb : Function.Bijective fun x : H × K => (x.1 : Gp p) + x.2 := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ e
      have e1 : (a : Gp p) - c = d - b := by
        rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using e
      have m1 : (a : Gp p) - c ∈ H := sub_mem a.2 c.2
      have m2 : (a : Gp p) - c ∈ K := e1 ▸ sub_mem d.2 b.2
      have z := AddSubgroup.disjoint_def.mp h.disjoint m1 m2
      have z' : (d : Gp p) - b = 0 := e1 ▸ z
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp z)) (Subtype.ext (sub_eq_zero.mp z').symm)
    · intro y
      have : y ∈ H ⊔ K := by rw [h.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, e⟩ := AddSubgroup.mem_sup.mp this
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), e⟩
  rw [← Nat.card_prod, Nat.card_eq_of_bijective _ hb, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  ring

lemma classify (H K : AddSubgroup (Gp p)) (h : IsCompl H K) (hH : Nat.card H = p)
    (hK : Nat.card K = p ^ 2) : ∃ t s, H = Hs p t ∧ K = Ks p s := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hHp : ∀ x ∈ H, p • x = 0 := by
    intro x hx
    have : p • (⟨x, hx⟩ : H) = 0 := by
      have h := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
      rwa [hH] at h
    exact congrArg Subtype.val this
  have hx : ∃ x ∈ K, p • x ≠ 0 := by
    by_contra hc
    push Not at hc
    have : ∀ y : Gp p, p • y = 0 := by
      intro y
      have : y ∈ H ⊔ K := by rw [h.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp this
      rw [smul_add, hHp a ha, hc b hb, add_zero]
    have := congrArg Prod.snd (this (0, 1))
    rw [Prod.smul_snd, nsmul_eq_mul, mul_one] at this
    exact p_ne_zero p this
  obtain ⟨⟨u, w⟩, hxK, hxp⟩ := hx
  have hw : (p : ZMod (p ^ 2)) * w ≠ 0 := by
    intro h0
    apply hxp
    ext
    · rw [Prod.smul_fst, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
    · rw [Prod.smul_snd, nsmul_eq_mul]; exact h0
  have hunit : IsUnit w := by
    rw [← ZMod.natCast_zmod_val w, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    apply hw
    rw [← ZMod.natCast_zmod_val w, hc, Nat.cast_mul, ← mul_assoc, p_sq_zero, zero_mul]
  obtain ⟨w', hw'⟩ := hunit.exists_left_inv
  set s : ZMod p := (w'.val : ZMod p) * u with hs
  have hsK : kgen p s ∈ K := by
    have e : w'.val • ((u, w) : Gp p) = kgen p s := by
      ext
      · rw [Prod.smul_fst, nsmul_eq_mul]
        change (w'.val : ZMod p) * u = s
        exact hs.symm
      · rw [Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_zmod_val]; exact hw' 
    rw [← e]; exact nsmul_mem hxK _
  have hKeq : K = Ks p s := by
    symm
    apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hsK)
    rw [hK, card_K]
  have hHne : H ≠ ⊥ := by
    intro h0
    rw [h0, AddSubgroup.card_bot] at hH
    exact hp.out.one_lt.ne hH
  obtain ⟨⟨a, b⟩, hmem, hne⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero.mp hHne).imp
    (p := fun x : H => x ≠ 0) (q := fun x => (x : Gp p) ∈ H ∧ (x : Gp p) ≠ 0)
    (fun x hx => ⟨x.2, fun e => hx (Subtype.ext e)⟩) |> fun ⟨x, hx⟩ => (⟨x.1, hx⟩ : ∃ y, y ∈ H ∧ y ≠ 0)
  have hbp : (p : ZMod (p ^ 2)) * b = 0 := by
    have := congrArg Prod.snd (hHp _ hmem)
    rwa [Prod.smul_snd, nsmul_eq_mul] at this
  have hbred : red p b = 0 := by
    have h1 : ((p * b.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hbp
    have h1' := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have h3 : p * p ∣ p * b.val := by rw [← pow_two]; exact h1'
    have h2 := Nat.dvd_of_mul_dvd_mul_left hp.out.pos h3
    have : ((b.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    rwa [ZMod.natCast_val] at this
  obtain ⟨c, hc⟩ := mul_red_zero p b hbred
  have ha : a ≠ 0 := by
    intro ha
    have hmemK : ((a, b) : Gp p) ∈ K := by
      have e : (a, b) = c • (p • kgen p s) := by
        ext
        · rw [Prod.smul_fst, Prod.smul_fst, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self,
            zero_mul, mul_zero]
          exact ha
        · rw [Prod.smul_snd, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
          change b = (c : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * 1)
          rw [hc]; ring
      rw [e]
      exact nsmul_mem (nsmul_mem hsK _) _
    exact hne (AddSubgroup.disjoint_def.mp h.disjoint hmem hmemK)
  set n : ℕ := (a⁻¹).val with hn
  set t : ZMod p := ((n * c : ℕ) : ZMod p) with ht
  have htH : hgen p t ∈ H := by
    have e : n • ((a, b) : Gp p) = hgen p t := by
      ext
      · rw [Prod.smul_fst, nsmul_eq_mul]
        change (n : ZMod p) * a = 1
        rw [hn, ZMod.natCast_zmod_val]
        exact inv_mul_cancel₀ ha
      · rw [Prod.smul_snd, nsmul_eq_mul]
        change (n : ZMod (p ^ 2)) * b = (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2))
        have e2 : (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2)) =
            (p : ZMod (p ^ 2)) * ((n * c : ℕ) : ZMod (p ^ 2)) := by
          have e3 : t.val = (n * c) % p := by rw [ht, ZMod.val_natCast]
          rw [e3, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, pow_two]
          exact (Nat.mod_modEq _ _).mul_left' p
        rw [e2, hc]; push_cast; ring
    rw [← e]; exact nsmul_mem hmem _
  refine ⟨t, s, ?_, hKeq⟩
  symm
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem htH)
  rw [hH, card_H]

/-- The unordered decompositions into two non-trivial factors. -/
def Decomps (G : Type*) [AddGroup G] : Set (Set (AddSubgroup G)) :=
  {S | ∃ H K : AddSubgroup G, S = {H, K} ∧ H ≠ ⊥ ∧ K ≠ ⊥ ∧ IsCompl H K}

def pairOf (x : ZMod p × ZMod p) : Set (AddSubgroup (Gp p)) := {Hs p x.1, Ks p x.2}

lemma decomps_eq : Decomps (Gp p) = Set.range (pairOf p) := by
  have h1p := hp.out.one_lt
  apply Set.eq_of_subset_of_subset
  · rintro S ⟨H, K, rfl, hH, hK, h⟩
    have hc := card_compl p h
    have hH1 : 1 < Nat.card H := by
      have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      exact (AddSubgroup.one_lt_card_iff_ne_bot _).mpr hH
    have hK1 : 1 < Nat.card K := by
      have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      exact (AddSubgroup.one_lt_card_iff_ne_bot _).mpr hK
    obtain ⟨i, hi, ei⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro _ hc)
    obtain ⟨j, hj, ej⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro_left _ hc)
    have hij : i + j = 3 := by
      rw [ei, ej, ← pow_add] at hc
      exact Nat.pow_right_injective hp.out.two_le hc
    have hi0 : i ≠ 0 := by rintro rfl; rw [pow_zero] at ei; omega
    have hj0 : j ≠ 0 := by rintro rfl; rw [pow_zero] at ej; omega
    rcases (by omega : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨t, s, rfl, rfl⟩ := classify p H K h (by rw [ei, pow_one]) ej
      exact ⟨(t, s), rfl⟩
    · obtain ⟨t, s, rfl, rfl⟩ := classify p K H h.symm (by rw [ej, pow_one]) ei
      exact ⟨(t, s), Set.pair_comm _ _⟩
  · rintro S ⟨⟨t, s⟩, rfl⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    refine ⟨_, _, rfl, ?_, ?_, compl_HK p t s⟩
    · rw [← AddSubgroup.one_lt_card_iff_ne_bot, card_H]; exact h1p
    · rw [← AddSubgroup.one_lt_card_iff_ne_bot, card_K]; exact Nat.one_lt_pow two_ne_zero h1p

lemma pair_inj : Function.Injective (pairOf p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1p := hp.out.one_lt
  have ne : ∀ t s, Hs p t ≠ Ks p s := by
    intro t s h
    have := congrArg (fun S : AddSubgroup (Gp p) => Nat.card S) h
    simp only [card_H, card_K, pow_two] at this
    have h2 := Nat.mul_lt_mul_of_pos_left h1p hp.out.pos
    omega
  rintro ⟨t, s⟩ ⟨t', s'⟩ h
  unfold pairOf at h
  rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
  swap
  · exact absurd h1 (ne _ _)
  dsimp only at h1 h2
  refine Prod.ext ?_ ?_
  · have m : hgen p t' ∈ Hs p t := by rw [h1]; exact AddSubgroup.mem_zmultiples _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp m
    have e1 : (n : ZMod p) = 1 := by
      have := congrArg Prod.fst hn
      rw [Prod.smul_fst, zsmul_eq_mul] at this
      simpa [hgen] using this
    have e2 : n • hgen p t = hgen p t := by
      have : (n - 1) • hgen p t = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, order_h, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [e1, sub_self]
      rwa [sub_smul, one_zsmul, sub_eq_zero] at this
    rw [e2] at hn
    have e3 := congrArg Prod.snd hn
    simp only [hgen] at e3
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, pow_two] at e3
    have e4 := Nat.ModEq.mul_left_cancel' hp.out.ne_zero e3
    have e5 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e4
    simpa using e5
  · have m : kgen p s' ∈ Ks p s := by rw [h2]; exact AddSubgroup.mem_zmultiples _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp m
    have e1 : (n : ZMod (p ^ 2)) = 1 := by
      have := congrArg Prod.snd hn
      rw [Prod.smul_snd, zsmul_eq_mul] at this
      simpa [kgen] using this
    have e2 : (n : ZMod p) = 1 := by
      have := congrArg (red p) e1
      rwa [map_intCast, map_one] at this
    have e3 := congrArg Prod.fst hn
    rw [Prod.smul_fst, zsmul_eq_mul, e2, one_mul] at e3
    exact e3

lemma count : Nat.card (Decomps (Gp p)) = p ^ 2 := by
  rw [decomps_eq, Nat.card_range_of_injective (pair_inj p), Nat.card_prod, Nat.card_zmod, pow_two]

end E14

abbrev G8 := ZMod 2 × ZMod 4
abbrev zm (x : G8) := AddSubgroup.zmultiples x

def Om : AddSubgroup G8 where
  carrier := {x | x + x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a + b + (a + b) = 0
    rw [add_add_add_comm, show a + a = 0 from ha, show b + b = 0 from hb, add_zero]
  neg_mem' {a} ha := by
    change -a + -a = 0
    rw [← neg_add, show a + a = 0 from ha, neg_zero]

instance : DecidablePred (· ∈ Om) := fun x => inferInstanceAs (Decidable (x + x = 0))

lemma card_zm (x : G8) (n : ℕ) (h : addOrderOf x = n) : Nat.card (zm x) = n := by
  rw [Nat.card_zmultiples, h]

lemma ord2 (x : G8) (h0 : x ≠ 0) (h : x + x = 0) : addOrderOf x = 2 := by
  have := Fact.mk Nat.prime_two
  exact addOrderOf_eq_prime (by rw [two_nsmul]; exact h) h0

lemma ord4 (x : G8) (h : x + x ≠ 0) : addOrderOf x = 4 := by
  have h4 : ∀ y : G8, y + y + (y + y) = 0 := by decide
  have := Fact.mk Nat.prime_two
  have : addOrderOf x = 2 ^ (1 + 1) := by
    apply addOrderOf_eq_prime_pow
    · rw [pow_one, two_nsmul]; exact h
    · change (2 + 2 : ℕ) • x = 0
      rw [add_nsmul, two_nsmul]
      exact h4 x
  simpa using this

lemma sub2 (H : AddSubgroup G8) :
    Nat.card H = 2 ↔ H = zm (1, 0) ∨ H = zm (0, 2) ∨ H = zm (1, 2) := by
  constructor
  · intro hH
    have hne : H ≠ ⊥ := by
      intro h; rw [h, AddSubgroup.card_bot] at hH; omega
    obtain ⟨⟨x, hx⟩, h0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hne
    have h0' : x ≠ 0 := fun e => h0 (Subtype.ext e)
    have h2 : x + x = 0 := by
      have : 2 • (⟨x, hx⟩ : H) = 0 := by
        have h := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
        rwa [hH] at h
      rw [two_nsmul] at this
      exact congrArg Subtype.val this
    have e : zm x = H := by
      apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hx)
      rw [hH, card_zm x 2 (ord2 x h0' h2)]
    have : ∀ x : G8, x ≠ 0 → x + x = 0 → x = (1, 0) ∨ x = (0, 2) ∨ x = (1, 2) := by decide
    rcases this x h0' h2 with rfl | rfl | rfl
    · exact .inl e.symm
    · exact .inr (.inl e.symm)
    · exact .inr (.inr e.symm)
  · rintro (rfl | rfl | rfl) <;> exact card_zm _ _ (ord2 _ (by decide) (by decide))

lemma cardOm : Nat.card Om = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma sub4 (H : AddSubgroup G8) :
    Nat.card H = 4 ↔ H = zm (0, 1) ∨ H = zm (1, 1) ∨ H = Om := by
  constructor
  · intro hH
    by_cases hx : ∃ x ∈ H, x + x ≠ 0
    · obtain ⟨x, hx, h2⟩ := hx
      have e : zm x = H := by
        apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hx)
        rw [hH, card_zm x 4 (ord4 x h2)]
      have : ∀ x : G8, x + x ≠ 0 → x = (0, 1) ∨ x = (1, 1) ∨ x = -(0, 1) ∨ x = -(1, 1) := by
        decide
      rcases this x h2 with rfl | rfl | rfl | rfl
      · exact .inl e.symm
      · exact .inr (.inl e.symm)
      · exact .inl (by rw [← e]; exact AddSubgroup.zmultiples_neg)
      · exact .inr (.inl (by rw [← e]; exact AddSubgroup.zmultiples_neg))
    · push Not at hx
      refine .inr (.inr ?_)
      apply AddSubgroup.eq_of_le_of_card_ge (show H ≤ Om from hx)
      rw [hH, cardOm]
  · rintro (rfl | rfl | rfl)
    · exact card_zm _ _ (ord4 _ (by decide))
    · exact card_zm _ _ (ord4 _ (by decide))
    · exact cardOm

/-- x.grp.series.indecomposable-groups.14.solution -/
theorem indecomposable_14 :
    (∀ H : AddSubgroup (ZMod 2 × ZMod 4),
      Nat.card H = 2 ↔ H = zm (1, 0) ∨ H = zm (0, 2) ∨ H = zm (1, 2)) ∧
    (∀ H : AddSubgroup (ZMod 2 × ZMod 4),
      Nat.card H = 4 ↔ H = zm (0, 1) ∨ H = zm (1, 1) ∨ H = Om) ∧
    ([zm (1, 0), zm (0, 2), zm (1, 2)].Nodup ∧ [zm (0, 1), zm (1, 1), Om].Nodup) ∧
    (∀ x : ZMod 2 × ZMod 4, x ∈ Om ↔ x + x = 0) ∧
    (∀ H : AddSubgroup (ZMod 2 × ZMod 4), H ≠ ⊥ → H ≠ ⊤ →
      ((∃ K, IsCompl H K) ↔
        H = zm (1, 0) ∨ H = zm (1, 2) ∨ H = zm (0, 1) ∨ H = zm (1, 1))) ∧
    Decomps (ZMod 2 × ZMod 4) =
      {{zm (1, 0), zm (0, 1)}, {zm (1, 0), zm (1, 1)},
        {zm (1, 2), zm (0, 1)}, {zm (1, 2), zm (1, 1)}} ∧
    Nat.card (Decomps (ZMod 2 × ZMod 4)) = 4 ∧
    (∀ (p : ℕ), p.Prime → Nat.card (Decomps (ZMod p × ZMod (p ^ 2))) = p ^ 2) := by
  have ne : ∀ (A B : AddSubgroup G8) (x : G8), x ∈ A → x ∉ B → A ≠ B :=
    fun A B x h1 h2 h => h2 (h ▸ h1)
  have mz : ∀ x y : G8, y ∈ zm x ↔ y = 0 ∨ y = x ∨ y = x + x ∨ y = x + x + x := by
    intro x y
    have h4 : addOrderOf x ∣ 4 := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      revert x; decide
    have hfin : IsOfFinAddOrder x := isOfFinAddOrder_of_finite x
    constructor
    · intro h
      rw [← hfin.mem_multiples_iff_mem_zmultiples] at h
      obtain ⟨n, rfl⟩ := h
      change n • x = 0 ∨ n • x = x ∨ n • x = x + x ∨ n • x = x + x + x
      have e : n • x = (n % 4) • x := by
        have h40 : (4 : ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h4
        conv_lhs => rw [← Nat.mod_add_div n 4]
        rw [add_nsmul, mul_comm, mul_nsmul', h40, nsmul_zero, add_zero]
      rw [e]
      have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases n % 4
      · exact .inl (zero_nsmul x)
      · exact .inr (.inl (one_nsmul x))
      · exact .inr (.inr (.inl (two_nsmul x)))
      · refine .inr (.inr (.inr ?_))
        rw [show (3:ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
    · have m := AddSubgroup.mem_zmultiples x
      rintro (rfl | rfl | h | h)
      · exact zero_mem _
      · exact AddSubgroup.mem_zmultiples _
      · rw [h]; exact add_mem m m
      · rw [h]; exact add_mem (add_mem m m) m
  have e2 : Decomps G8 =
      {{zm (1, 0), zm (0, 1)}, {zm (1, 0), zm (1, 1)},
        {zm (1, 2), zm (0, 1)}, {zm (1, 2), zm (1, 1)}} := by
    change Decomps (Gp 2) = _
    rw [decomps_eq]
    have h0 : hgen 2 0 = (1, 0) := by decide
    have h1 : hgen 2 1 = (1, 2) := by decide
    have k0 : kgen 2 0 = (0, 1) := rfl
    have k1 : kgen 2 1 = (1, 1) := rfl
    have z2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    ext S
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, s⟩, rfl⟩
      unfold pairOf Hs Ks
      rcases z2 t with rfl | rfl <;> rcases z2 s with rfl | rfl <;>
        simp [h0, h1, k0, k1]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(0, 0), by unfold pairOf Hs Ks; simp only [h0, k0]⟩
      · exact ⟨(0, 1), by unfold pairOf Hs Ks; simp only [h0, k1]⟩
      · exact ⟨(1, 0), by unfold pairOf Hs Ks; simp only [h1, k0]⟩
      · exact ⟨(1, 1), by unfold pairOf Hs Ks; simp only [h1, k1]⟩
  refine ⟨sub2, sub4, ⟨?_, ?_⟩, fun _ => Iff.rfl, ?_, e2, count 2,
    fun p hp => by have := Fact.mk hp; exact count p⟩
  · have a : zm (1, 0) ≠ zm (0, 2) := ne _ _ (1, 0) (AddSubgroup.mem_zmultiples _)
      (by rw [mz]; decide)
    have b : zm (1, 0) ≠ zm (1, 2) := ne _ _ (1, 0) (AddSubgroup.mem_zmultiples _)
      (by rw [mz]; decide)
    have c : zm (0, 2) ≠ zm (1, 2) := ne _ _ (0, 2) (AddSubgroup.mem_zmultiples _)
      (by rw [mz]; decide)
    simp [a, b, c]
  · have a : zm (0, 1) ≠ zm (1, 1) := ne _ _ (0, 1) (AddSubgroup.mem_zmultiples _)
      (by rw [mz]; decide)
    have b : zm (0, 1) ≠ Om := ne _ _ (0, 1) (AddSubgroup.mem_zmultiples _) (by decide)
    have c : zm (1, 1) ≠ Om := ne _ _ (1, 1) (AddSubgroup.mem_zmultiples _) (by decide)
    simp [a, b, c]
  · intro H hH hT
    constructor
    · rintro ⟨K, hK⟩
      have hK0 : K ≠ ⊥ := by
        intro h; rw [h] at hK; exact hT (by simpa using hK.sup_eq_top)
      have : ({H, K} : Set (AddSubgroup G8)) ∈ Decomps G8 := ⟨H, K, rfl, hH, hK0, hK⟩
      rw [e2] at this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      have m : H ∈ ({H, K} : Set (AddSubgroup G8)) := Set.mem_insert _ _
      rcases this with h | h | h | h <;> rw [h] at m <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m <;>
        rcases m with m | m <;> simp [m]
    · intro h
      have key : ∀ a b : AddSubgroup G8, ({a, b} : Set _) ∈ Decomps G8 → IsCompl a b := by
        rintro a b ⟨c, d, e, _, _, hc⟩
        rcases Set.pair_eq_pair_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact hc.symm
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨_, key _ (zm (0, 1)) (by rw [e2]; exact .inl rfl)⟩
      · exact ⟨_, key _ (zm (0, 1)) (by rw [e2]; exact .inr (.inr (.inl rfl)))⟩
      · exact ⟨_, (key (zm (1, 0)) _ (by rw [e2]; exact .inl rfl)).symm⟩
      · exact ⟨_, (key (zm (1, 0)) _ (by rw [e2]; exact .inr (.inl rfl))).symm⟩

/-! ### Exercise 15 -/

lemma indec_abelian_iff (G : Type*) [CommGroup G] [Finite G] :
    Indec G ↔ IsCyclic G ∧ IsPrimePow (Nat.card G) := by
  constructor
  · rintro ⟨hnt, hI⟩
    obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
    classical
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have g : G ≃* ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
      MulEquiv.toAdditive.symm <|
        (f.trans (DirectSum.addEquivProd fun i => ZMod (p i ^ e i))).trans
          (MulEquiv.piMultiplicative fun i => ZMod (p i ^ e i)).toAdditiveLeft.symm
    have : ∃ i, e i ≠ 0 := by
      by_contra h
      push Not at h
      have : ∀ i, Subsingleton (Multiplicative (ZMod (p i ^ e i))) := fun i => by
        rw [h i, pow_zero]; infer_instance
      have : Subsingleton G := g.toEquiv.subsingleton
      exact false_of_nontrivial_of_subsingleton G
    obtain ⟨i, hi⟩ := this
    let π : G →* Multiplicative (ZMod (p i ^ e i)) :=
      (Pi.evalMonoidHom (fun j => Multiplicative (ZMod (p j ^ e j))) i).comp g.toMonoidHom
    let σ : Multiplicative (ZMod (p i ^ e i)) →* G :=
      g.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun j => Multiplicative (ZMod (p j ^ e j))) i)
    have πσ : ∀ x, π (σ x) = x := by
      intro x
      simp [π, σ]
    have : Fact (1 < p i ^ e i) := ⟨Nat.one_lt_pow hi (hp i).one_lt⟩
    have hr : σ.range ≠ ⊥ := by
      intro h
      have : σ (Multiplicative.ofAdd 1) ∈ σ.range := ⟨_, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      have h2 := congrArg π this
      rw [πσ, π.map_one] at h2
      exact one_ne_zero (α := ZMod (p i ^ e i)) (ofAdd_eq_one.mp h2)
    have h1 : σ.range ⊓ π.ker = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      change π (σ x) = 1 at hx
      rw [πσ] at hx
      rw [hx, map_one]; exact one_mem _
    have h2 : σ.range ⊔ π.ker = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have : y = σ (π y) * ((σ (π y))⁻¹ * y) := by rw [mul_inv_cancel_left]
      rw [this]
      refine Subgroup.mul_mem_sup ⟨_, rfl⟩ ?_
      rw [MonoidHom.mem_ker, map_mul, map_inv, πσ, inv_mul_cancel]
    rcases hI σ.range π.ker inferInstance inferInstance h1 h2 with h | h
    · exact absurd h hr
    have hπ : Function.Bijective π :=
      ⟨(MonoidHom.ker_eq_bot_iff π).mp h, fun x => ⟨σ x, πσ x⟩⟩
    let E := MulEquiv.ofBijective π hπ
    refine ⟨isCyclic_of_surjective E.symm.toMonoidHom E.symm.surjective, ?_⟩
    rw [Nat.card_congr E.toEquiv]
    change IsPrimePow (Nat.card (ZMod (p i ^ e i)))
    rw [Nat.card_zmod]
    exact ⟨p i, e i, (hp i).prime, Nat.pos_of_ne_zero hi, rfl⟩
  · rintro ⟨hc, hq⟩
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hq.one_lt
    refine ⟨this, fun H K _ _ hd _ => ?_⟩
    rcases chain hq H K with h | h
    · exact .inl (by rwa [inf_eq_left.mpr h] at hd)
    · exact .inr (by rwa [inf_eq_right.mpr h] at hd)

lemma card_U (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

lemma cyc_U (p m n : ℕ) (hp : p.Prime) (ho : Odd p) (hm : 1 ≤ m) (h : n = p ^ m ∨ n = 2 * p ^ m) :
    IsCyclic (ZMod n)ˣ :=
  (ZMod.isCyclic_units_iff n).mpr (.inr (.inr (.inr (.inr ⟨p, m, hp, ho, hm, h⟩))))

lemma totient_two (p m : ℕ) (ho : Odd p) : (2 * p ^ m).totient = (p ^ m).totient := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho.pow), Nat.totient_two, one_mul]

lemma indecU (n : ℕ) (hn : 1 ≤ n) : Indec (ZMod n)ˣ ↔
    n = 4 ∨ ∃ p m : ℕ, p.Prime ∧ Odd p ∧ p - 1 = 2 ^ m ∧ (n = p ∨ n = 2 * p) := by
  have : NeZero n := ⟨by omega⟩
  rw [indec_abelian_iff, card_U]
  constructor
  · rintro ⟨hc, hq⟩
    rcases (ZMod.isCyclic_units_iff n).mp hc with h | h | h | h | ⟨p, e, hp, ho, he, h⟩
    · omega
    · subst h; exact absurd hq.one_lt (by simp)
    · subst h; exact absurd hq.one_lt (by simp [Nat.totient_two])
    · exact .inl h
    right
    have hp2 : p ≠ 2 := by rintro rfl; exact absurd ho (by decide)
    have htot : n.totient = p ^ (e - 1) * (p - 1) := by
      have : n.totient = (p ^ e).totient := by
        rcases h with h | h
        · rw [h]
        · rw [h, totient_two p e ho]
      rw [this, Nat.totient_prime_pow hp he]
    have h2 : 2 ∣ p - 1 := by
      obtain ⟨k, hk⟩ := ho; omega
    obtain ⟨q, k, hq', hk, hqk⟩ := hq
    have hq'' : q.Prime := Nat.prime_iff.mpr hq'
    have hq2 : q = 2 := by
      have : 2 ∣ q ^ k := by rw [hqk, htot]; exact Dvd.dvd.mul_left h2 _
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq'').mp
        (Nat.prime_two.dvd_of_dvd_pow this)).symm
    subst hq2
    have he1 : e = 1 := by
      by_contra hne
      have : p ∣ 2 ^ k := by
        rw [hqk, htot]
        exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))
    subst he1
    rw [htot, Nat.sub_self, pow_zero, one_mul] at hqk
    exact ⟨p, k, hp, ho, hqk.symm, by simpa using h⟩
  · rintro (rfl | ⟨p, m, hp, ho, hm, h⟩)
    · refine ⟨(ZMod.isCyclic_units_iff 4).mpr (.inr (.inr (.inr (.inl rfl)))), ?_⟩
      rw [show Nat.totient 4 = 2 by decide]
      exact Nat.prime_two.isPrimePow
    have hm0 : m ≠ 0 := by
      rintro rfl
      have := hp.two_le
      obtain ⟨k, hk⟩ := ho
      omega
    refine ⟨cyc_U p 1 n hp ho le_rfl (by simpa using h), ?_⟩
    have : n.totient = 2 ^ m := by
      rcases h with h | h
      · rw [h, Nat.totient_prime hp, hm]
      · have := totient_two p 1 ho
        rw [pow_one] at this
        rw [h, this, Nat.totient_prime hp, hm]
    rw [this]
    exact ⟨2, m, Nat.prime_two.prime, Nat.pos_of_ne_zero hm0, rfl⟩

lemma listU (n : ℕ) (hn : 1 ≤ n) (h : n ≤ 514) :
    Indec (ZMod n)ˣ ↔ n ∈ [3, 4, 5, 6, 10, 17, 34, 257, 514] := by
  rw [indecU n hn]
  constructor
  · rintro (rfl | ⟨p, m, hp, ho, hm, hc⟩)
    · decide
    have h2 := hp.two_le
    have hpn : p ≤ 514 := by omega
    have hm9 : m < 10 := by
      by_contra hc
      have : 2 ^ 10 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpe : p = 2 ^ m + 1 := by omega
    subst hpe
    have hm0 : m ≠ 0 := by
      rintro rfl; exact absurd ho (by decide)
    interval_cases m <;>
      simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, ne_eq, not_true] at hp hc hm0 ⊢ <;>
      first
        | (rcases hc with rfl | rfl <;> decide)
        | exact absurd hp (by norm_num)
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have mk : ∀ p m : ℕ, p.Prime → Odd p → p - 1 = 2 ^ m → (n = p ∨ n = 2 * p) →
        n = 4 ∨ ∃ p m : ℕ, p.Prime ∧ Odd p ∧ p - 1 = 2 ^ m ∧ (n = p ∨ n = 2 * p) :=
      fun p m a b c d => .inr ⟨p, m, a, b, c, d⟩
    rcases hm with h | h | h | h | h | h | h | h | h
    · exact mk 3 1 (by norm_num) (by decide) rfl (by omega)
    · exact .inl h
    · exact mk 5 2 (by norm_num) (by decide) rfl (by omega)
    · exact mk 3 1 (by norm_num) (by decide) rfl (by omega)
    · exact mk 5 2 (by norm_num) (by decide) rfl (by omega)
    · exact mk 17 4 (by norm_num) (by decide) rfl (by omega)
    · exact mk 17 4 (by norm_num) (by decide) rfl (by omega)
    · exact mk 257 8 (by norm_num) (by decide) rfl (by omega)
    · exact mk 257 8 (by norm_num) (by decide) rfl (by omega)

def CycOf (n k : ℕ) : Prop := IsCyclic (ZMod n)ˣ ∧ Nat.card (ZMod n)ˣ = k

lemma cycOf (n k p m : ℕ) [NeZero n] (hp : p.Prime) (ho : Odd p) (hm : 1 ≤ m)
    (h : n = p ^ m ∨ n = 2 * p ^ m) (hk : n.totient = k) : CycOf n k :=
  ⟨cyc_U p m n hp ho hm h, by rw [card_U, hk]⟩

lemma notCyc {G : Type*} [Group G] (d : ℕ) (h : ∀ u : G, u ^ d = 1) (hd : 0 < d)
    (hc : d < Nat.card G) : ¬ IsCyclic G := by
  intro _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 := orderOf_le_of_pow_eq_one hd (h g)
  omega

/-- x.grp.series.indecomposable-groups.15.solution -/
theorem indecomposable_15 :
    (∀ n : ℕ, 1 ≤ n → Nat.card (ZMod n)ˣ = n.totient) ∧
    (∀ (G : Type*) [CommGroup G] [Finite G], Indec G ↔ IsCyclic G ∧ IsPrimePow (Nat.card G)) ∧
    (CycOf 3 2 ∧ CycOf 4 2 ∧ CycOf 5 4 ∧ CycOf 6 2 ∧ CycOf 7 6 ∧ CycOf 9 6 ∧ CycOf 10 4 ∧
      CycOf 11 10) ∧
    ((Nat.card (ZMod 8)ˣ = 4 ∧ (∀ u : (ZMod 8)ˣ, u ^ 2 = 1) ∧ ¬ IsCyclic (ZMod 8)ˣ) ∧
      (Nat.card (ZMod 12)ˣ = 4 ∧ (∀ u : (ZMod 12)ˣ, u ^ 2 = 1) ∧ ¬ IsCyclic (ZMod 12)ˣ)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 12 → (Indec (ZMod n)ˣ ↔ n ∈ [3, 4, 5, 6, 10])) ∧
    (¬ IsCyclic (ZMod 16)ˣ ∧ ¬ Indec (ZMod 16)ˣ ∧ CycOf 17 16 ∧ Indec (ZMod 17)ˣ ∧
      Nonempty ((ZMod 34)ˣ ≃* (ZMod 2)ˣ × (ZMod 17)ˣ) ∧ CycOf 34 16 ∧ Indec (ZMod 34)ˣ) ∧
    (∀ n : ℕ, 1 ≤ n → (Indec (ZMod n)ˣ ↔
      n = 4 ∨ ∃ p m : ℕ, p.Prime ∧ Odd p ∧ p - 1 = 2 ^ m ∧ (n = p ∨ n = 2 * p))) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 120 → (Indec (ZMod n)ˣ ↔ n ∈ [3, 4, 5, 6, 10, 17, 34])) ∧
    (∀ n : ℕ, 120 < n → n ≤ 514 → (Indec (ZMod n)ˣ ↔ n = 257 ∨ n = 514)) := by
  have c4 : Nat.card (ZMod 8)ˣ = 4 := by rw [card_U]; decide
  have c12 : Nat.card (ZMod 12)ˣ = 4 := by rw [card_U]; decide
  have s8 : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide
  have s12 : ∀ u : (ZMod 12)ˣ, u ^ 2 = 1 := by decide
  have s16 : ∀ u : (ZMod 16)ˣ, u ^ 4 = 1 := by decide
  have n16 : ¬ IsCyclic (ZMod 16)ˣ := notCyc 4 s16 (by norm_num) (by rw [card_U]; decide)
  refine ⟨fun n hn => ?_, fun G _ _ => indec_abelian_iff G, ?_,
    ⟨⟨c4, s8, notCyc 2 s8 (by norm_num) (by omega)⟩,
      ⟨c12, s12, notCyc 2 s12 (by norm_num) (by omega)⟩⟩, ?_, ?_, indecU, ?_, ?_⟩
  · have : NeZero n := ⟨by omega⟩
    exact card_U n
  · refine ⟨cycOf 3 2 3 1 (by norm_num) (by decide) le_rfl (.inl rfl) (by decide),
      ⟨(ZMod.isCyclic_units_iff 4).mpr (.inr (.inr (.inr (.inl rfl)))),
        by rw [card_U]; decide⟩,
      cycOf 5 4 5 1 (by norm_num) (by decide) le_rfl (.inl rfl) (by decide),
      cycOf 6 2 3 1 (by norm_num) (by decide) le_rfl (.inr rfl) (by decide),
      cycOf 7 6 7 1 (by norm_num) (by decide) le_rfl (.inl rfl) (by decide),
      cycOf 9 6 3 2 (by norm_num) (by decide) (by norm_num) (.inl rfl) (by decide),
      cycOf 10 4 5 1 (by norm_num) (by decide) le_rfl (.inr rfl) (by decide),
      cycOf 11 10 11 1 (by norm_num) (by decide) le_rfl (.inl rfl) (by decide)⟩
  · intro n h1 h2
    rw [listU n (by omega) (by omega)]
    interval_cases n <;> decide
  · refine ⟨n16, fun h => n16 ((indec_abelian_iff _).mp h).1,
      cycOf 17 16 17 1 (by norm_num) (by decide) le_rfl (.inl rfl) (by decide),
      (listU 17 (by norm_num) (by norm_num)).mpr (by decide),
      ⟨(Units.mapEquiv (ZMod.chineseRemainder (show Nat.Coprime 2 17 by norm_num)).toMulEquiv).trans
        MulEquiv.prodUnits⟩,
      cycOf 34 16 17 1 (by norm_num) (by decide) le_rfl (.inr rfl) (by decide),
      (listU 34 (by norm_num) (by norm_num)).mpr (by decide)⟩
  · intro n h1 h2
    rw [listU n h1 (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro n h1 h2
    rw [listU n (by omega) h2]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- x.grp.series.indecomposable-groups.16.solution -/
theorem indecomposable_16 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.Normal → K.Normal → H ⊓ K = ⊥ → H ⊔ K = ⊤ →
      Finite H → Finite K → Nat.Coprime (Nat.card H) (Nat.card K) → ∀ N : Subgroup G,
      (N ⊓ H) ⊔ (N ⊓ K) = N ∧ (N ⊓ H) ⊓ (N ⊓ K) = ⊥ ∧
      ((N ⊓ H).subgroupOf N).Normal ∧ ((N ⊓ K).subgroupOf N).Normal ∧
      (∀ a ∈ N ⊓ H, ∀ b ∈ N ⊓ K, Commute a b)) ∧
    (∃ H K N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      H.Normal ∧ K.Normal ∧ H ⊓ K = ⊥ ∧ H ⊔ K = ⊤ ∧ Nat.card H = 2 ∧ Nat.card K = 2 ∧
      (N ⊓ H) ⊔ (N ⊓ K) ≠ N) := by
  constructor
  · intro G _ H K hH hK hd hs _ _ hco N
    have comm : ∀ h ∈ H, ∀ k ∈ K, Commute h k := fun h hh k hk =>
      Subgroup.commute_of_normal_of_disjoint H K hH hK (disjoint_iff.mpr hd) h k hh hk
    have disj : (N ⊓ H) ⊓ (N ⊓ K) = ⊥ :=
      eq_bot_iff.mpr (hd ▸ inf_le_inf inf_le_right inf_le_right)
    have dec : (N ⊓ H) ⊔ (N ⊓ K) = N := by
      refine le_antisymm (sup_le inf_le_left inf_le_left) fun n hn => ?_
      have : n ∈ H ⊔ K := by rw [hs]; trivial
      rw [← SetLike.mem_coe, Subgroup.mul_normal] at this
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp this
      obtain ⟨m, m1, m2⟩ := Nat.chineseRemainder hco 1 0
      have e1 : h ^ m = h := by
        have o : orderOf h ∣ Nat.card H := Subgroup.orderOf_dvd_natCard H hh
        conv_rhs => rw [← pow_one h]
        exact pow_eq_pow_iff_modEq.mpr (m1.of_dvd o)
      have e2 : k ^ m = 1 := by
        have o : orderOf k ∣ Nat.card K := Subgroup.orderOf_dvd_natCard K hk
        exact orderOf_dvd_iff_pow_eq_one.mp (o.trans (Nat.modEq_zero_iff_dvd.mp m2))
      have hN : h ∈ N := by
        have := pow_mem hn m
        rwa [(comm h hh k hk).mul_pow, e1, e2, mul_one] at this
      have kN : k ∈ N := by
        have := mul_mem (inv_mem hN) hn
        rwa [inv_mul_cancel_left] at this
      exact Subgroup.mul_mem_sup ⟨hN, hh⟩ ⟨kN, hk⟩
    have cm : ∀ a ∈ N ⊓ H, ∀ b ∈ N ⊓ K, Commute a b := fun a ha b hb => comm a ha.2 b hb.2
    have nrm : ∀ A B : Subgroup G, A ≤ N → A ⊔ B = N → (∀ a ∈ A, ∀ b ∈ B, Commute a b) →
        (A.subgroupOf N).Normal := by
      intro A B hle hsup hc
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hle, ← hsup, sup_le_iff]
      refine ⟨Subgroup.le_normalizer, fun b hb => ?_⟩
      rw [Subgroup.mem_normalizer_iff]
      intro a
      constructor
      · intro ha
        rw [← (hc a ha b hb).eq, mul_inv_cancel_right]; exact ha
      · intro ha
        have := (hc _ ha b hb).eq
        have e : b * a * b⁻¹ = a := by
          have h2 : b * a * b⁻¹ * b = b * a := by group
          rw [this] at h2
          exact mul_left_cancel h2
        rwa [e] at ha
    exact ⟨dec, disj, nrm _ _ inf_le_left dec cm,
      nrm _ _ inf_le_left (sup_comm (N ⊓ H) _ ▸ dec) (fun a ha b hb => (cm b hb a ha).symm), cm⟩
  · set a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0) with ha
    set b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1) with hb
    have mz : ∀ x y : Multiplicative (ZMod 2 × ZMod 2),
        y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
      intro x y
      have sq : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z * z = 1 := by decide
      constructor
      · rintro ⟨k, rfl⟩
        rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · left
          change x ^ k = 1
          rw [hj, zpow_add, ← mul_zpow, sq, one_zpow]
        · right
          change x ^ k = x
          rw [hj, zpow_add, zpow_one, two_mul, zpow_add, ← mul_zpow, sq, one_zpow, one_mul]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have o : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → Nat.card (Subgroup.zpowers x) = 2 := by
      intro x hx
      rw [Nat.card_zpowers]
      have sq : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z ^ 2 = 1 := by decide
      exact orderOf_eq_prime (sq x) hx
    refine ⟨Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers (a * b), inferInstance,
      inferInstance, ?_, ?_, o a (by rw [ha]; decide), o b (by rw [hb]; decide), ?_⟩
    · rw [eq_bot_iff]
      rintro y ⟨h1, h2⟩
      replace h1 : y ∈ Subgroup.zpowers a := h1
      replace h2 : y ∈ Subgroup.zpowers b := h2
      rw [mz] at h1 h2
      rcases h1 with h1 | h1
      · exact Subgroup.mem_bot.mpr h1
      rcases h2 with h2 | h2
      · exact Subgroup.mem_bot.mpr h2
      have : a = b := h1.symm.trans h2
      rw [ha, hb] at this
      exact absurd this (by decide)
    · rw [eq_top_iff]
      intro y _
      have : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y = 1 ∨
          y = Multiplicative.ofAdd (1, 0) ∨ y = Multiplicative.ofAdd (0, 1) ∨
          y = Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by decide
      have ma : a ∈ Subgroup.zpowers a ⊔ Subgroup.zpowers b :=
        Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
      have mb : b ∈ Subgroup.zpowers a ⊔ Subgroup.zpowers b :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
      rcases this y with h | h | h | h
      · rw [h]; exact one_mem _
      · rw [h]; exact ma
      · rw [h]; exact mb
      · rw [h]; exact mul_mem ma mb
    · intro h
      have key : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → x ≠ a * b →
          Subgroup.zpowers (a * b) ⊓ Subgroup.zpowers x = ⊥ := by
        intro x h1 h2
        rw [eq_bot_iff]
        rintro y ⟨m1, m2⟩
        replace m1 : y ∈ Subgroup.zpowers (a * b) := m1
        replace m2 : y ∈ Subgroup.zpowers x := m2
        rw [mz] at m1 m2
        rcases m1 with m1 | m1
        · exact Subgroup.mem_bot.mpr m1
        rcases m2 with m2 | m2
        · exact Subgroup.mem_bot.mpr m2
        exact absurd (m2.symm.trans m1) h2
      rw [key a (by rw [ha]; decide) (by rw [ha, hb]; decide),
        key b (by rw [hb]; decide) (by rw [ha, hb]; decide), bot_sup_eq] at h
      have := h.symm ▸ Subgroup.mem_zpowers (a * b)
      rw [Subgroup.mem_bot, ha, hb] at this
      exact absurd this (by decide)

/-- x.grp.series.indecomposable-groups.17.solution -/
theorem indecomposable_17 :
    (∀ (G H : Type*) [Group G] [Group H], (G ≃* G × H) →
      WellFoundedGT {N : Subgroup G // N.Normal} → Subsingleton H) ∧
    (∀ (G H : Type*) [Group G] [Group H], (G ≃* G × H) →
      WellFoundedLT (Subgroup G) → Subsingleton H) ∧
    (¬ Subsingleton (Multiplicative (ZMod 2)) ∧
      Nonempty (Multiplicative (ℕ →₀ ZMod 2) ≃*
        Multiplicative (ℕ →₀ ZMod 2) × Multiplicative (ZMod 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H _ _ θ wf
    let f : Monoid.End G := (MonoidHom.fst G H).comp θ.toMonoidHom
    have fs : Function.Surjective f := fun g => ⟨θ.symm (g, 1), by
      change (θ (θ.symm (g, 1))).1 = g
      rw [θ.apply_symm_apply]⟩
    let c : ℕ →o {N : Subgroup G // N.Normal} :=
      ⟨fun n => ⟨MonoidHom.ker (f ^ n : Monoid.End G), inferInstance⟩, by
        refine monotone_nat_of_le_succ fun n x hx => ?_
        change (f ^ (n + 1)) x = 1
        rw [pow_succ']
        change f ((f ^ n) x) = 1
        change (f ^ n) x = 1 at hx
        rw [hx, map_one]⟩
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition c
    have fsn : Function.Surjective (f ^ n : Monoid.End G) := by
      rw [Monoid.End.coe_pow]; exact fs.iterate n
    have finj : ∀ x, f x = 1 → x = 1 := by
      intro x hx
      obtain ⟨y, hy⟩ := fsn x
      have h1 : y ∈ (c (n + 1)).1 := by
        change (f ^ (n + 1)) y = 1
        rw [pow_succ']
        change f ((f ^ n) y) = 1
        rw [hy, hx]
      rw [← hn (n + 1) (by omega)] at h1
      change (f ^ n) y = 1 at h1
      rwa [hy] at h1
    refine ⟨fun a b => ?_⟩
    have : ∀ h : H, h = 1 := by
      intro h
      have h1 : f (θ.symm (1, h)) = 1 := by
        change (θ (θ.symm (1, h))).1 = 1
        rw [θ.apply_symm_apply]
      have h2 := congrArg θ (finj _ h1)
      rw [θ.apply_symm_apply, map_one] at h2
      exact (Prod.ext_iff.mp h2).2
    rw [this a, this b]
  · intro G H _ _ θ wf
    let g : Monoid.End G := θ.symm.toMonoidHom.comp (MonoidHom.inl G H)
    have gi : Function.Injective g := fun a b h =>
      (Prod.ext_iff.mp (θ.symm.injective h)).1
    let c : ℕ →o (Subgroup G)ᵒᵈ :=
      ⟨fun n => OrderDual.toDual (MonoidHom.range (g ^ n : Monoid.End G)), by
        refine monotone_nat_of_le_succ fun n => ?_
        change MonoidHom.range (g ^ (n + 1) : Monoid.End G) ≤
          MonoidHom.range (g ^ n : Monoid.End G)
        rintro _ ⟨x, rfl⟩
        refine ⟨g x, ?_⟩
        rw [pow_succ]; rfl⟩
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition c
    have gs : Function.Surjective g := by
      intro y
      have h1 : (g ^ n) y ∈ MonoidHom.range (g ^ n : Monoid.End G) := ⟨y, rfl⟩
      have e : MonoidHom.range (g ^ n : Monoid.End G) =
          MonoidHom.range (g ^ (n + 1) : Monoid.End G) := hn (n + 1) (by omega)
      rw [e] at h1
      obtain ⟨x, hx⟩ := h1
      rw [pow_succ] at hx
      have gin : Function.Injective (g ^ n : Monoid.End G) := by
        rw [Monoid.End.coe_pow]; exact gi.iterate n
      exact ⟨x, gin hx⟩
    refine ⟨fun a b => ?_⟩
    have : ∀ h : H, h = 1 := by
      intro h
      obtain ⟨x, hx⟩ := gs (θ.symm (1, h))
      exact ((Prod.ext_iff.mp (θ.symm.injective hx)).2).symm
    rw [this a, this b]
  · exact not_subsingleton_iff_nontrivial.mpr inferInstance
  · let e1 : (ℕ →₀ ZMod 2) ≃+ (Option ℕ →₀ ZMod 2) :=
      Finsupp.domCongr (Equiv.optionEquivSumPUnit.{0, 0} ℕ |>.trans Equiv.natEquivNatSumPUnit.{0}.symm).symm
    let e2 : (Option ℕ →₀ ZMod 2) ≃+ ZMod 2 × (ℕ →₀ ZMod 2) :=
      { Finsupp.optionEquiv with
        map_add' := fun _ _ => by
          refine Prod.ext rfl ?_
          ext; rfl }
    let e := (e1.trans e2).trans AddEquiv.prodComm
    exact ⟨e.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _)⟩

/-! ### Composition series -/

inductive CS {G : Type*} [Group G] : Subgroup G → List ℕ → Prop
  | nil : CS ⊥ []
  | cons (K H : Subgroup G) (l : List ℕ) (le : K ≤ H) (hn : (K.subgroupOf H).Normal)
      (hs : IsSimpleGroup (H ⧸ K.subgroupOf H)) (c : CS K l) :
      CS H ((K.subgroupOf H).index :: l)

lemma CS.factors {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {H : Subgroup G}
    {l : List ℕ} (h : CS H l) : (∀ p ∈ l, p.Prime) ∧ l.prod = Nat.card H := by
  induction h with
  | nil => simp
  | cons K H l le hn hs c ih =>
    have hsol : Group.IsSolvable (H ⧸ K.subgroupOf H) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective (K.subgroupOf H))
    have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := H ⧸ K.subgroupOf H)).mpr hsol
    let : CommGroup (H ⧸ K.subgroupOf H) := { mul_comm := hcomm }
    have hp : (K.subgroupOf H).index.Prime := IsSimpleGroup.prime_card (α := H ⧸ K.subgroupOf H)
    refine ⟨List.forall_mem_cons.mpr ⟨hp, ih.1⟩, ?_⟩
    rw [List.prod_cons, ih.2, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv, mul_comm,
      Subgroup.card_mul_index]

lemma CS.exists_series {G : Type*} [Group G] [Finite G] (H : Subgroup G) : ∃ l, CS H l := by
  induction hn : Nat.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases h0 : H = ⊥
    · exact ⟨[], h0 ▸ CS.nil⟩
    have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot _).mpr h0
    obtain ⟨M, hM⟩ := (Set.toFinite {M : Subgroup H | M.Normal ∧ M ≠ ⊤}).exists_maximal
      ⟨⊥, inferInstance, bot_ne_top⟩
    obtain ⟨⟨Mn, Mt⟩, Mmax⟩ := hM
    set K := M.map H.subtype with hK
    have le : K ≤ H := Subgroup.map_subtype_le M
    have e : K.subgroupOf H = M := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective M
    have hlt : Nat.card K < n := by
      rw [hK, Subgroup.card_map_of_injective (f := H.subtype) Subtype.val_injective, ← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_card_group M) fun h => Mt ?_
      exact Subgroup.eq_top_of_card_eq M h
    obtain ⟨l, hl⟩ := ih _ hlt K rfl
    have hs : IsSimpleGroup (H ⧸ M) := by
      have : Nontrivial (H ⧸ M) := QuotientGroup.nontrivial_iff.mpr Mt
      refine ⟨fun N hN => ?_⟩
      have le' : M ≤ N.comap (QuotientGroup.mk' M) := QuotientGroup.le_comap_mk' M N
      have sj := QuotientGroup.mk'_surjective M
      by_cases ht : N.comap (QuotientGroup.mk' M) = ⊤
      · right
        rw [← Subgroup.map_comap_eq_self_of_surjective sj N, ht,
          Subgroup.map_top_of_surjective _ sj]
      · left
        have h1 : N.comap (QuotientGroup.mk' M) ≤ M := Mmax ⟨hN.comap _, ht⟩ le'
        rw [← Subgroup.map_comap_eq_self_of_surjective sj N, le_antisymm h1 le',
          QuotientGroup.map_mk'_self]
    have hn' : (K.subgroupOf H).Normal := e.symm ▸ Mn
    have hs' : IsSimpleGroup (H ⧸ K.subgroupOf H) := by
      have key : ∀ (A : Subgroup H) [A.Normal], A = M → IsSimpleGroup (H ⧸ A) := by
        intro A _ h; subst h; exact hs
      exact key _ e
    exact ⟨_, CS.cons K H l le hn' hs' hl⟩

/-- Composition series exist, and every one has these factor orders (all prime) and this length. -/
def Factors (G : Type*) [Group G] (m : List ℕ) : Prop :=
  (∃ l, CS (⊤ : Subgroup G) l) ∧
    ∀ l, CS (⊤ : Subgroup G) l → l.Perm m ∧ l.length = m.length ∧ ∀ p ∈ l, p.Prime

lemma factors_of (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] (m : List ℕ) (n : ℕ)
    (hn : Nat.card G = n) (hm : m.prod = n) (hp : ∀ p ∈ m, p.Prime) : Factors G m := by
  refine ⟨CS.exists_series _, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := hl.factors
  rw [Subgroup.card_top, hn] at h2
  have : l.Perm m := (Nat.primeFactorsList_unique h2 h1).trans
    (Nat.primeFactorsList_unique hm hp).symm
  exact ⟨this, this.length_eq, h1⟩

lemma solvS3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm fun a b => mul_comm a b
  have : Group.IsSolvable (alternatingGroup (Fin 3)) := by
    have h : ∀ a b : alternatingGroup (Fin 3), a * b = b * a := by decide
    exact Group.isSolvable_of_comm h
  refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype
    (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ?_
  rw [Subgroup.range_subtype]
  exact le_of_eq rfl

def dsign (n : ℕ) : DihedralGroup n →* ℤˣ where
  toFun x := match x with
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> simp

lemma solvD (n : ℕ) : Group.IsSolvable (DihedralGroup n) := by
  have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm fun a b => mul_comm a b
  have : Group.IsSolvable (dsign n).ker := by
    refine Group.isSolvable_of_comm ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    change a * b = b * a
    cases a with
    | sr i => exact absurd (show (-1 : ℤˣ) = 1 from ha) (by decide)
    | r i =>
      cases b with
      | sr j => exact absurd (show (-1 : ℤˣ) = 1 from hb) (by decide)
      | r j => rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  refine Group.isSolvable_of_ker_le_range (dsign n).ker.subtype (dsign n) ?_
  rw [Subgroup.range_subtype]

/-- x.grp.series.jordan-holder.01.solution -/
theorem jordan_holder_01 :
    Factors (QuaternionGroup 2) [2, 2, 2] ∧
    Factors (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) [3, 2, 2, 2] ∧
    Factors (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) [2, 2, 3, 3] ∧
    Factors (DihedralGroup 15) [2, 3, 5] := by
  have prime : ∀ p ∈ [2, 3, 5], Nat.Prime p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl) <;> norm_num
  have pr : ∀ m : List ℕ, (∀ p ∈ m, p ∈ [2, 3, 5]) → ∀ p ∈ m, p.Prime :=
    fun m h p hp => prime p (h p hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have c : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have := Fact.mk Nat.prime_two
    have : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) c
    have := this.isNilpotent
    exact factors_of _ _ 8 c rfl (pr _ (by decide))
  · have := solvA4
    have : Group.IsSolvable (Multiplicative (ZMod 2)) :=
      Group.isSolvable_of_comm fun a b => mul_comm a b
    refine factors_of _ _ 24 ?_ rfl (pr _ (by decide))
    rw [Nat.card_prod, cardA4]; simp
  · have := solvS3
    refine factors_of _ _ 36 ?_ rfl (pr _ (by decide))
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · have := solvD 15
    refine factors_of _ _ 30 ?_ rfl (pr _ (by decide))
    rw [DihedralGroup.nat_card]

/-- A maximal normal subgroup. -/
def IsMaxNormal {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ K : Subgroup G, K.Normal → M ≤ K → K = M ∨ K = ⊤

lemma maxNormal_iff {G : Type*} [Group G] (M : Subgroup G) [M.Normal] :
    IsMaxNormal M ↔ IsSimpleGroup (G ⧸ M) := by
  have sj := QuotientGroup.mk'_surjective M
  have ker : (QuotientGroup.mk' M).ker = M := QuotientGroup.ker_mk' M
  constructor
  · rintro ⟨_, ht, hm⟩
    have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr ht
    refine ⟨fun N hN => ?_⟩
    rcases hm (N.comap (QuotientGroup.mk' M)) (hN.comap _)
      (QuotientGroup.le_comap_mk' M N) with h | h
    · left
      rw [← Subgroup.map_comap_eq_self_of_surjective sj N, h, QuotientGroup.map_mk'_self]
    · right
      rw [← Subgroup.map_comap_eq_self_of_surjective sj N, h, Subgroup.map_top_of_surjective _ sj]
  · intro hs
    refine ⟨inferInstance, ?_, fun K hK hle => ?_⟩
    · exact QuotientGroup.nontrivial_iff.mp inferInstance
    have e : (K.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) = K := by
      rw [Subgroup.comap_map_eq, ker, sup_eq_left.mpr hle]
    rcases (hK.map _ sj).eq_bot_or_eq_top with h | h
    · left
      rw [← e, h, MonoidHom.comap_bot, ker]
    · right
      rw [← e, h, Subgroup.comap_top]

/-- x.grp.series.jordan-holder.02.solution -/
theorem jordan_holder_02 :
    (∀ (G : Type*) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal], IsMaxNormal M → ¬ N ≤ M →
      IsMaxNormal ((M ⊓ N).subgroupOf N) ∧
      Nonempty (N ⧸ (M ⊓ N).subgroupOf N ≃* G ⧸ M)) ∧
    (∀ (G : Type*) [Group G] (M : Subgroup G),
      ¬ IsMaxNormal ((M ⊓ (⊤ : Subgroup G)).subgroupOf M)) ∧
    (∃ (M N : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))),
      M = (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤ ∧
      N = (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ ∧
      IsMaxNormal M ∧ M.index = 2 ∧ N.Normal ∧ ¬ N ≤ M ∧ M ⊓ N = ⊥ ∧
      ¬ IsMaxNormal ((M ⊓ N).subgroupOf M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ M N _ _ hM hN
    have hs := (maxNormal_iff M).mp hM
    have hsup : N ⊔ M = ⊤ := by
      rcases hM.2.2 (N ⊔ M) inferInstance le_sup_right with h | h
      · exact absurd (h ▸ le_sup_left : N ≤ M) hN
      · exact h
    have e : (M ⊓ N).subgroupOf N = M.subgroupOf N := Subgroup.inf_subgroupOf_right M N
    have i1 : N ⧸ M.subgroupOf N ≃* (N ⊔ M : Subgroup G) ⧸ M.subgroupOf (N ⊔ M) :=
      QuotientGroup.quotientInfEquivProdNormalQuotient N M
    have i2 : (N ⊔ M : Subgroup G) ⧸ M.subgroupOf (N ⊔ M) ≃* G ⧸ M := by
      have key : ∀ S : Subgroup G, S = ⊤ → Nonempty (S ⧸ M.subgroupOf S ≃* G ⧸ M) := by
        intro S hS
        subst hS
        refine ⟨QuotientGroup.congr _ _ Subgroup.topEquiv ?_⟩
        ext x
        simp [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      exact (key _ hsup).some
    have i := i1.trans i2
    have key : ∀ (A : Subgroup N) [A.Normal], A = M.subgroupOf N →
        IsMaxNormal A ∧ Nonempty (N ⧸ A ≃* G ⧸ M) := by
      intro A _ h
      subst h
      have : Nontrivial (N ⧸ M.subgroupOf N) := i.toEquiv.nontrivial
      have : IsSimpleGroup (N ⧸ M.subgroupOf N) := by
        refine ⟨fun H hH => ?_⟩
        rcases (hH.map i.toMonoidHom i.surjective).eq_bot_or_eq_top with h | h
        · left
          exact (Subgroup.map_eq_bot_iff_of_injective _ i.injective).mp h
        · right
          have := congrArg (Subgroup.comap i.toMonoidHom) h
          rwa [Subgroup.comap_map_eq_self_of_injective i.injective, Subgroup.comap_top] at this
      exact ⟨(maxNormal_iff _).mpr this, ⟨i⟩⟩
    have : ((M ⊓ N).subgroupOf N).Normal := e.symm ▸ inferInstance
    exact key _ e
  · intro G _ M h
    apply h.2.1
    rw [inf_top_eq]
    exact Subgroup.subgroupOf_self M
  · refine ⟨_, _, rfl, rfl, ?_⟩
    have hi : ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 4)))).index = 2 := by
      rw [Subgroup.index_prod]; simp
    have hmax : IsMaxNormal ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 4)))) := by
      rw [maxNormal_iff]
      have := Fact.mk Nat.prime_two
      exact isSimpleGroup_of_prime_card (p := 2) hi
    have hbot : (⊥ : Subgroup (Multiplicative (ZMod 2))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 4))) ⊓ (⊤ : Subgroup _).prod ⊥ = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
      exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp h1) (Subgroup.mem_bot.mp h2))
    refine ⟨hmax, hi, inferInstance, ?_, hbot, ?_⟩
    · intro h
      have : ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ∈
          (⊤ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 4))) :=
        ⟨trivial, Subgroup.mem_bot.mpr rfl⟩
      have h2 := (h this).1
      exact one_ne_zero (α := ZMod 2) (ofAdd_eq_one.mp (Subgroup.mem_bot.mp h2))
    · intro h
      rw [hbot, Subgroup.bot_subgroupOf] at h
      set M := (⊥ : Subgroup (Multiplicative (ZMod 2))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 4))) with hM
      let y : M := ⟨(1, Multiplicative.ofAdd 2), Subgroup.mem_bot.mpr rfl, trivial⟩
      have ysq : y * y = 1 := by
        apply Subtype.ext
        change ((1, Multiplicative.ofAdd (2 : ZMod 4)) * (1, Multiplicative.ofAdd 2) :
          Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 1
        decide
      have comm : ∀ a b : M, a * b = b * a := fun a b => Subtype.ext (mul_comm _ _)
      have hn : (Subgroup.zpowers y).Normal :=
        ⟨fun n hn g => by rw [comm g n, mul_inv_cancel_right]; exact hn⟩
      rcases h.2.2 (Subgroup.zpowers y) hn bot_le with h1 | h1
      · rw [Subgroup.zpowers_eq_bot] at h1
        have h2 := congrArg (fun z : M => z.1.2) h1
        exact absurd (ofAdd_eq_one.mp h2) (show (2 : ZMod 4) ≠ 0 by decide)
      · have h2 : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact ysq)
        have h3 := Nat.le_of_dvd (by norm_num) h2
        have h4 : Nat.card M = 4 := by
          have h5 := Subgroup.card_mul_index M
          have e2 : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
          have e4 : Nat.card (Multiplicative (ZMod 4)) = 4 := Nat.card_zmod 4
          rw [hi, Nat.card_prod, e2, e4] at h5
          omega
        rw [← Nat.card_zpowers, h1, Subgroup.card_top, h4] at h3
        omega

end Arche.Lessons.Sol.L7.B01
