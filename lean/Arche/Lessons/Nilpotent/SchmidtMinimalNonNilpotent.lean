import Arche.Lessons.Nilpotent.ProperSubgroupsNilpotentSolvable

namespace Arche.Lessons.Nilpotent.SchmidtMinimalNonNilpotent

open Group Subgroup

variable {G : Type*} [Group G]

/-- grp.solvable.maximal-normal-prime-index, part 2. A maximal subgroup containing
the commutator gives a simple commutative quotient. -/
private theorem primeIndex (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  obtain h | ⟨N, hmax, hle⟩ := IsCoatomic.eq_top_or_exists_le_coatom (_root_.commutator G)
  · exact ((Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne h).elim
  have hn := Subgroup.Normal.of_commutator_le G hle
  have hc := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hle
  refine ⟨N, hn, ?_⟩
  rw [N.index_eq_card]
  exact Group.is_simple_iff_prime_card.mp (Group.isSimpleGroup_of_isCoatom hmax)

/-- grp.cosets.product-formula for disjoint factors with normal right factor.
Subgroup.mem_sup_of_normal_right gives surjectivity and
Subgroup.mul_injective_of_disjoint gives injectivity. -/
private theorem productCard {A B : Subgroup G} [B.Normal] (hd : Disjoint A B) :
    Nat.card ↥(A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B : Subgroup G) := fun z =>
    ⟨z.1.val * z.2.val, mem_sup_of_normal_right.mpr ⟨_, z.1.property, _, z.2.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => mul_injective_of_disjoint hd (congrArg Subtype.val h)
    · intro z
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right.mp z.property
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_prod A B)

/-- grp.nilpotent.schmidt-minimal-non-nilpotent, parts 1–4, following
grp.nilpotent.schmidt-minimal-non-nilpotent.proof-proper-products-with-a-normal-sylow-subgroup-commute.
Normality of Q identifies the join with the set product. -/
theorem schmidt (G : Type*) [Group G] [Finite G] (hnil : ¬ Group.IsNilpotent G)
    (proper : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.card G = p ^ a * q ^ b) ∧
      (∀ Q : Sylow q G, Q.Normal) ∧
      (∀ P : Sylow p G, IsCyclic P ∧ ¬ P.Normal) ∧
      ∀ (P : Sylow p G) (Q : Sylow q G), (P : Subgroup G) ⊔ Q = ⊤ ∧
        ∀ H : Subgroup G, H ≤ P → H ≠ P → H ≤ center G := by
  classical
  -- proper-products-commute. By mem_sup_of_normal_right the join here is AB.
  have core {r s : ℕ} [Fact r.Prime] [Fact s.Prime] (hrs : r ≠ s)
      {A B : Subgroup G} [_hn : B.Normal] (ha : IsPGroup r A) (hb : IsPGroup s B)
      (hlt : A ⊔ B ≠ ⊤) : ∀ x ∈ A, ∀ y ∈ B, Commute x y := by
    have hAB := proper (A ⊔ B) hlt
    intro x hx y hy
    let u : ↥(A ⊔ B : Subgroup G) := ⟨x, (show A ≤ A ⊔ B from le_sup_left) hx⟩
    let v : ↥(A ⊔ B : Subgroup G) := ⟨y, (show B ≤ A ⊔ B from le_sup_right) hy⟩
    obtain ⟨i, hi⟩ := ha.exists_orderOf_eq_pow ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hb.exists_orderOf_eq_pow ⟨y, hy⟩
    have hc : (orderOf u).Coprime (orderOf v) := by
      rw [← Subgroup.orderOf_coe u, ← Subgroup.orderOf_coe v]
      rw [← Subgroup.orderOf_coe] at hi hj
      change orderOf x = _ at hi
      change orderOf y = _ at hj
      change (orderOf x).Coprime (orderOf y)
      rw [hi, hj]
      exact (((Nat.coprime_primes Fact.out Fact.out).mpr hrs).pow_left i).pow_right j
    -- Group.IsNilpotent.commute_of_orderOf_coprime inside AB.
    exact congrArg Subtype.val (Group.IsNilpotent.commute_of_orderOf_coprime hc).eq

  -- prime-index. Use the certificate of grp.nilpotent.proper-subgroups-nilpotent-implies-solvable.
  have primeStep : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime ∧ Group.IsNilpotent N := by
    have hs := ProperSubgroupsNilpotentSolvable.solvable G proper
    have hnt : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · exact (hnil inferInstance).elim
      exact h
    obtain ⟨N, hn, hp⟩ := primeIndex G
    exact ⟨N, hn, hp, proper N (fun e => hp.ne_one (by rw [e, index_top]))⟩
  obtain ⟨N, hn, hp, hN⟩ := primeStep
  let p := N.index
  have fp : Fact p.Prime := ⟨hp⟩
  have size : Nat.card G = p * Nat.card N := N.index_mul_card.symm

  -- normal-sylows. Group.isNilpotent_of_finite_tfae and Sylow.characteristic_of_normal
  -- give normality in N and then in G via normal_of_characteristic_of_normal.
  have normalOthers (r : ℕ) [fr : Fact r.Prime] (hr : r ≠ p) (S : Sylow r G) :
      S.Normal := by
    let R : Sylow r N := Classical.arbitrary _
    have hR := (Group.isNilpotent_of_finite_tfae (G := N)).out 1 4 rfl rfl |>.mp hN r fr R
    have hchar := R.characteristic_of_normal hR
    have hmap : (R.map N.subtype).Normal := inferInstance
    have hcard : Nat.card (R.map N.subtype) = r ^ (Nat.card G).factorization r := by
      rw [card_map_of_injective N.subtype_injective, R.card_eq_multiplicity, size,
        Nat.factorization_mul fp.out.ne_zero Nat.card_pos.ne', fp.out.factorization]
      simp [Ne.symm hr]
    let T : Sylow r G := Sylow.ofCard _ hcard
    have ht : T.Normal := hmap
    have hu := T.unique_of_normal ht
    exact (Subsingleton.elim T S) ▸ ht

  -- sylow-p-not-normal. Reverse Group.isNilpotent_of_finite_tfae.
  have notNormal (P : Sylow p G) : ¬ P.Normal := by
    intro hP
    apply hnil
    apply ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4 rfl rfl).mpr
    intro r fr S
    by_cases hr : r = p
    · subst r
      have hu := P.unique_of_normal hP
      exact (Subsingleton.elim P S) ▸ hP
    exact normalOthers r hr S

  -- two-primes. Sylow.pow_dvd_card_of_pow_dvd_card and card_dvd_of_le
  -- put each full prime power in the order of the normalizer.
  have twoPrimes : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.card G = p ^ a * q ^ b) ∧
      ∀ (P : Sylow p G) (Q : Sylow q G), (P : Subgroup G) ⊔ Q = ⊤ := by
    let P : Sylow p G := Classical.arbitrary _
    have someProduct : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧
        ∃ Q : Sylow q G, (P : Subgroup G) ⊔ Q = ⊤ := by
      by_contra h
      apply notNormal P
      apply normalizer_eq_top_iff.mp
      apply eq_top_of_card_eq
      refine Nat.dvd_antisymm (card_subgroup_dvd_card _) ?_
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro r k hr hd
      by_cases e : p = r
      · subst r
        exact (P.pow_dvd_card_of_pow_dvd_card hd).trans
          (card_dvd_of_le (le_normalizer (H := (P : Subgroup G))))
      have fr : Fact r.Prime := ⟨hr⟩
      let R : Sylow r G := Classical.arbitrary _
      have hR := normalOthers r (Ne.symm e) R
      have hlt : (P : Subgroup G) ⊔ R ≠ ⊤ := fun he => h ⟨r, hr, e, R, he⟩
      have hc := core e P.isPGroup R.isPGroup hlt
      have hle : (R : Subgroup G) ≤ normalizer (P : Set G) := by
        intro y hy
        exact centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun x hx => (hc x hx y hy).eq)
      exact (R.pow_dvd_card_of_pow_dvd_card hd).trans (card_dvd_of_le hle)
    obtain ⟨q, hq, ne, Q, hPQ⟩ := someProduct
    have fq : Fact q.Prime := ⟨hq⟩
    -- IsPGroup.disjoint_of_coprime and Sylow.card_eq_multiplicity.
    have count (U : Sylow p G) (V : Sylow q G) :
        Nat.card ↥((U : Subgroup G) ⊔ V) =
          p ^ (Nat.card G).factorization p * q ^ (Nat.card G).factorization q := by
      have hv := normalOthers q ne.symm V
      rw [productCard (U.isPGroup.disjoint_of_coprime V.isPGroup
        ((Nat.coprime_primes hp hq).mpr ne)), U.card_eq_multiplicity, V.card_eq_multiplicity]
    have ord := count P Q
    rw [hPQ, card_top] at ord
    have ha := (fp.out.dvd_iff_one_le_factorization (Nat.card_pos (α := G)).ne').mp
      (show p ∣ Nat.card G from ⟨_, size⟩)
    have hb : 1 ≤ (Nat.card G).factorization q := by
      by_contra! h
      have hz : (Nat.card G).factorization q = 0 := by omega
      rw [hz, pow_zero, mul_one] at ord
      -- IsPGroup.isNilpotent rules out prime power order.
      exact hnil (IsPGroup.of_card ord).isNilpotent
    exact ⟨q, hq, ne, ⟨_, _, ha, hb, ord⟩, fun U V =>
      eq_top_of_card_eq _ ((count U V).trans ord.symm)⟩
  obtain ⟨q, hq, ne, order, full⟩ := twoPrimes
  have fq : Fact q.Prime := ⟨hq⟩
  have normalQ := normalOthers q ne.symm

  -- The strict product comparison used in both remaining steps.
  have smaller (P : Sylow p G) (Q : Sylow q G) {H : Subgroup G}
      (hle : H ≤ P) (hne : H ≠ P) : H ⊔ Q ≠ ⊤ := by
    have hnQ := normalQ Q
    have cop := (Nat.coprime_primes fp.out hq).mpr ne
    have lt : Nat.card H < Nat.card P :=
      lt_of_not_ge fun h => hne (eq_of_le_of_card_ge hle h)
    have hlt : Nat.card ↥(H ⊔ (Q : Subgroup G)) < Nat.card ↥((P : Subgroup G) ⊔ Q) := by
      rw [productCard ((P.isPGroup.to_le hle).disjoint_of_coprime Q.isPGroup cop),
        productCard (P.isPGroup.disjoint_of_coprime Q.isPGroup cop)]
      exact Nat.mul_lt_mul_of_pos_right lt Nat.card_pos
    intro e
    rw [e, full P Q] at hlt
    exact (lt_irrefl _ hlt)

  -- cyclic. A noncommuting x must generate P.
  have cyclic (P : Sylow p G) : IsCyclic P := by
    let Q : Sylow q G := Classical.arbitrary _
    have hnQ := normalQ Q
    have bad : ∃ x ∈ P, ∃ y ∈ Q, ¬ Commute x y := by
      by_contra! hc
      have hle : (Q : Subgroup G) ≤ normalizer (P : Set G) := by
        intro y hy
        exact centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun x hx => (hc x hx y hy).eq)
      apply notNormal P
      apply normalizer_eq_top_iff.mp
      exact top_unique ((full P Q).ge.trans (sup_le le_normalizer hle))
    obtain ⟨x, hx, y, hy, hxy⟩ := bad
    have hle : zpowers x ≤ (P : Subgroup G) := zpowers_le.mpr hx
    refine (P.toSubgroup.isCyclic_iff_exists_zpowers_eq).mpr ⟨x, ?_⟩
    by_contra hne
    exact hxy (core ne (P.isPGroup.to_le hle) Q.isPGroup (smaller P Q hle hne)
      x (mem_zpowers x) y hy)

  -- central. Use IsCyclic.commGroup on P and mem_sup_of_normal_right for G = PQ.
  have central (P : Sylow p G) (Q : Sylow q G) (H : Subgroup G)
      (hle : H ≤ P) (hne : H ≠ P) : H ≤ center G := by
    have hnQ := normalQ Q
    intro h hh
    have hc := core ne (P.isPGroup.to_le hle) Q.isPGroup (smaller P Q hle hne) h hh
    have hcy := cyclic P
    let _ : CommGroup P := IsCyclic.commGroup
    apply mem_center_iff.mpr
    intro g
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_of_normal_right.mp
      (show g ∈ (P : Subgroup G) ⊔ Q by rw [full P Q]; exact mem_top _)
    have hu' : Commute h u :=
      congrArg Subtype.val (mul_comm (⟨h, hle hh⟩ : P) (⟨u, hu⟩ : P))
    exact (hu'.mul_right (hc v hv)).eq.symm
  exact ⟨p, q, hp, hq, ne, order, normalQ, fun P => ⟨cyclic P, notNormal P⟩,
    fun P Q => ⟨full P Q, central P Q⟩⟩

end Arche.Lessons.Nilpotent.SchmidtMinimalNonNilpotent

#print axioms Arche.Lessons.Nilpotent.SchmidtMinimalNonNilpotent.schmidt
