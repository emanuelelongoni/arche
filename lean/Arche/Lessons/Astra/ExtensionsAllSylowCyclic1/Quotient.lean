import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Auto

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Quotient
open Subgroup
open scoped IsMulCommutative commutatorElement
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

private lemma charSub [IsCyclic G] (H : Subgroup G) : H.Characteristic := by
  apply characteristic_iff_map_eq.mpr
  intro φ
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  exact card_map_of_injective φ.injective

private lemma generator (S : Subgroup G) [S.Normal] (cyc : IsCyclic (G ⧸ S))
    (nd : ¬ p ∣ S.index) : ∃ h : G, (orderOf h).Coprime p ∧ S ⊔ zpowers h = ⊤ := by
  have hp : p.Prime := Fact.out
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective S x
  let k := p ^ (orderOf g).factorization p
  refine ⟨g ^ k,?_,?_⟩
  · rw [orderOf_pow,Nat.gcd_eq_right (Nat.ordProj_dvd _ _)]
    exact (Nat.coprime_ordCompl hp (orderOf_pos g).ne').symm
  · have cop : (Nat.card (G ⧸ S)).Coprime k := by
      rw [S.index_eq_card] at nd
      exact (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right _
    have gen : (zpowers (g^k)).map (QuotientGroup.mk' S) = ⊤ := by
      rw [MonoidHom.map_zpowers,map_pow]
      apply eq_top_of_card_eq
      rw [Nat.card_zpowers,orderOf_pow,orderOf_eq_card_of_zpowers_eq_top hx,
        cop.gcd_eq_one,Nat.div_one]
    have h := congrArg (Subgroup.comap (QuotientGroup.mk' S)) gen
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_comm, comap_top] at h

omit [Finite G] in
private lemma sup_comm {H K : Subgroup G} [IsMulCommutative H] [IsMulCommutative K]
    (le : H ≤ centralizer K) : IsMulCommutative ↥(H ⊔ K : Subgroup G) := by
  apply le_centralizer_iff_isMulCommutative.mp
  exact sup_le (le_centralizer_iff.mpr (sup_le H.le_centralizer (le_centralizer_iff.mp le)))
    (le_centralizer_iff.mpr (sup_le le K.le_centralizer))

private lemma displacement (S : Subgroup G) [S.Normal] [IsCyclic S] (h : G)
    (gen : S ⊔ zpowers h = ⊤) :
    ∀ g : G, g ∈ commutator G ↔ ∃ x : S, ⁅h,(x:G)⁆ = g := by
  let σ : MulAut S := MulAut.conjNormal h
  let δ : S →* S := {
    toFun := fun x => σ x * x⁻¹
    map_one' := by simp
    map_mul' := fun x y => by simp only [map_mul,mul_inv_rev]; ac_rfl }
  let D := δ.range.map S.subtype
  have : δ.range.Characteristic := charSub _
  have : D.Normal := inferInstanceAs (δ.range.map S.subtype).Normal
  have mem (x : S) : ⁅h,(x:G)⁆ ∈ D := ⟨δ x,⟨x,rfl⟩,rfl⟩
  have le : commutator G ≤ D := by
    let π := QuotientGroup.mk' D
    rw [← QuotientGroup.ker_mk' D, ← Subgroup.map_eq_bot_iff, _root_.commutator_def,
      ← gen,map_commutator,commutator_self_eq_bot_iff,Subgroup.map_sup,MonoidHom.map_zpowers]
    apply sup_comm
    apply le_centralizer_iff.mpr
    apply zpowers_le.mpr
    rw [mem_centralizer_iff]
    rintro _ ⟨x,hx,rfl⟩
    symm
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (mem ⟨x,hx⟩)
  intro g
  constructor
  · intro hg
    obtain ⟨_,⟨x,rfl⟩,rfl⟩ := le hg
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (mem_top h) (mem_top (x : G))

private lemma impossible [IsZGroup G] (b : IsCyclic (G ⧸ commutator G))
    (pg : IsPGroup p (commutator G)) (hn : commutator G ≠ ⊥)
    (pd : p ∣ (commutator G).index) : False := by
  let S : Sylow p G := default
  have le := pg.le_sylow_of_normal S
  have proper : S.toSubgroup ≠ commutator G := fun e => S.not_dvd_index (e.symm ▸ pd)
  have sn : S.toSubgroup.Normal := by
    let π := QuotientGroup.mk' (commutator G)
    let R := S.mapSurjective (QuotientGroup.mk'_surjective (commutator G))
    have normal : (R.toSubgroup.comap π).Normal := by
      let : CommGroup (G ⧸ commutator G) := IsCyclic.commGroup
      infer_instance
    change ((S.toSubgroup.map π).comap π).Normal at normal
    rwa [comap_map_eq,QuotientGroup.ker_mk',sup_eq_left.mpr le] at normal
  have cyc : IsCyclic (G ⧸ S.toSubgroup) := by
    let e := QuotientGroup.quotientQuotientEquivQuotient (commutator G) S.toSubgroup le
    exact isCyclic_of_surjective e e.surjective
  obtain ⟨h,cop,gen⟩ := generator S.toSubgroup cyc S.not_dvd_index
  have repr := displacement S.toSubgroup h gen
  let σ : MulAut S := MulAut.conjNormal h
  have ne : σ ≠ 1 := by
    intro id
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (repr x).mp hx
    change ((σ y * y⁻¹ : S) : G) = 1
    rw [id]; simp
  obtain ⟨e,he⟩ := S.isPGroup.exists_card_eq
  have pos : 1 ≤ e := by
    by_contra! h0
    rw [show e = 0 by omega,pow_zero] at he
    exact hn (eq_bot_iff.mpr (le.trans (Subgroup.card_eq_one.mp he).le))
  have ord : (orderOf σ).Coprime p :=
    cop.coprime_dvd_left (orderOf_map_dvd (MulAut.conjNormal (H := S.toSubgroup)) h)
  have onto := ((Auto.certificate pos he).2 σ ord ne).2.2.2.2
  apply proper
  refine le_antisymm (fun x hx => (repr x).mpr ?_) le
  obtain ⟨y,hy⟩ := onto ⟨x,hx⟩
  exact ⟨y,congrArg Subtype.val hy⟩

theorem coprime (G : Type*) [Group G] [Finite G] [IsZGroup G]
    (a : IsCyclic (commutator G)) (b : IsCyclic (G ⧸ commutator G)) :
    Nat.Coprime (Nat.card (commutator G)) (commutator G).index := by
  by_contra bad
  obtain ⟨p,hp,pm,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have := Fact.mk hp
  let m := Nat.card (commutator G)
  let f := m.factorization p
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp a
  let N := zpowers (x ^ (p^f))
  let M := N.map (commutator G).subtype
  have : N.Characteristic := charSub N
  have : M.Normal := inferInstanceAs (N.map (commutator G).subtype).Normal
  have size : Nat.card M = m / p^f := by
    unfold M
    rw [card_map_of_injective (commutator G).subtype_injective]
    unfold N
    rw [Nat.card_zpowers,orderOf_pow,orderOf_eq_card_of_zpowers_eq_top hx,
      Nat.gcd_eq_right (Nat.ordProj_dvd _ _)]
  have le : M ≤ commutator G := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  let Q := G ⧸ M
  have im := map_commutator_of_surjective (QuotientGroup.mk'_surjective M)
  have iso : Nonempty ((Q ⧸ commutator Q) ≃* G ⧸ commutator G) := by
    unfold Q
    exact ⟨(QuotientGroup.quotientMulEquivOfEq im.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient M (commutator G) le)⟩
  obtain ⟨φ⟩ := iso
  have idx : (commutator Q).index = (commutator G).index := Nat.card_congr φ.toEquiv
  have ord : Nat.card (commutator Q) = p^f := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M))
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G ⧸ commutator G))
    change _ * (commutator G).index = _ * (commutator G).index
    rw [mul_right_comm,←idx,(commutator Q).card_mul_index]
    change Nat.card (G ⧸ M) * Nat.card M = _
    rw [←M.card_eq_card_quotient_mul_card_subgroup,size,Nat.ordProj_mul_ordCompl_eq_self,idx]
    exact (commutator G).card_mul_index.symm
  have nz : commutator Q ≠ ⊥ := by
    have pos : 1 ≤ f := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp pm
    intro e
    have d : p ∣ Nat.card (commutator Q) := ord.symm ▸ dvd_pow_self p (by omega)
    rw [e,card_bot] at d
    exact hp.not_dvd_one d
  exact impossible (isCyclic_of_surjective _ φ.symm.surjective) (IsPGroup.of_card ord)
    nz (idx.symm ▸ pn)

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Quotient
