import Mathlib.GroupTheory.Sylow

namespace Arche.Lessons.Sylow.ConjugateAndCounted

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p n m : ℕ} [hp : Fact p.Prime]

omit hp in
lemma fullIndex (P : Subgroup G) (hg : Nat.card G = p^n*m)
    (hc : Nat.card P = p^n) : P.index = m := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
  rw [card_mul_index, hc, hg]

lemma fixedContain (T P : Subgroup G) (ht : IsPGroup p T) (nd : ¬ p ∣ P.index) :
    ∃ g : G, T ≤ MulAut.conj g • P := by
  -- Fixed-point congruence and nonvanishing on G/P
  have hc := ht.card_modEq_card_fixedPoints (G ⧸ P)
  have hn : Nat.card (fixedPoints T (G ⧸ P)) ≠ 0 := by
    intro h
    rw [h] at hc
    exact nd (Nat.modEq_zero_iff_dvd.mp hc)
  obtain ⟨q,hq⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).1.some
  induction q using QuotientGroup.induction_on with
  | _ g =>
    refine ⟨g, fun x hx => ?_⟩
    have e : (g : G ⧸ P) = (x*g : G ⧸ P) := (hq ⟨x,hx⟩).symm
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, mul_assoc]
    exact QuotientGroup.eq.mp e

lemma compareFull (P : Subgroup G) (hc : Nat.card P = p^n) (nd : ¬ p ∣ P.index)
    (S : Sylow p G) : ∃ g : G, S.toSubgroup = MulAut.conj g • P := by
  -- s2
  obtain ⟨g,hg⟩ := fixedContain _ P S.isPGroup nd
  -- s3
  have hcard := (Nat.card_congr (equivSMul (MulAut.conj g) P).toEquiv).symm.trans hc
  exact ⟨g, (S.maximal_isPGroup.eq_of_ge (IsPGroup.of_card hcard) hg).symm⟩

theorem conjugacy (S T : Sylow p G) : ∃ b : G, T = b • S := by
  -- s1
  obtain ⟨k,r,hr,hg⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G)).ne' p hp.out.ne_one
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime p (dvd_of_mul_right_eq r hg.symm)
  have nd : ¬ p ∣ P.index := by rwa [fullIndex P hg hP]
  -- s2 and s3, once for each maximal subgroup
  obtain ⟨g,gs⟩ := compareFull P hP nd S
  obtain ⟨a,at'⟩ := compareFull P hP nd T
  -- s4
  refine ⟨a*g⁻¹, Sylow.ext ?_⟩
  rw [Sylow.coe_subgroup_smul, gs, ← mul_smul, ← map_mul, inv_mul_cancel_right, at']

lemma orderByComparison (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) (S : Sylow p G) :
    Nat.card S = p^n := by
  -- s1
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime p (dvd_of_mul_right_eq m hg.symm)
  have nd : ¬ p ∣ P.index := by rwa [fullIndex P hg hP]
  -- s2 and s3
  obtain ⟨g,he⟩ := compareFull P hP nd S
  change Nat.card S.toSubgroup = _
  rw [he, ← Nat.card_congr (equivSMul (MulAut.conj g) P).toEquiv, hP]

theorem fullOrder (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) :
    (∀ S : Sylow p G, Nat.card S = p^n) ∧
    (∀ P : Subgroup G, (∃ S : Sylow p G, S.toSubgroup = P) ↔ Nat.card P = p^n) := by
  refine ⟨orderByComparison hg hm, fun P => ⟨?_, ?_⟩⟩
  · rintro ⟨S,rfl⟩
    exact orderByComparison hg hm S
  · -- First facts (c), the converse recalled after the proof.
    intro hP
    have nd : ¬ p ∣ P.index := by rwa [fullIndex P hg hP]
    exact ⟨(IsPGroup.of_card hP).toSylow nd, rfl⟩

theorem containment (S : Sylow p G) (T : Subgroup G) (ht : IsPGroup p T) :
    ∃ g : G, T ≤ MulAut.conj g • S.toSubgroup := by
  -- s1
  obtain ⟨k,r,hr,hg⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G)).ne' p hp.out.ne_one
  have hs := fullIndex S.toSubgroup hg (orderByComparison hg hr S)
  -- s2 and s3 in fixedContain
  exact fixedContain T _ ht (by rwa [hs])

#print axioms conjugacy
#print axioms fullOrder
#print axioms containment

-- Product formula, counting left cosets as sets only.
omit hp [Finite G] in
lemma productCard (S T : Subgroup G) :
    Nat.card ((S : Set G) * (T : Set G)) * Nat.card ↥(S ⊓ T) = Nat.card S * Nat.card T := by
  let I := (S : Set G).image (fun x : G => (x : G ⧸ T))
  let f : S ⧸ T.subgroupOf S → I := Quotient.lift
    (fun s : S => ⟨(s.val : G ⧸ T), s, s.property, rfl⟩)
    (fun a b h => Subtype.ext (QuotientGroup.eq.mpr
      (show (a : G)⁻¹ * b ∈ T from (QuotientGroup.leftRel_apply.mp h : a⁻¹*b ∈ T.subgroupOf S))))
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      induction a using QuotientGroup.induction_on with
      | _ a =>
        induction b using QuotientGroup.induction_on with
        | _ b =>
          intro e
          apply QuotientGroup.eq.mpr
          change (a.val)⁻¹ * b.val ∈ T
          exact QuotientGroup.eq.mp (show (a.val : G ⧸ T) = b.val from congrArg Subtype.val e)
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨QuotientGroup.mk (⟨x,hx⟩ : S), rfl⟩
  have count : Nat.card I = T.relIndex S := (Nat.card_congr (Equiv.ofBijective f bij)).symm
  rw [card_mul_eq_card_subgroup_mul_card_quotient, count, inf_comm, mul_assoc,
    relIndex_mul_card, mul_comm]

theorem absorb (S : Sylow p G) (T : Subgroup G) (ht : IsPGroup p T)
    (hn : T ≤ normalizer S) : T ≤ S.toSubgroup := by
  -- s1: the two product sets coincide and are the join.
  have st : (↑(S.toSubgroup ⊔ T) : Set G) = (S.toSubgroup : Set G) * (T : Set G) := by
    rw [← set_mul_normalizer_comm _ S.toSubgroup hn, sup_comm,
      coe_mul_of_left_le_normalizer_right _ _ hn]
  -- s2: use the product formula and cancel the order of the intersection.
  have formula := productCard S.toSubgroup T
  rw [← st] at formula
  obtain ⟨a,ha⟩ := S.isPGroup.exists_card_eq
  obtain ⟨b,hb⟩ := ht.exists_card_eq
  have hs : IsPGroup p ↥(S.toSubgroup ⊔ T) := by
    have d : Nat.card ↥(S.toSubgroup ⊓ T) ∣ p^b :=
      (card_dvd_of_le inf_le_right).trans hb.dvd
    obtain ⟨c,hc,hi⟩ := (Nat.dvd_prime_pow hp.out).mp d
    apply IsPGroup.of_card (n := a+b-c)
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos c)
    rw [← pow_add, Nat.sub_add_cancel (by omega : c ≤ a+b), pow_add, ← ha, ← hb, ← hi]
    exact formula
  -- s3
  exact le_trans le_sup_right (S.maximal_isPGroup.le_of_ge hs le_sup_left)

theorem oneMod :
    (∀ S : Sylow p G, fixedPoints S.toSubgroup (Sylow p G) = {S}) ∧
    Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  -- s1
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have unique (S : Sylow p G) : fixedPoints S.toSubgroup (Sylow p G) = {S} := by
    ext R
    -- s2
    rw [sylow_mem_fixedPoints_iff, Set.mem_singleton_iff]
    -- s3
    constructor
    · intro h
      exact Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup (absorb R _ S.isPGroup h))
    · rintro rfl
      exact le_normalizer
  -- s4
  refine ⟨unique, ?_⟩
  have hc := P.isPGroup.card_modEq_card_fixedPoints (Sylow p G)
  simpa only [unique P, Nat.card_unique] using hc

#print axioms absorb
#print axioms oneMod


omit hp [Finite G] in
lemma orbitCount (S : Sylow p G) (trans : ∀ R : Sylow p G, ∃ g : G, R = g • S) :
    Nat.card (Sylow p G) = (normalizer (S : Set G)).index := by
  have allOrbit : orbit G S = Set.univ := by
    ext R
    obtain ⟨g,hg⟩ := trans R
    exact iff_of_true ⟨g,hg.symm⟩ (Set.mem_univ _)
  have st : stabilizer G S = normalizer S := by
    ext g
    exact Sylow.smul_eq_iff_mem_normalizer
  rw [← st, index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G S), allOrbit]
  exact Nat.card_congr (Equiv.Set.univ _).symm

theorem counting (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) (S : Sylow p G) :
    Nat.card (Sylow p G) = (normalizer (S : Set G)).index ∧
    Nat.card (Sylow p G) ∣ Nat.card G ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
    S.index = Nat.card (Sylow p G) * S.relIndex (normalizer S) ∧ S.index = m ∧
    Nat.card (Sylow p G) ∣ m := by
  -- s1
  have h := orbitCount S (conjugacy S)
  have d : Nat.card (Sylow p G) ∣ Nat.card G := by rw [h]; exact index_dvd_card _
  -- s2
  have congr := (oneMod (G := G) (p := p)).2
  -- s3
  have tower : S.index = Nat.card (Sylow p G) * S.relIndex (normalizer S) := by
    rw [h, mul_comm]
    exact (relIndex_mul_index (le_normalizer (H := S.toSubgroup))).symm
  have ix := fullIndex S.toSubgroup hg (orderByComparison hg hm S)
  exact ⟨h,d,congr,tower,ix, dvd_of_mul_right_eq _ (tower.symm.trans ix)⟩

#print axioms counting

theorem normaliser (S : Sylow p G) :
    (∀ T : Subgroup G, IsPGroup p T → T ≤ normalizer S → T ≤ S.toSubgroup) ∧
    (∀ x ∈ normalizer S, ∀ k : ℕ, orderOf x = p^k → x ∈ S) ∧
    (¬ p ∣ S.relIndex (normalizer S)) ∧
    (∀ R : Sylow p G, R.toSubgroup ≤ normalizer S → R = S) ∧
    (∀ R : Sylow p (normalizer (S : Set G)), R = S.subtype le_normalizer) := by
  -- s1
  have inside := absorb S
  let N := normalizer (S : Set G)
  let U : Sylow p N := S.subtype le_normalizer
  refine ⟨inside, ?_, ?_, ?_, ?_⟩
  · -- s2
    intro x hx k hk
    exact inside (zpowers x) (IsPGroup.of_card ((Nat.card_zpowers x).trans hk))
      (zpowers_le.mpr hx) (mem_zpowers x)
  · -- s3: Cauchy in N/S and the subgroup over the cyclic group
    let D := U.toSubgroup
    let : D.Normal := normal_in_normalizer
    intro hd
    change p ∣ Nat.card (N ⧸ D) at hd
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := N ⧸ D) p hd
    let f := QuotientGroup.mk' D
    let K := (zpowers x).comap f
    have ker : f.ker = D := QuotientGroup.ker_mk' _
    have sub : D ≤ K := by
      intro y hy
      change f y ∈ zpowers x
      rw [show f y = 1 from (show y ∈ f.ker by rwa [ker])]
      exact one_mem _
    have image : K.map f = zpowers x := by
      unfold K
      rw [map_comap_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective D), top_inf_eq]
    have ix : D.relIndex K = p := by
      have e := relIndex_ker K f
      rwa [ker, image, Nat.card_zpowers, hx] at e
    have size := relIndex_mul_card D K
    rw [ix, inf_eq_left.mpr sub] at size
    obtain ⟨a,ha⟩ := U.isPGroup.exists_card_eq
    have pk : IsPGroup p K := IsPGroup.of_card (n := a+1) (by
      rw [← size, pow_succ', ← ha])
    have e : K = D := U.maximal_isPGroup.eq_of_ge pk sub
    exact hp.out.ne_one (ix.symm.trans (relIndex_eq_one.mpr e.le))
  · -- s4 in G
    intro R hr
    exact Sylow.ext (R.maximal_isPGroup.eq_of_ge S.isPGroup (inside _ R.isPGroup hr)).symm
  · -- s4 in N
    intro R
    have h := inside _ (R.isPGroup.map N.subtype)
      (show R.toSubgroup.map N.subtype ≤ N from map_subtype_le _)
    have le : R.toSubgroup ≤ U.toSubgroup := fun x hx => h ⟨x,hx,rfl⟩
    exact Sylow.ext (R.maximal_isPGroup.eq_of_ge U.isPGroup le).symm

#print axioms normaliser

theorem byFixedCosets : Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  let N := normalizer (S : Set G)
  -- s1: unwind the fixed condition and use equal finite sizes.
  have fixed (g : G) : (g : G ⧸ S.toSubgroup) ∈ fixedPoints S.toSubgroup (G ⧸ S.toSubgroup) ↔
      g ∈ N := by
    rw [← N.inv_mem_iff]
    constructor
    · intro h
      apply mem_normalizer_fintype
      intro x hx
      have e : (g : G ⧸ S.toSubgroup) = (x*g : G ⧸ S.toSubgroup) := (h ⟨x,hx⟩).symm
      rw [inv_inv, mul_assoc]
      exact QuotientGroup.eq.mp e
    · intro h x
      symm
      apply QuotientGroup.eq.mpr
      have he := (h (x : G)).mp x.property
      rw [inv_inv, mul_assoc] at he
      exact he
  have num : Nat.card (fixedPoints S.toSubgroup (G ⧸ S.toSubgroup)) = S.relIndex N := by
    exact Nat.card_congr (@Equiv.subtypeQuotientEquivQuotientSubtype G (· ∈ N)
      (QuotientGroup.leftRel S.toSubgroup) (QuotientGroup.leftRel (S.subgroupOf N))
      (· ∈ fixedPoints S.toSubgroup (G ⧸ S.toSubgroup)) (fun g => (fixed g).symm)
      (by
        intros
        unfold_projs
        rw [QuotientGroup.leftRel_apply (α := N), QuotientGroup.leftRel_apply]
        rfl))
  -- s2
  have hc : S.relIndex N ≡ S.index [MOD p] := by
    rw [← num]
    exact (S.isPGroup.card_modEq_card_fixedPoints _).symm
  -- s3: only the orbit formula, independent of the congruence.
  have tower : S.index = Nat.card (Sylow p G) * S.relIndex N := by
    rw [orbitCount S (conjugacy S), mul_comm]
    exact (relIndex_mul_index (le_normalizer (H := S.toSubgroup))).symm
  rw [tower] at hc
  have hd : p ∣ (Nat.card (Sylow p G) - 1) * S.relIndex N := by
    rw [Nat.sub_mul, one_mul]
    exact hc.dvd'
  -- s4
  have nd := (normaliser S).2.2.1
  exact ((Nat.modEq_iff_dvd' (Nat.card_pos (α := Sylow p G))).mpr
    ((hp.out.dvd_mul.mp hd).resolve_right nd)).symm

#print axioms byFixedCosets
end Arche.Lessons.Sylow.ConjugateAndCounted
