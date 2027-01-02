import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Listing
import Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups
import Arche.Lessons.PGroups.AbelianUniqueSubgroupOfOrderP
import Arche.Lessons.PGroups.CyclicMaximalSubgroup
import Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfCyclicGroups
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups
import Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square

namespace Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification
open Subgroup PGroups GroupProofs.Homomorphisms.AutomorphismsOfCyclicGroups
open PgroupsOrderPSquared1.Subgroups

lemma large {m : ℕ} (hm : 3 ≤ m) (R : Subgroup (ZMod (2^m))ˣ)
    (pg : IsPGroup 2 R) (big : 4 ≤ Nat.card R) :
    ∃ v ∈ R, v.val = 1 + 2^(m-1) := by
  classical
  have roots := (PgroupsCyclicMaximalSubgroup1.Square.certificate m hm).2.1
  by_cases h : ∃ u : R, orderOf u = 4
  · obtain ⟨u,hu⟩ := h
    have sq : (u ^ 2 : R) ^ 2 = 1 := by rw [← pow_mul,← show orderOf u = 2*2 from hu,pow_orderOf_eq_one]
    have ne : (u^2 : R) ≠ 1 := by
      intro e
      have d := orderOf_dvd_iff_pow_eq_one.mpr e
      rw [hu] at d
      contradiction
    let f := ZMod.castHom (show 4 ∣ 2^m from pow_dvd_pow 2 (by omega : 2 ≤ m)) (ZMod 4)
    have z : f (2^(m-1)) = 0 := by
      rw [map_pow,map_ofNat]
      exact pow_eq_zero_of_le (by omega : 2 ≤ m-1) (by decide)
    have no : ∀ t : ZMod 4, t^2 ≠ -1 := by decide
    refine ⟨(u^2 : R).val,(u^2 : R).property,?_⟩
    rcases (roots _).mp (congrArg Subtype.val sq) with e|e|e|e
    · exact (ne (Subtype.ext (Units.ext e))).elim
    · change ((u.val^2).val : ZMod (2^m)) = -1 at e
      rw [Units.val_pow_eq_pow_val] at e
      exact (no (f u.val.val) (by rw [← map_pow,e,map_neg,map_one])).elim
    · exact e
    · change (u.val^2).val = -1 + 2^(m-1) at e
      rw [Units.val_pow_eq_pow_val] at e
      exact (no (f u.val.val) (by rw [← map_pow,e,map_add,z,add_zero,map_neg,map_one])).elim
  · push Not at h
    have sq (v : R) : v^2 = 1 := by
      obtain ⟨k,hk⟩ := pg.exists_orderOf_eq_pow v
      by_cases small : k ≤ 1
      · exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ pow_dvd_pow 2 small)
      have d : 4 ∣ orderOf v := by rw [hk]; exact pow_dvd_pow 2 (by omega : 2 ≤ k)
      exact (h _ (orderOf_pow_orderOf_div (orderOf_pos v).ne' d)).elim
    by_contra! miss
    let S : Set (ZMod (2^m)) := {1,-1,-1+2^(m-1)}
    have sub : Units.val '' (R : Set (ZMod (2^m))ˣ) ⊆ S := by
      rintro _ ⟨v,hv,rfl⟩
      simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff]
      rcases (roots v).mp (congrArg Subtype.val (sq ⟨v,hv⟩)) with e|e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      · exact (miss v hv e).elim
      · exact .inr (.inr e)
    have bound := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ Units.val_injective] at bound
    have bad : 4 ≤ 3 := big.trans (bound.trans ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ (Set.ncard_singleton _).le)))))
    contradiction

open CyclicIndexNormalForm CyclicIndexModels

variable {G : Type*} [Group G] {p n m : ℕ}

lemma outsider {x g : G} (hm : 3 ≤ m) (hx : orderOf x = 2 ^ m)
    (out : g ∉ zpowers x) (act : g*x*g⁻¹ = x ^ (1+(2:ℤ)^(m-1)))
    (hs : g^2 ∈ zpowers x) : ∃ y : G, y ∉ zpowers x ∧ orderOf y = 2 := by
  obtain ⟨s,hs⟩ := mem_zpowers_iff.mp hs
  let n := m+1
  have hn : 4 ≤ n := by omega
  have h : IsPair 2 n x g (1+(2:ℤ)^(n-2)) s := ⟨hx,out,act,hs.symm⟩
  -- Specialise the modular case of CyclicMaximalSubgroup.two_case.
  have q : (2 : ℤ) ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
  have q' : (2 : ℤ) ^ (n - 3) = 2 * 2 ^ (n - 4) := by rw [← pow_succ']; congr 1; omega
  have N := step_eq 2 (by omega : 2 ≤ n)
  have two : ((2 : ℕ) : ℤ) = 2 := rfl
  have sum (r : ℤ) : ∑ i ∈ Finset.range 2, r ^ i = 1 + r := by simp [Finset.sum_range_succ]
  have a := Int.modEq_zero_iff_dvd.1 (admissible h).2
  rw [two, add_sub_cancel_left, mul_comm, ← N] at a
  obtain ⟨t, rfl⟩ := Int.dvd_of_mul_dvd_mul_left (by positivity) a
  -- `1 + 2^(n-3)` is invertible modulo `2^(n-2)`
  obtain ⟨u, v, huv⟩ : IsCoprime ((2 : ℤ) ^ (n - 2)) (1 + 2 ^ (n - 3)) :=
    IsCoprime.pow_left ⟨-2 ^ (n - 4), 1, by rw [q']; ring⟩
  have h2 := shift h (-t * v)
  have h3 : IsPair 2 n x (x^(-t*v)*g) (1+(2:ℤ)^(n-2)) 0 := by
    refine CyclicMaximalSubgroup.congr_data h2 rfl ?_
    rw [sum,two]
    refine Int.modEq_iff_dvd.2 ⟨-(t*u),?_⟩
    rw [← N]
    linear_combination (t * v) * q + 2 * t * huv
  refine ⟨_,h2.out,orderOf_eq_prime (h3.pow.trans (zpow_zero x)) ?_⟩
  exact fun he => h2.out (he.symm ▸ one_mem _)

lemma inheritUnique [hp : Fact p.Prime] [Finite G] (pg : IsPGroup p G)
    (uni : ∃! P : Subgroup G, Nat.card P = p) (A : Subgroup G) (ne : A ≠ ⊥) :
    ∃! P : Subgroup A, Nat.card P = p := by
  have nt : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (A.one_lt_card_iff_ne_bot.mpr ne)
  obtain ⟨k,hk,card⟩ := (pg.to_subgroup A).nontrivial_iff_card.mp nt
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p (by rw [card]; exact dvd_pow_self p hk.ne')
  have sz : Nat.card (zpowers x) = p := (Nat.card_zpowers x).trans hx
  refine ⟨_,sz,fun Q hQ => Subgroup.map_injective A.subtype_injective (uni.unique ?_ ?_)⟩
  · exact (card_map_of_injective A.subtype_injective).trans hQ
  · exact (card_map_of_injective A.subtype_injective).trans sz

lemma action [Afinite : Finite G] (A : Subgroup G) [A.Normal] [IsCyclic A]
    (cen : centralizer (A : Set G) = A) (M : ℕ) (size : Nat.card A = M) :
    ∃ x : G, zpowers x = A ∧ orderOf x = M ∧
      ∃ ρ : G →* (ZMod M)ˣ, ρ.ker = A ∧
        ∀ g : G, ∀ k : ℤ, (k : ZMod M) = (ρ g).val → g*x*g⁻¹ = x^k := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨Φ,hΦ⟩ := (aut_of_cyclic_by_power_maps.1 A x M
    (size ▸ Nat.card_pos) size hx).2.2.1
  let ρ := Φ.symm.toMonoidHom.comp (MulAut.conjNormal (H := A))
  have hx' : orderOf x.val = M := (Subgroup.orderOf_mk _ _).symm.trans (order_generator size hx)
  refine ⟨x.val,eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by rw [Nat.card_zpowers,hx',size]),
    hx',ρ,?_,?_⟩
  · ext g
    change Φ.symm (MulAut.conjNormal g) = 1 ↔ g ∈ A
    rw [← map_one Φ.symm,Φ.symm.injective.eq_iff]
    conv_rhs => rw [← cen]
    rw [mem_centralizer_iff]
    constructor
    · intro e a ha
      have eq := congrArg (fun f : MulAut A => (f ⟨a,ha⟩).val) e
      exact (mul_inv_eq_iff_eq_mul.mp (show g*a*g⁻¹ = a from eq)).symm
    · intro h
      exact MulEquiv.ext fun a => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h _ a.property).symm)
  · intro g k hk
    have e := hΦ (ρ g) k hk x
    change Φ (Φ.symm (MulAut.conjNormal g)) x = _ at e
    rw [Φ.apply_symm_apply] at e
    exact congrArg Subtype.val e

lemma firstStep [hp : Fact p.Prime] [Finite G] (pg : IsPGroup p G)
    (uni : ∃! P : Subgroup G, Nat.card P = p) (A : Subgroup G) (ca : IsCyclic A)
    (cen : centralizer (A : Set G) = A) (size : Nat.card A = p^m)
    {U : Type*} [Group U] [Finite U] (ρ : G →* U) (ker : ρ.ker = A) (proper : A ≠ ⊤) : p = 2 := by
  have nt : Nontrivial ρ.range := by
    rw [← Finite.one_lt_card_iff_nontrivial,← index_ker,ker]
    exact one_lt_index_of_ne_top proper
  have pg' := pg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨k,hk,card⟩ := pg'.nontrivial_iff_card.mp nt
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := ρ.range) p
    (by rw [card]; exact dvd_pow_self p hk.ne')
  let B := (zpowers v).comap ρ.rangeRestrict
  have ker' : ρ.rangeRestrict.ker = A := by
    ext x
    rw [← ker,MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
    rfl
  have le : A ≤ B := by
    intro x h
    change ρ.rangeRestrict x ∈ zpowers v
    rw [show ρ.rangeRestrict x = 1 from (show x ∈ ρ.rangeRestrict.ker by rwa [ker'])]
    exact one_mem _
  have idx : A.relIndex B = p := by
    rw [← ker',relIndex_ker,map_comap_eq_self_of_surjective ρ.rangeRestrict_surjective,Nat.card_zpowers,hv]
  have sizeB := A.relIndex_mul_card B
  rw [inf_of_le_left le,idx,size,← pow_succ'] at sizeB
  have lt : A < B := le.lt_of_ne (by intro e;rw [e,relIndex_self] at idx;exact hp.out.ne_one idx.symm)
  have cyc : IsCyclic (A.subgroupOf B) := (subgroupOfEquivOfLe le).isCyclic.mpr ca
  rcases Listing.classify sizeB.symm cyc idx (inheritUnique pg uni B (bot_lt_iff_ne_bot.mp
    (lt_of_le_of_lt bot_le lt))) with cy|q
  · let _ := IsCyclic.commGroup (α := B)
    exact (lt.not_ge (show B ≤ A from fun b hb => by
      rw [← cen]
      exact mem_centralizer_iff.mpr fun a ha =>
        congrArg Subtype.val (mul_comm (⟨a,le ha⟩ : B) ⟨b,hb⟩))).elim
  · exact q.1

lemma twoIndex [Finite G] (pg : IsPGroup 2 G)
    (uni : ∃! P : Subgroup G, Nat.card P = 2) (A : Subgroup G)
    (proper : A ≠ ⊤) (hm : 0 < m) (x : G) (gen : zpowers x = A)
    (hx : orderOf x = 2^m) (ρ : G →* (ZMod (2^m))ˣ) (ker : ρ.ker = A)
    (act : ∀ g : G, ∀ k : ℤ, (k : ZMod (2^m)) = (ρ g).val → g*x*g⁻¹ = x^k) :
    A.index = 2 := by
  have low := one_lt_index_of_ne_top proper
  obtain ⟨j,hj⟩ := pg.index A
  by_contra ne
  have big : 4 ≤ Nat.card ρ.range := by
    rw [← index_ker,ker,hj]
    apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 2 ≤ j from ?_)
    by_contra! sm
    interval_cases j <;> simp_all
  have h3 : 3 ≤ m := by
    have le := big.trans ρ.range.card_le_card_group
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at le
    by_contra! sm
    interval_cases m <;> contradiction
  obtain ⟨v,⟨g,rfl⟩,hv⟩ := large h3 ρ.range
    (pg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective) big
  have root := PgroupsCyclicMaximalSubgroup1.Square.certificate m h3
  have out : g ∉ zpowers x := by
    rw [gen,← ker,MonoidHom.mem_ker]
    intro e
    rw [e,Units.val_one] at hv
    have d := root.2.2.1
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or] at d
    exact d.1.2.1 hv
  have hs : g^2 ∈ zpowers x := by
    rw [gen,← ker,MonoidHom.mem_ker,map_pow]
    exact (root.2.1 _).mpr (.inr (.inr (.inl hv)))
  obtain ⟨y,hy,oy⟩ := outsider h3 hx out (act g _ (by push_cast;exact hv.symm)) hs
  have d : 2 ∣ orderOf x := hx.symm ▸ dvd_pow_self 2 hm.ne'
  have eq : zpowers y = zpowers (x^(orderOf x/2)) :=
    uni.unique ((Nat.card_zpowers _).trans oy)
      ((Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos x).ne' d))
  exact hy ((show zpowers y ≤ zpowers x by
    rw [eq];exact zpowers_le.mpr (pow_mem (mem_zpowers x) _)) (mem_zpowers y))

lemma equivalence [hp : Fact p.Prime] (hn : 1 ≤ n) (card : Nat.card G = p^n) :
    (∃! P : Subgroup G, Nat.card P = p) ↔
      IsCyclic G ∨ p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2^(n-2))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hp.out.ne_zero)
  have pg := IsPGroup.of_card card
  constructor
  · intro uni
    by_cases cyc : IsCyclic G
    · exact .inl cyc
    obtain ⟨⟨A,ma⟩,self⟩ := MaximalNormalAbelianInPGroups.enlarge_by_a_central_element.{_,0}.1 p G pg
    have cen := (self A ma).1
    have an : A.Normal := ma.prop.1
    let _ : CommGroup A := { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (ma.prop.2 a a.property b b.property) }
    have proper : A ≠ ⊤ := by
      intro e
      have ab : ∀ x y : G, x*y = y*x := fun x y =>
        ma.prop.2 x (by rw [e]; trivial) y (by rw [e]; trivial)
      let _ : CommGroup G := { ‹Group G› with mul_comm := ab }
      exact cyc ((AbelianUniqueSubgroupOfOrderP.count_the_solutions hp.out hn card).mp uni)
    have ne : A ≠ ⊥ := by
      intro e
      apply proper
      apply (eq_top_iff' A).mpr
      intro x
      rw [← cen,mem_centralizer_iff,e]
      simp
    obtain ⟨m,hm,size⟩ := (pg.to_subgroup A).nontrivial_iff_card.mp
      (Finite.one_lt_card_iff_nontrivial.mp (A.one_lt_card_iff_ne_bot.mpr ne))
    have ca := (AbelianUniqueSubgroupOfOrderP.count_the_solutions hp.out hm size).mp
      (inheritUnique pg uni A ne)
    have : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨x,gen,hx,ρ,ker,act⟩ := action A cen _ size
    have eq := firstStep pg uni A ca cen size ρ ker proper
    subst p
    exact Listing.classify card ca (twoIndex pg uni A proper hm x gen hx ρ ker act) uni
  · rintro (cyc|⟨rfl,h,⟨e⟩⟩)
    · let _ := IsCyclic.commGroup (α := G)
      exact AbelianUniqueSubgroupOfOrderP.converse hp.out hn card cyc
    have cnt : Nat.card (Elements G 2) = 1 :=
      (involutions_congr e).trans (involutions_quaternion (by omega : 2 ≤ n))
    rw [blocks G Nat.prime_two,show 2-1 = 1 by rfl,mul_one] at cnt
    obtain ⟨ss,⟨P⟩⟩ := Nat.card_eq_one_iff_unique.mp cnt
    exact ⟨P.val,P.property,fun Q hQ => congrArg Subtype.val (ss.elim (⟨Q,hQ⟩ : Subs G 2) P)⟩
theorem certificate [hp : Fact p.Prime] (hn : 1 ≤ n) (card : Nat.card G = p^n) :
    ((∃! P : Subgroup G, Nat.card P = p) ↔
      IsCyclic G ∨ p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2^(n-2)))) ∧
    (3 ≤ n → Nonempty (G ≃* QuaternionGroup (2^(n-2))) → ¬ IsCyclic G) := by
  refine ⟨equivalence hn card,?_⟩
  rintro h ⟨e⟩ cyc
  have cy := e.isCyclic.mp cyc
  let _ := IsCyclic.commGroup (α := QuaternionGroup (2^(n-2)))
  have pair := isPair_quaternion (by omega : 2 ≤ n)
  have a := pair.act
  rw [mul_comm, inv_mul_cancel_left, zpow_neg_one] at a
  have d := orderOf_dvd_of_pow_eq_one (show
    (QuaternionGroup.a 1 : QuaternionGroup (2^(n-2))) ^ 2 = 1 by
      rw [sq]; exact mul_eq_one_iff_eq_inv.mpr a)
  rw [pair.order] at d
  have l := Nat.le_of_dvd (by decide : 0 < 2) d
  have b : 2^2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right two_pos (by omega)
  omega

end Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification
