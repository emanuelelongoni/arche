import Arche.Lessons.CertFour.PermSmall.SubgroupsA5
import Arche.Lessons.CertFour.PermSmall.A4NoSix
import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ZooA5AndS51.Subgroups
open Arche.Lessons.CertFour.PermSmall Shared
open Equiv Equiv.Perm Subgroup
open scoped Pointwise

abbrev G := A 5
abbrev S := Subgroup G
def row (m : ℕ) := {H : S | Nat.card H = m}
def N (H : S) := normalizer (H : Set G)
def Related (H K : S) := ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

open A5Census SubgroupsA5
variable {H K P Q : S} {p : ℕ}

lemma divs (H : S) : Nat.card H ∈ ({1,2,3,4,5,6,10,12,60} : Finset ℕ) := by
  by_cases h : H = ⊤
  · rw [h,card_top,card_A5]; decide
  · exact (by
      have := (subgroupsOfA5.1 _).mp ⟨H,h,rfl⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at *
      tauto)

lemma two : (row 2).ncard = 15 := by
  have e := share_out (G:=G) Nat.prime_two
  rw [count2] at e
  exact (by simpa [row] using e.symm)

lemma twelve_count : (row 12).ncard = 5 := by
  have he : row 12 = Set.range fixing := by
    ext H
    exact (subgroupsOfA5.2.1 H).trans (by simp [Set.mem_range,eq_comm])
  rw [he,Set.ncard_range_of_injective fixing_injective,Nat.card_fin]

lemma generator (hp : p.Prime) (hH : Nat.card H = p) :
    ∃ x : G, orderOf x = p ∧ H = zpowers x := by
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; exact hp.one_lt)
  obtain ⟨x,hx⟩ := exists_ne (1 : H)
  have he := order_of_ne_one hp hH x.property (fun e => hx (Subtype.ext e))
  exact ⟨x,he,zpowers_of_mem hH x.property he⟩

lemma sylow_related (hp : p.Prime)
    (hH : Nat.card H = p ^ (Nat.card G).factorization p)
    (hK : Nat.card K = p ^ (Nat.card G).factorization p) : Related H K := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (Sylow.ofCard H hH) (Sylow.ofCard K hK)
  exact ⟨g,congrArg Sylow.toSubgroup hg⟩

lemma fct (hp : p = 3 ∨ p = 5) : p ^ (Nat.card G).factorization p = p := by
  rw [card_A5]
  rcases hp with rfl|rfl <;> decide +kernel

lemma pr (hp : p = 3 ∨ p = 5) : p.Prime := by rcases hp with rfl|rfl <;> decide

lemma ncard (hp : p = 3 ∨ p = 5) (hP : Nat.card P = p) : Nat.card (N P) = 2*p := by
  let : Fact p.Prime := ⟨pr hp⟩
  let e : Sylow p G ≃ ↥(row p) :=
    ⟨fun T => ⟨T.toSubgroup,T.card_eq_multiplicity.trans (fct hp)⟩,
      fun T => Sylow.ofCard T.val ((show Nat.card T.val = p from T.property).trans (fct hp).symm),
      fun T => Sylow.ext rfl,fun T => rfl⟩
  let T := Sylow.ofCard P (hP.trans (fct hp).symm)
  have hc : (N P).index = (row p).ncard :=
    (Sylow.card_eq_index_normalizer T).symm.trans (Nat.card_congr e)
  have he := (N P).index_mul_card
  rw [hc,card_A5] at he
  rcases hp with rfl|rfl
  · rw [show (row 3).ncard = 10 from number3] at he; omega
  · rw [show (row 5).ncard = 6 from number5] at he; omega

lemma half (hp : p = 3 ∨ p = 5) (hH : Nat.card H = 2*p) :
    ∃ P : S, Nat.card P = p ∧ H = N P := by
  classical
  let : Fact p.Prime := ⟨pr hp⟩
  let := Fintype.ofFinite H
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G:=H) p
    (by rw [← Nat.card_eq_fintype_card,hH]; exact dvd_mul_left _ _)
  let P := zpowers (x : G)
  have hP : Nat.card P = p := by unfold P; rw [Nat.card_zpowers,orderOf_coe,hx]
  have sub : P ≤ H := zpowers_le.mpr x.property
  have hi := (P.subgroupOf H).index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe sub).toEquiv,hP,hH] at hi
  have h2 := Nat.eq_of_mul_eq_mul_right (pr hp).pos hi
  exact ⟨P,hP,eq_of_le_of_card_ge ((normal_subgroupOf_iff_le_normalizer sub).mp
    (normal_of_index_eq_two h2)) (by rw [ncard hp hP,hH])⟩

lemma normal_bij (hp : p = 3 ∨ p = 5) : Set.BijOn N (row p) (row (2*p)) := by
  refine ⟨fun _ h => ncard hp h,?_,?_⟩
  · intro P hP Q hQ eq
    change Nat.card P = p at hP
    change Nat.card Q = p at hQ
    by_contra ne
    have d : P ⊓ Q = ⊥ := trivial_meet (by rcases hp with rfl|rfl <;> simp [hP])
      (by rcases hp with rfl|rfl <;> simp [hQ]) ne
    have sub : Q ≤ N P := by rw [eq]; exact le_normalizer
    let f : P × Q → N P := fun u => ⟨u.1.val*u.2.val,
      (N P).mul_mem (P.le_normalizer u.1.property) (sub u.2.property)⟩
    have inj : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨z,w⟩ e
      have he : x.val*y.val = z.val*w.val := congrArg Subtype.val e
      have hm : z.val⁻¹*x.val = w.val*y.val⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq,mul_assoc,he,inv_mul_cancel_left]
      have h : z.val⁻¹*x.val ∈ P ⊓ Q := ⟨P.mul_mem (P.inv_mem z.property) x.property,
        by rw [hm]; exact Q.mul_mem w.property (Q.inv_mem y.property)⟩
      rw [d,mem_bot,inv_mul_eq_one] at h
      rw [h] at he
      exact Prod.ext (Subtype.ext h.symm) (Subtype.ext (mul_left_cancel he))
    have hc := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod,hP,hQ,ncard hp hP] at hc
    rcases hp with rfl|rfl <;> omega
  · intro H hH
    obtain ⟨P,hP,e⟩ := half hp hH
    exact ⟨P,hP,e.symm⟩
lemma n_related (hp : p = 3 ∨ p = 5) (hH : Nat.card H = 2*p)
    (hK : Nat.card K = 2*p) : Related H K := by
  obtain ⟨P,hP,rfl⟩ := half hp hH
  obtain ⟨Q,hQ,rfl⟩ := half hp hK
  obtain ⟨g,e⟩ := sylow_related (pr hp) (hP.trans (fct hp).symm) (hQ.trans (fct hp).symm)
  exact ⟨g,by unfold N; rw [map_equiv_normalizer_eq,e]⟩

lemma related (h : Nat.card H = Nat.card K) : Related H K := by
  have E := divs H
  simp only [Finset.mem_insert,Finset.mem_singleton] at E
  have same (e : H = K) : Related H K := ⟨1,by rw [e,map_one]; exact Subgroup.map_id _⟩
  rcases E with e|e|e|e|e|e|e|e|e
  · exact same ((card_eq_one.mp e).trans (card_eq_one.mp (h.symm.trans e)).symm)
  · obtain ⟨x,hx,rfl⟩ := generator Nat.prime_two e
    obtain ⟨y,hy,rfl⟩ := generator Nat.prime_two (h.symm.trans e)
    have he : x.val.cycleType = y.val.cycleType :=
      ((order_type x).2.1.mp hx).trans ((order_type y).2.1.mp hy).symm
    obtain ⟨s,hs⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr he)
    have hc : Arche.Lessons.Permutations.ClassSplitting.CommutesWithOdd x.val := by
      rw [commutesWithOdd_iff,show x.val.cycleType = {2,2} from (order_type x).2.1.mp hx]
      decide
    obtain ⟨g,hg,hg'⟩ := ((Arche.Lessons.Permutations.ClassSplitting.cosetSigns _ _ s hs.symm).1 hc).1
    let u : G := ⟨g,mem_alternatingGroup.mpr hg⟩
    refine ⟨u,?_⟩
    rw [MonoidHom.map_zpowers]
    exact congrArg zpowers (Subtype.ext hg'.symm)
  · exact sylow_related Nat.prime_three (by rw [e,card_A5]; decide +kernel)
      (by rw [← h,e,card_A5]; decide +kernel)
  · exact sylow_related Nat.prime_two (by rw [e,card_A5]; decide +kernel)
      (by rw [← h,e,card_A5]; decide +kernel)
  · exact sylow_related Nat.prime_five (by rw [e,card_A5]; decide +kernel)
      (by rw [← h,e,card_A5]; decide +kernel)
  · exact n_related (p:=3) (.inl rfl) e (h.symm.trans e)
  · exact n_related (p:=5) (.inr rfl) e (h.symm.trans e)
  · obtain ⟨i,rfl⟩ := twelve e
    obtain ⟨j,rfl⟩ := twelve (h.symm.trans e)
    obtain ⟨g,hg⟩ := (by decide +kernel : ∀ i j : Fin 5, ∃ g : G, g.val i = j) i j
    exact ⟨g,by rw [← hg]; exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj g i).symm⟩
  · exact same ((H.eq_top_of_card_eq (e.trans card_A5.symm)).trans
      (K.eq_top_of_card_eq (h.symm.trans (e.trans card_A5.symm))).symm)

lemma fix_iso (i : Fin 5) : Nonempty (fixing i ≃* A 4) := by
  let e := finSuccAboveEquiv i
  let f : A 4 →* fixing i := MonoidHom.mk' (fun g =>
    ⟨⟨g.val.extendDomain e,mem_alternatingGroup.mpr ((sign_extendDomain _ _).trans
      (mem_alternatingGroup.mp g.property))⟩,
      mem_fixing.mpr (extendDomain_apply_not_subtype _ _ (by simp))⟩)
    (fun g h => Subtype.ext (Subtype.ext (map_mul (extendDomainHom e) g.val h.val)))
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (extendDomainHom_injective e (congrArg (fun x : fixing i => x.val.val) h))
  exact ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi,by rw [card_fixing,card_A4]⟩)).symm⟩

lemma maximal (H : S) :
    IsCoatom H ↔ Nat.card H = 6 ∨ Nat.card H = 10 ∨ Nat.card H = 12 := by
  have strict (K : S) (hle : H ≤ K) (hne : Nat.card H ≠ Nat.card K) (hk : Nat.card K ≠ 60) :
      ¬ IsCoatom H := by
    intro hm
    have e := hm.2 K (lt_of_le_of_ne hle (by rintro rfl; contradiction))
    exact hk (by rw [e,card_top,card_A5])
  constructor
  · intro hm
    have e := (subgroupsOfA5.1 _).mp ⟨H,hm.1,rfl⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with h|h|h|h|h|h|h|h
    · exact (strict (fixing 0) (by rw [card_eq_one.mp h]; exact bot_le)
        (by rw [h,card_fixing]; decide) (by rw [card_fixing]; decide) hm).elim
    · obtain ⟨g,hg,e⟩ := generator Nat.prime_two h
      obtain ⟨P,⟨hP,hgP⟩,_⟩ := unique_four ((order_type g).2.1.mp hg)
      exact (strict P (by rw [e]; exact zpowers_le.mpr hgP)
        (by rw [h,hP]; decide) (by rw [hP]; decide) hm).elim
    · have hN := ncard (.inl rfl) h
      exact (strict (N H) H.le_normalizer (by rw [h,hN]; decide) (by rw [hN]; decide) hm).elim
    · obtain ⟨i,e⟩ := four_is_V5 h
      exact (strict (fixing i) (by rw [e]; exact fun _ hg => mem_fixing.mpr hg.2)
        (by rw [h,card_fixing]; decide) (by rw [card_fixing]; decide) hm).elim
    · have hN := ncard (.inr rfl) h
      exact (strict (N H) H.le_normalizer (by rw [h,hN]; decide) (by rw [hN]; decide) hm).elim
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro h
    refine ⟨by intro e; rw [e,card_top,card_A5] at h; omega,?_⟩
    intro K lt
    by_contra ne
    have e := (subgroupsOfA5.1 _).mp ⟨K,ne,rfl⟩
    have d := card_dvd_of_le lt.le
    have l : Nat.card H < Nat.card K := lt_of_not_ge (fun u => lt.ne (eq_of_le_of_card_ge lt.le u))
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    have he : Nat.card H = 6 ∧ Nat.card K = 12 := by
      have de : Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 3 ∨ Nat.card K = 4 ∨
          Nat.card K = 5 ∨ Nat.card K = 6 ∨ Nat.card K = 10 ∨ Nat.card K = 12 := e
      rcases h with h|h|h <;> rw [h] at d <;> omega
    obtain ⟨i,rfl⟩ := twelve he.2
    obtain ⟨f⟩ := fix_iso i
    apply A4NoSix.bySquares.2.1 ((H.subgroupOf (fixing i)).map f.toMonoidHom)
    rw [card_map_of_injective f.injective,
      Nat.card_congr (subgroupOfEquivOfLe lt.le).toEquiv,he.1]

lemma generated (hp : p = 3 ∨ p = 5) {g r : G} (hg : orderOf g = p)
    (hr : orderOf r = 2) (he : r*g*r⁻¹ = g⁻¹) :
    N (zpowers g) = closure ({g,r} : Set G) := by
  have hc : Nat.card (zpowers g) = p := (Nat.card_zpowers g).trans hg
  have ht : r ∈ N (zpowers g) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [MonoidHom.map_zpowers]
    exact (congrArg zpowers he).trans zpowers_inv
  symm
  let L := closure ({g,r} : Set G)
  have d := L.orderOf_dvd_natCard (show g ∈ L from subset_closure (by simp))
  have e := L.orderOf_dvd_natCard (show r ∈ L from subset_closure (by simp))
  rw [hg] at d; rw [hr] at e
  have cop : Nat.Coprime 2 p := by rcases hp with rfl|rfl <;> decide
  apply eq_of_le_of_card_ge
  · rw [closure_le]; rintro z (rfl|rfl)
    · exact le_normalizer (mem_zpowers _)
    · exact ht
  · rw [ncard hp hc]; exact Nat.le_of_dvd Nat.card_pos (cop.mul_dvd_of_dvd_of_dvd e d)

def triple (a b c : Fin 5) (ab : a ≠ b) (bc : b ≠ c) : G := ⟨cyc a b c,cyc_mem ab bc⟩

lemma triangle (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ r : G, ∃ q s : Fin 5, [a,b,c,q,s].Nodup ∧ r.val = swap a b * swap q s ∧
      N (zpowers (triple a b c ab bc)) = closure {triple a b c ab bc,r} := by
  have E : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → ∃ q s : Fin 5,
      [a,b,c,q,s].Nodup ∧ (swap a b * swap q s) * cyc a b c * (swap a b * swap q s)⁻¹ =
        (cyc a b c)⁻¹ ∧ (swap a b * swap q s)^2 = 1 ∧ swap a b * swap q s ≠ 1 := by decide +kernel
  obtain ⟨q,s,nd,inv,sq,ne⟩ := E a b c ab ac bc
  have qs : q ≠ s := by simp at nd; tauto
  let r : G := ⟨swap a b * swap q s,mem_alternatingGroup.mpr
    (by rw [map_mul,sign_swap ab,sign_swap qs]; decide)⟩
  have hr : orderOf r = 2 := orderOf_eq_prime (Subtype.ext sq) (fun e => ne (congrArg Subtype.val e))
  have hg : orderOf (triple a b c ab bc) = 3 := (order_type _).2.2.1.mpr (cyc_facts a b c ab ac bc).1
  exact ⟨r,q,s,nd,rfl,generated (.inl rfl) hg hr (Subtype.ext inv)⟩

lemma pentagon : Nat.card (zpowers x) = 5 ∧ N (zpowers x) = closure {x,t} := by
  have hg := (order_type x).2.2.2.mpr (by decide +kernel)
  exact ⟨(Nat.card_zpowers _).trans hg,generated (.inr rfl) hg
    ((order_type t).2.1.mpr (by decide +kernel)) inverts⟩

open Arche.Drills.Items TwentyEightGroups TwoRunsPSquaredQ

lemma transfer {B : Type} [Group B] (e : Nat.card H = Nat.card K)
    (iso : Nonempty (K ≃* B)) : Nonempty (H ≃* B) := by
  obtain ⟨g,hg⟩ := related e
  obtain ⟨f⟩ := iso
  exact ⟨((MulEquiv.subgroupMap (MulAut.conj g) H).trans (MulEquiv.subgroupCongr hg)).trans f⟩

-- Restriction to the three points is faithful, since swapping the two remaining
-- points alone would give an odd permutation.
lemma six (hH : Nat.card H = 6) : Nonempty (H ≃* Perm (Fin 3)) := by
  let L := keeping {3,4}
  have c : Nat.card L = 6 := card_keeping _ (by decide)
  apply transfer (hH.trans c.symm)
  let B := {i : Fin 5 // i.val < 3}
  let e : B ≃ Fin 3 := ⟨fun i => ⟨i.val.val,i.property⟩,fun i =>
    ⟨⟨i.val,by omega⟩,i.isLt⟩,fun i => rfl,fun i => rfl⟩
  have inv : ∀ g : L, ∀ i, (g.val.val i).val < 3 ↔ i.val < 3 := by decide +kernel
  let f : L →* Perm B := MonoidHom.mk' (fun g =>
    g.val.val.subtypePerm (p:=fun i => i.val < 3) (inv g)) (fun _ _ => rfl)
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    have key : ∀ g : L, (∀ i : B, g.val.val i.val = i.val) → g = 1 := by decide +kernel
    intro g hg
    exact key g fun i => congrArg Subtype.val (DFunLike.congr_fun hg i)
  have card : Nat.card (Perm B) = 6 := by rw [Nat.card_perm,Nat.card_congr e,Nat.card_fin]; decide
  exact ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi,c.trans card.symm⟩)).trans e.permCongrHom⟩

lemma ten (hH : Nat.card H = 10) : Nonempty (H ≃* DihedralGroup 5) := by
  let L := N (zpowers x)
  have c : Nat.card L = 10 := ncard (.inr rfl) pentagon.1
  apply transfer (hH.trans c.symm)
  let g : L := ⟨x,le_normalizer (mem_zpowers _)⟩
  let r : L := ⟨t,by rw [show L = _ from pentagon.2]; exact subset_closure (by simp)⟩
  have hg : orderOf g = 5 := (orderOf_coe _).symm.trans ((order_type x).2.2.2.mpr (by decide))
  have hr : orderOf r = 2 := (orderOf_coe _).symm.trans ((order_type t).2.1.mpr (by decide))
  have out : r ∉ zpowers g := by
    intro h
    have d := (zpowers g).orderOf_dvd_natCard h
    rw [Nat.card_zpowers,hg,hr] at d
    contradiction
  exact dihedral_of_rules c hg out (Subtype.ext (by decide : t^2 = 1)) (Subtype.ext inverts)

def sizes : Fin 9 → ℕ := ![1,2,3,4,5,6,10,12,60]
def counts : Fin 9 → ℕ := ![1,15,10,5,6,10,6,5,1]

lemma table (i : Fin 9) : (row (sizes i)).ncard = counts i := by
  fin_cases i
  · have e : row 1 = {⊥} := Set.ext fun _ => card_eq_one
    change (row 1).ncard = 1; rw [e,Set.ncard_singleton]
  · exact two
  · exact number3
  · exact number4
  · exact number5
  · exact (normal_bij (p:=3) (.inl rfl)).ncard_eq.symm.trans number3
  · exact (normal_bij (p:=5) (.inr rfl)).ncard_eq.symm.trans number5
  · exact twelve_count
  · have e : row 60 = {⊤} := by
      ext H
      exact ⟨fun h => H.eq_top_of_card_eq ((show Nat.card H = 60 from h).trans card_A5.symm),
        fun h => by change H = ⊤ at h; change Nat.card H = 60; rw [h,card_top,card_A5]⟩
    change (row 60).ncard = 1
    rw [e,Set.ncard_singleton]

lemma total : Nat.card S = 59 := by
  have e : (⋃ i, row (sizes i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro H
    exact Set.mem_iUnion.mpr ((by decide : ∀ k ∈ ({1,2,3,4,5,6,10,12,60} : Finset ℕ),
      ∃ i, k = sizes i) _ (divs H))
  have d : Pairwise (Function.onFun _root_.Disjoint (fun i => row (sizes i))) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro H hi hj
    exact ne ((by unfold Function.Injective; decide : Function.Injective sizes)
      ((show Nat.card H = sizes i from hi).symm.trans hj))
  rw [← Set.ncard_univ,e.symm,Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) d,
    finsum_eq_sum_of_fintype]
  simp_rw [table]
  decide +kernel

lemma prime_iso (hp : p.Prime) (hH : Nat.card H = p) : Nonempty (H ≃* C p) := by
  have : Fact p.Prime := ⟨hp⟩
  have := isCyclic_of_prime_card hH
  exact ⟨mulEquivOfCyclicCardEq (hH.trans (card_C p).symm)⟩

theorem certificate :
    Nat.card S = 59 ∧ (∀ i, (row (sizes i)).ncard = counts i) ∧
    (∀ H K : S, Nat.card H = Nat.card K → Related H K) ∧
    (∀ H : S, IsCoatom H ↔ Nat.card H = 6 ∨ Nat.card H = 10 ∨ Nat.card H = 12) ∧
    (∀ H : S, Nat.card H = 1 ↔ H = ⊥) ∧
    (∀ H : S, Nat.card H = 60 ↔ H = ⊤) ∧
    (∀ H : S, Nat.card H = 2 → Nonempty (H ≃* C 2) ∧
      ∃ g : G, typeA g = {2,2} ∧ H = zpowers g) ∧
    (∀ H : S, Nat.card H = 3 → Nonempty (H ≃* C 3) ∧
      ∃ g : G, typeA g = {3} ∧ H = zpowers g) ∧
    (∀ H : S, Nat.card H = 5 → Nonempty (H ≃* C 5) ∧
      ∃ g : G, typeA g = {5} ∧ H = zpowers g) ∧
    (∀ H : S, Nat.card H = 4 ↔ ∃ i, H = V5 i) ∧ Function.Injective V5 ∧
    (∀ i : Fin 5, IsKleinFour (V5 i) ∧
      ∀ g : G, g ∈ V5 i ↔ g = 1 ∨ (typeA g = {2,2} ∧ g.val i = i)) ∧
    Set.BijOn moved (row 3) {s : Set (Fin 5) | s.ncard = 3} ∧
    Set.BijOn N (row 3) (row 6) ∧ (∀ H : S, Nat.card H = 6 → Nonempty (H ≃* Perm (Fin 3))) ∧
    (∀ a b c : Fin 5, ∀ (ab : a ≠ b) (_ : a ≠ c) (bc : b ≠ c),
      ∃ r : G, ∃ q s : Fin 5, [a,b,c,q,s].Nodup ∧ r.val = swap a b * swap q s ∧
      N (zpowers (triple a b c ab bc)) = closure {triple a b c ab bc,r}) ∧
    Set.BijOn N (row 5) (row 10) ∧ (∀ H : S, Nat.card H = 10 → Nonempty (H ≃* DihedralGroup 5)) ∧
    (Nat.card (zpowers x) = 5 ∧ N (zpowers x) = closure {x,t}) ∧
    (∀ H : S, Nat.card H = 12 ↔ ∃ i, H = fixing i) ∧ Function.Injective fixing ∧
    (∀ i, Nonempty (fixing i ≃* A 4)) := by
  refine ⟨total,table,fun _ _ => related,maximal,fun _ => card_eq_one,
    fun H => ⟨fun h => H.eq_top_of_card_eq (h.trans card_A5.symm),
      fun e => by rw [e,card_top,card_A5]⟩,?_,?_,?_,?_,V5_injective,
    fun i => ⟨klein i,mem_V5 i⟩,three_sets,normal_bij (p:=3) (.inl rfl),fun _ => six,
    triangle,normal_bij (p:=5) (.inr rfl),fun _ => ten,pentagon,subgroupsOfA5.2.1,
    fixing_injective,fix_iso⟩
  · intro H h
    obtain ⟨g,o,e⟩ := generator Nat.prime_two h
    exact ⟨prime_iso Nat.prime_two h,g,(order_type _).2.1.mp o,e⟩
  · intro H h
    obtain ⟨g,o,e⟩ := generator Nat.prime_three h
    exact ⟨prime_iso Nat.prime_three h,g,(order_type _).2.2.1.mp o,e⟩
  · intro H h
    obtain ⟨g,o,e⟩ := generator Nat.prime_five h
    exact ⟨prime_iso Nat.prime_five h,g,(order_type _).2.2.2.mp o,e⟩
  · intro H
    exact ⟨four_is_V5,by rintro ⟨i,rfl⟩; exact card_V5 i⟩

end Arche.Lessons.Astra.ZooA5AndS51.Subgroups
