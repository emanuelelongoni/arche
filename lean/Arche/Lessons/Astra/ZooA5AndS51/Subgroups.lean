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
  have same (e : H = K) : Related H K := ⟨1,by simp [e]⟩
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
  · exact sylow_related Nat.prime_three (by rw [e,card_A5]; decide)
      (by rw [← h,e,card_A5]; decide)
  · exact sylow_related Nat.prime_two (by rw [e,card_A5]; decide)
      (by rw [← h,e,card_A5]; decide)
  · exact sylow_related Nat.prime_five (by rw [e,card_A5]; decide)
      (by rw [← h,e,card_A5]; decide)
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
      exact (strict (N H) H.le_normalizer (by omega) (by omega) hm).elim
    · obtain ⟨i,e⟩ := four_is_V5 h
      exact (strict (fixing i) (by rw [e]; exact fun _ hg => mem_fixing.mpr hg.2)
        (by rw [h,card_fixing]; decide) (by rw [card_fixing]; decide) hm).elim
    · have hN := ncard (.inr rfl) h
      exact (strict (N H) H.le_normalizer (by omega) (by omega) hm).elim
    all_goals omega
  · intro h
    refine ⟨by intro e; rw [e,card_top,card_A5] at h; omega,?_⟩
    intro K lt
    by_contra ne
    have e := (subgroupsOfA5.1 _).mp ⟨K,ne,rfl⟩
    have d := card_dvd_of_le lt.le
    have l : Nat.card H < Nat.card K := lt_of_not_ge (fun u => lt.ne (eq_of_le_of_card_ge lt.le u))
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    have he : Nat.card H = 6 ∧ Nat.card K = 12 := by
      rcases h with h|h|h <;> rw [h] at d <;> omega
    obtain ⟨i,rfl⟩ := twelve he.2
    obtain ⟨f⟩ := fix_iso i
    apply A4NoSix.bySquares.2.1 ((H.subgroupOf (fixing i)).map f.toMonoidHom)
    rw [card_map_of_injective f.injective,
      Nat.card_congr (subgroupOfEquivOfLe lt.le).toEquiv,he.1]
