import Mathlib
import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.Next.N11Portraits.Shared

namespace Arche.Lessons.Astra.SeriesIndecomposableGroups1.Dihedral

open Arche.Lessons.GroupSeries.Defs DihedralGroup Subgroup
open scoped commutatorElement Pointwise

noncomputable section

abbrev D := DihedralGroup
variable {n m : ℕ} {G F : Type*} [Group G] [Group F]

def split (H K : Subgroup G) := H ≠ ⊥ ∧ K ≠ ⊥ ∧ IsDirectProduct H K
def decomposes (G : Type*) [Group G] := ∃ H K : Subgroup G, split H K

namespace split
variable {H K : Subgroup G}
lemma flip (d : split H K) : split K H :=
  ⟨d.2.1,d.1,d.2.2.2.1,d.2.2.1,(sup_comm _ _).trans d.2.2.2.2.1,
    (inf_comm _ _).trans d.2.2.2.2.2⟩
lemma comp (d : split H K) : H.IsComplement' K := by
  have := d.2.2.2.1
  apply isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr d.2.2.2.2.2)
  rw [← Subgroup.mul_normal, d.2.2.2.2.1, coe_top]
lemma proper (d : split H K) : H ≠ ⊤ := by
  intro eq
  exact d.2.1 (by simpa [eq] using d.2.2.2.2.2)
lemma comm (d : split H K) {a b : G} (ha : a ∈ H) (hb : b ∈ K) : a * b = b * a :=
  commute_of_normal_of_disjoint H K d.2.2.1 d.2.2.2.1 d.comp.disjoint a b ha hb
lemma equiv (d : split H K) : Nonempty ((H × K) ≃* G) := by
  let f : H × K →* G := MonoidHom.mk' (fun z => z.1.val * z.2.val) (by
    rintro ⟨a,b⟩ ⟨c,e⟩
    change a.val * c.val * (b.val * e.val) = a.val * b.val * (c.val * e.val)
    rw [← mul_assoc, mul_assoc a.val c.val, d.comm c.property b.property]
    group)
  exact ⟨MulEquiv.ofBijective f d.comp⟩
end split

def side (n : ℕ) (i : ZMod n) : Subgroup (D n) := closure {r 1 ^ 2, sr i}
def axis (n : ℕ) : Subgroup (D n) := zpowers (r 1 ^ (n/2))
def rot (n : ℕ) : Subgroup (D n) := zpowers (r 1)
variable {H K : Subgroup (D n)}

private lemma rotate [NeZero n] (i : ZMod n) : (r i : D n) ∈ rot n := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
  exact ⟨j, r_one_zpow j⟩

private lemma outside [NeZero n] (h : ¬ H ≤ rot n) : ∃ i, sr i ∈ H := by
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp h
  cases g with
  | r i => exact absurd (rotate i) ng
  | sr i => exact ⟨i,hg⟩

private lemma sideIso [NeZero n] (i : ZMod n) :
    Nonempty (side n i ≃* D (n / Nat.gcd n 2)) := by
  let A := side n i
  let x : A := ⟨sr i, subset_closure (by simp)⟩
  let y : A := ⟨sr (i+2), by
    have hu : (r 1 : D n) ^ 2 ∈ side n i := subset_closure (by simp)
    simpa [x] using (side n i).mul_mem x.property hu⟩
  have hx : orderOf x = 2 := (Subgroup.orderOf_coe x).symm.trans (orderOf_sr i)
  have hy : orderOf y = 2 := (Subgroup.orderOf_coe y).symm.trans (orderOf_sr (i+2))
  have eq : (x*y).val = (r 1 : D n) ^ 2 := by
    change sr i * sr (i+2) = _
    simp
  have ord : orderOf (x*y) = n / Nat.gcd n 2 := by
    rw [← Subgroup.orderOf_coe, eq, orderOf_pow, orderOf_r_one]
  have gen : closure {x,y} = ⊤ := by
    apply (map_injective A.subtype_injective)
    rw [Subgroup.map_top, A.range_subtype]
    apply le_antisymm (map_subtype_le _)
    change Subgroup.closure {(r 1 : D n)^2,sr i} ≤ _
    rw [Subgroup.closure_le]
    have xm : x ∈ Subgroup.closure ({x,y} : Set A) := subset_closure (by simp)
    have ym : y ∈ Subgroup.closure ({x,y} : Set A) := subset_closure (by simp)
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨x*y, mul_mem xm ym, eq⟩, ⟨x,xm,rfl⟩⟩
  obtain ⟨e,_⟩ := Arche.Lessons.Next.N11Portraits.Shared.two_involutions rfl hx hy gen
  rw [← ord]
  exact ⟨e.symm⟩

private lemma sideCard [NeZero n] (i : ZMod n) : Nat.card (side n i) = 2 * (n / Nat.gcd n 2) :=
  (Nat.card_congr (sideIso i).some.toEquiv).trans DihedralGroup.nat_card

private lemma gcdEven (h : Even n) : n.gcd 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp h)
private lemma gcdOdd (h : Odd n) : n.gcd 2 = 1 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by simpa [← even_iff_two_dvd] using h)).symm

private lemma properSide [NeZero n] (hn : 3 ≤ n) (d : split H K) {i : ZMod n} (hi : sr i ∈ H) :
    Even n ∧ H = side n i ∧ Nat.card H = n ∧ Nat.card K = 2 := by
  have two : (r 1 : D n)^2 ∈ H := by
    have hu := H.mul_mem hi (d.2.2.1.conj_mem _ hi (r 1))
    simp only [r_mul_sr,inv_r,sr_mul_r,sr_mul_sr] at hu
    have hv := H.inv_mem hu
    rw [inv_r, show -(i-1 + -1-i) = 2 by ring] at hv
    simpa using hv
  have le : side n i ≤ H := by
    rw [side, Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨two,hi⟩
  have c := d.comp.card_mul_card
  rw [DihedralGroup.nat_card] at c
  have lb : 2 ≤ Nat.card K := by
    have lt := card_lt_of_lt (bot_lt_iff_ne_bot.mpr d.2.1)
    rw [card_bot] at lt
    exact lt
  have ub : Nat.card H ≤ n := by nlinarith
  have ev : Even n := by
    by_contra not
    have l := card_le_of_le le
    rw [sideCard, gcdOdd (Nat.not_even_iff_odd.mp not)] at l
    omega
  have sc := sideCard i
  rw [gcdEven ev] at sc
  have dv := even_iff_two_dvd.mp ev
  have eq := eq_of_le_of_card_ge le (by omega)
  have hc : Nat.card H = n := by rw [← eq]; omega
  rw [hc, mul_comm] at c
  exact ⟨ev,eq.symm,hc,Nat.eq_of_mul_eq_mul_right (by omega) c⟩

private lemma axisInfo [NeZero n] (hn : 3 ≤ n) (ev : Even n) :
    axis n = center (D n) ∧ Nat.card (axis n) = 2 := by
  constructor
  · rw [axis, r_one_pow, center_eq_closure_of_even_ne_two ev (by omega)]
  · rw [axis, Nat.card_zpowers, orderOf_pow_of_dvd (by omega : n/2 ≠ 0) (by
      rw [orderOf_r_one]; exact ⟨2, by have := even_iff_two_dvd.mp ev; omega⟩),
      orderOf_r_one]
    exact Nat.div_eq_of_eq_mul_left (by omega) (by have := even_iff_two_dvd.mp ev; omega)

private lemma centralFactor {A B : Subgroup G} (d : split A B) (ab : IsMulCommutative A) :
    A ≤ center G := by
  intro x hx
  apply mem_center_iff.mpr
  intro g
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp (Set.eq_univ_iff_forall.mp (IsComplement.mul_eq d.comp) g)
  have hax : a*x=x*a := congrArg Subtype.val (ab.is_comm.comm (⟨a,ha⟩ : A) ⟨x,hx⟩)
  rw [mul_assoc, ← d.comm hx hb, ← mul_assoc, hax, mul_assoc]

private lemma special [NeZero n] (hn : 3 ≤ n) (d : split H K) (ev : Even n)
    (ck : Nat.card K = 2) : K = axis n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isCyclic_of_prime_card ck
  have le := centralFactor d.flip (IsCyclic.isMulCommutative (α := K))
  obtain ⟨e,sz⟩ := axisInfo hn ev
  rw [← e] at le
  exact eq_of_le_of_card_ge le (by omega)

private lemma reduceSide [NeZero n] (i : ZMod n) :
    side n i = side n 0 ∨ side n i = side n 1 := by
  let k := i.val
  have mem : (sr i : D n) ∈ side n ((k%2 : ℕ) : ZMod n) := by
    have eq : i = ((k%2 : ℕ) : ZMod n) + ↑(2*(k/2)) := by
      rw [← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    have u : (r 1 : D n)^2 ∈ side n ((k%2 : ℕ) : ZMod n) := subset_closure (by simp)
    have v : (sr ((k%2 : ℕ) : ZMod n) : D n) ∈ side n ((k%2 : ℕ) : ZMod n) :=
      subset_closure (by simp)
    have t := mul_mem v (pow_mem u (k/2))
    rw [← pow_mul,r_one_pow,sr_mul_r,← eq] at t
    exact t
  have le : side n i ≤ side n ((k%2 : ℕ) : ZMod n) := by
    rw [side, Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨subset_closure (by simp),mem⟩
  have eq := eq_of_le_of_card_ge le (by rw [sideCard,sideCard])
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left; simpa [h] using eq
  · right; simpa [h] using eq

private lemma notrot : (sr 0 : D n) ∉ rot n := by
  rintro ⟨j,h⟩
  change (r 1 : D n)^j = sr 0 at h
  rw [r_one_zpow] at h
  contradiction

private lemma listSide [NeZero n] (hn : 3 ≤ n) (d : split H K) (h : ¬ H ≤ rot n) :
    n % 4 = 2 ∧ (H = side n 0 ∨ H = side n 1) ∧ K = axis n := by
  obtain ⟨i,hi⟩ := outside h
  obtain ⟨ev,hs,_,ck⟩ := properSide hn d hi
  have eq := special hn d ev ck
  refine ⟨?_, hs ▸ reduceSide i, eq⟩
  have dv := even_iff_two_dvd.mp ev
  by_contra no
  have le : K ≤ H := by
    rw [eq, axis, zpowers_le, hs, show n/2 = 2*(n/4) by omega, pow_mul]
    exact pow_mem (subset_closure (by simp)) _
  exact d.2.1 ((inf_eq_right.mpr le).symm.trans d.2.2.2.2.2)

private lemma orient (d : split H K) : (¬ H ≤ rot n) ∨ (¬ K ≤ rot n) := by
  by_contra! h
  have le := sup_le h.1 h.2
  rw [d.2.2.2.2.1] at le
  exact notrot (le (mem_top _))

private lemma never [NeZero n] (hn : 3 ≤ n) (ev : Even n) (i : ZMod n) :
    (r 1 : D n) ∉ side n i := by
  intro mem
  have all (j : ZMod n) : r j ∈ side n i := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective j
    rw [← r_one_zpow]
    exact zpow_mem mem _
  have top : side n i = ⊤ := by
    apply (eq_top_iff' _).mpr
    rintro (j | j)
    · exact all j
    · have h : sr i ∈ side n i := subset_closure (by simp)
      simpa using mul_mem h (all (j-i))
  have sz := sideCard i
  rw [top,card_top,DihedralGroup.nat_card,gcdEven ev] at sz
  omega

private lemma construct (hn : 3 ≤ n) (mod : n % 4 = 2) (i : ZMod n) :
    split (side n i) (axis n) := by
  have : NeZero n := ⟨by omega⟩
  have ev : Even n := even_iff_two_dvd.mpr (by omega)
  obtain ⟨e,sz⟩ := axisInfo hn ev
  have cs : Nat.card (side n i) = n := by rw [sideCard,gcdEven ev]; omega
  have idx : (side n i).index = 2 := by
    have hh := (side n i).index_mul_card
    rw [cs,DihedralGroup.nat_card] at hh
    exact Nat.eq_of_mul_eq_mul_right (by omega) hh
  have dis : Disjoint (side n i) (axis n) := by
    apply disjoint_iff.mpr
    have dvd := card_dvd_of_le (inf_le_right : side n i ⊓ axis n ≤ axis n)
    rw [sz] at dvd
    rcases (Nat.dvd_prime Nat.prime_two).mp dvd with c | c
    · exact card_eq_one.mp c
    have le : axis n ≤ side n i := inf_eq_right.mp (eq_of_le_of_card_ge inf_le_right (by omega))
    have hh : (r 1 : D n) ^ (n/2) ∈ side n i := le (mem_zpowers _)
    rw [show n/2 = 2*(n/4)+1 by omega, pow_succ, pow_mul] at hh
    have two : (r 1 : D n)^2 ∈ side n i := subset_closure (by simp)
    exact (never hn ev i ((mul_mem_cancel_left (pow_mem two (n/4))).mp hh)).elim
  have c := isComplement'_of_card_mul_and_disjoint (by rw [cs,sz,DihedralGroup.nat_card,mul_comm]) dis
  exact ⟨by rw [ne_eq,eq_bot_iff_card,cs]; omega, by rw [ne_eq,eq_bot_iff_card,sz]; decide,
    normal_of_index_eq_two idx, normal_of_le_center e.le, c.sup_eq_top,dis.eq_bot⟩

private lemma transport {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (d : decomposes X) :
    decomposes Y := by
  obtain ⟨A,B,ha,hb,na,nb,s,t⟩ := d
  let f := e.toMonoidHom
  have hi : Function.Injective f := e.injective
  have hs : Function.Surjective f := e.surjective
  exact ⟨A.map f,B.map f, mt (A.map_eq_bot_iff_of_injective hi).mp ha,
    mt (B.map_eq_bot_iff_of_injective hi).mp hb, na.map f hs, nb.map f hs,
    by rw [← Subgroup.map_sup,s,Subgroup.map_top,f.range_eq_top_of_surjective hs],
    by rw [← Subgroup.map_inf _ _ _ hi,t,Subgroup.map_bot]⟩

theorem inspect (hn : 3 ≤ n) : decomposes (D n) ↔ n % 4 = 2 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨H,K,d⟩
    rcases orient d with h | h
    · exact (listSide hn d h).1
    · exact (listSide hn d.flip h).1
  · exact fun h => ⟨_,_,construct hn h 0⟩

private lemma remak [Finite G] (c : Nat.card G = 2) : Indecomposable G := by
  refine ⟨?_, ?_⟩
  · by_contra! h
    have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩
    omega
  · rintro ⟨A,B,d⟩
    change split A B at d
    have h := d.comp.card_mul_card
    have u := card_lt_of_lt (bot_lt_iff_ne_bot.mpr d.1)
    have v := card_lt_of_lt (bot_lt_iff_ne_bot.mpr d.2.1)
    rw [card_bot] at u v
    nlinarith

def classification (m : ℕ) : Prop :=
  let n := 2*m
  (∀ A B : Subgroup (D n), split A B ↔
    ((A = side n 0 ∨ A = side n 1) ∧ B = axis n) ∨
    ((B = side n 0 ∨ B = side n 1) ∧ A = axis n)) ∧
  side n 0 ≠ side n 1 ∧ axis n = center (D n) ∧ Nat.card (axis n) = 2 ∧
  Indecomposable (axis n) ∧ ∀ i : ZMod n, Nonempty (side n i ≃* D m) ∧ Indecomposable (side n i)

theorem normalSubgroups :
    (∀ n : ℕ, 3 ≤ n → (decomposes (D n) ↔ n % 4 = 2)) ∧
    ∀ m : ℕ, 3 ≤ m → Odd m → classification m := by
  refine ⟨fun _ h => inspect h, ?_⟩
  intro m hm odd
  let n := 2*m
  have hn : 3 ≤ n := by unfold n; omega
  have : NeZero n := ⟨by omega⟩
  have ev : Even n := ⟨m,by unfold n; omega⟩
  have mod : n % 4 = 2 := by obtain ⟨k,hk⟩ := odd; unfold n; omega
  obtain ⟨e,sz⟩ := axisInfo hn ev
  refine ⟨?_, ?_, e,sz,remak sz, ?_⟩
  · intro A B
    constructor
    · intro d
      rcases orient d with h | h
      · exact Or.inl (listSide hn d h).2
      · exact Or.inr (listSide hn d.flip h).2
    · rintro (⟨(rfl|rfl),rfl⟩ | ⟨(rfl|rfl),rfl⟩)
      · exact construct hn mod 0
      · exact construct hn mod 1
      · exact (construct hn mod 0).flip
      · exact (construct hn mod 1).flip
  · intro eq
    have z : sr 0 ∈ side n 0 := subset_closure (by simp)
    have o : sr 1 ∈ side n 0 := eq.symm ▸ (show sr 1 ∈ side n 1 from subset_closure (by simp))
    exact never hn ev 0 (by simpa using mul_mem z o)
  · intro i
    have iso : Nonempty (side n i ≃* D m) := by
      have t := sideIso (n := n) i
      rw [gcdEven ev,show n/2=m by unfold n; omega] at t
      exact t
    refine ⟨iso, (nontrivial_iff_ne_bot _).mpr (construct hn mod i).1, fun d => ?_⟩
    have h := (inspect hm).mp (transport iso.some d)
    omega

-- The invariant proof only needs the upper bounds 2 (odd) and 4 (even).
private lemma invariantProd (e : (G × F) ≃* D n) :
    Nat.card (center G) * Nat.card (center F) = Nat.card (center (D n)) ∧
    (_root_.commutator G).index * (_root_.commutator F).index = (_root_.commutator (D n)).index := by
  constructor
  · rw [← map_center_eq e, card_map_of_injective (f := (e : (G × F) →* D n)) e.injective,
      Subgroup.center_prod, Nat.card_congr (prodEquiv (center G) (center F)).toEquiv, Nat.card_prod]
  · have eq : _root_.commutator (G × F) = (_root_.commutator G).prod (_root_.commutator F) := by
      exact (by rw [← commutator_prod_prod, top_prod_top]; rfl :
        _root_.commutator (G × F) = (⁅⊤,⊤⁆ : Subgroup G).prod (⁅⊤,⊤⁆ : Subgroup F))
    rw [← map_commutator_of_surjective (f := (e : (G × F) →* D n)) e.surjective,
      index_map_equiv,eq,index_prod]

private lemma derivedTwo : (r 1 : D n)^2 ∈ _root_.commutator (D n) := by
  have eq : (r 1 : D n)^2 = ⁅(r 1 : D n), sr 0⁆ := by
    simp [commutatorElement_def]
    ring_nf
  rw [eq]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

private lemma abLower [NeZero n] (h : H ≠ ⊥) : 2 ≤ (_root_.commutator H).index := by
  by_contra! hsmall
  have pos := index_ne_zero (H := _root_.commutator H)
  have full := index_eq_one.mp (show (_root_.commutator H).index = 1 by omega)
  have le : _root_.commutator H ≤ (rot n).subgroupOf H := by
    refine Subgroup.commutator_le.mpr ?_
    rintro ⟨x,hx⟩ _ ⟨y,hy⟩ _
    change x * y * x⁻¹ * y⁻¹ ∈ rot n
    cases x <;> cases y <;> simp only [inv_r,inv_sr,r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr] <;>
      exact rotate _
  rw [full] at le
  have ab : IsMulCommutative H := by
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have ax : a.val ∈ rot n := le (mem_top a)
    have bx : b.val ∈ rot n := le (mem_top b)
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp ax
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp bx
    change a.val * b.val = b.val * a.val
    rw [← hi,← hj,← zpow_add,← zpow_add,add_comm]
  have := (nontrivial_iff_ne_bot H).mpr h
  exact top_ne_bot (full.symm.trans ((commutator_eq_bot_iff H).mpr ab))

private lemma abBound [NeZero n] :
    (_root_.commutator (D n)).index ≤ 2 * n.gcd 2 := by
  let L := zpowers ((r 1 : D n)^2)
  have le : L ≤ _root_.commutator (D n) := zpowers_le.mpr derivedTwo
  have c := L.index_mul_card
  have sz : Nat.card L = n / Nat.gcd n 2 := by
    rw [show L = zpowers ((r 1 : D n)^2) from rfl, Nat.card_zpowers,orderOf_pow,orderOf_r_one]
  rw [sz,DihedralGroup.nat_card] at c
  have idx : L.index = 2 * Nat.gcd n 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n 2))
      (Nat.gcd_pos_of_pos_left 2 (NeZero.pos n)))
    rw [c,mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left n 2)]
  rw [← idx]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero) (index_dvd_of_le le)

private lemma invStep [NeZero n] (hn : 3 ≤ n) (ev : Even n) (d : split H K)
    (ck : Nat.card (center K) = 1) (ah : (_root_.commutator H).index = 2) : n % 4 = 2 := by
  have nc : ¬ K ≤ rot n := by
    intro le
    have ab : IsMulCommutative K := by
      refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (le a.property)
      obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (le b.property)
      change a.val * b.val = b.val * a.val
      rw [← hi,← hj,← zpow_add,← zpow_add,add_comm]
    rw [center_eq_top_iff.mpr ab,card_top] at ck
    exact d.2.1 (card_eq_one.mp ck)
  obtain ⟨i,hi⟩ := outside nc
  have nk := d.2.2.2.1
  let q := QuotientGroup.mk' K
  have onto : Function.Surjective (q.comp (rot n).subtype) := by
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K z
    cases g with
    | r j => exact ⟨⟨r j,rotate j⟩,rfl⟩
    | sr j =>
      have k : q (sr i) = 1 := (QuotientGroup.eq_one_iff _).mpr hi
      refine ⟨⟨r (j-i),rotate _⟩, ?_⟩
      change q (r (j-i)) = q (sr j)
      rw [← sr_mul_sr, map_mul, k, one_mul]
  have : IsCyclic (rot n) := by unfold rot; infer_instance
  have : IsCyclic (D n ⧸ K) := isCyclic_of_surjective _ onto
  have : IsCyclic H := isCyclic_of_surjective d.comp.QuotientMulEquiv d.comp.QuotientMulEquiv.surjective
  have ab := IsCyclic.isMulCommutative (α := H)
  rw [(commutator_eq_bot_iff H).mpr ab,index_bot] at ah
  have he := special hn d.flip ev ah
  have le : _root_.commutator (D n) ≤ K := Normal.quotient_commutative_iff_commutator_le.mp
    (IsCyclic.isMulCommutative (α := D n ⧸ K))
  have dv := even_iff_two_dvd.mp ev
  by_contra no
  have sub : H ≤ K := by
    rw [he,axis,zpowers_le,show n/2=2*(n/4) by omega,pow_mul]
    exact pow_mem (le derivedTwo) _
  exact d.1 ((inf_eq_left.mpr sub).symm.trans d.2.2.2.2.2)

theorem invariants (hn : 3 ≤ n) : decomposes (D n) ↔ n % 4 = 2 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, fun mod => ⟨_,_,construct hn mod 0⟩⟩
  rintro ⟨H,K,d⟩
  obtain ⟨z,ab⟩ := invariantProd d.equiv.some
  have t := abBound (n := n)
  rw [← ab] at t
  have h := abLower d.1
  have k := abLower d.2.1
  have ev : Even n := by
    by_contra no
    rw [gcdOdd (Nat.not_even_iff_odd.mp no)] at t
    nlinarith
  rw [gcdEven ev] at t
  have hh : (_root_.commutator H).index = 2 := by nlinarith
  have kk : (_root_.commutator K).index = 2 := by nlinarith
  obtain ⟨c,sz⟩ := axisInfo hn ev
  rw [← c,sz] at z
  rcases (Nat.dvd_prime Nat.prime_two).mp (show Nat.card (center H) ∣ 2 from ⟨Nat.card (center K),z.symm⟩) with a | a
  · exact invStep hn ev d.flip a kk
  · rw [a] at z
    exact invStep hn ev d (by omega) hh


end
end Arche.Lessons.Astra.SeriesIndecomposableGroups1.Dihedral
