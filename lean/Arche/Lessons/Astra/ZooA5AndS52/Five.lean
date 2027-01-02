import Arche.Lessons.Astra.ZooA5AndS51.Symmetric
import Arche.Lessons.Catalogue.Sylow.SharedS06
import Arche.Lessons.Products.Holomorph

namespace Arche.Lessons.Astra.ZooA5AndS52.Five

open Equiv Equiv.Perm Subgroup
open Arche.Lessons.Catalogue.Sylow.SharedS06
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Astra.ZooA5AndS51
abbrev G := Perm (Fin 5)
abbrev A := alternatingGroup (Fin 5)
abbrev N (P : Subgroup G) := Subgroup.normalizer (P : Set G)
abbrev row (n : ℕ) := {P : Subgroup G | Nat.card P = n}
abbrev x : G := c[1,2,3,4,0]
abbrev y : G := c[1,2,4,3]

lemma size : Nat.card G = 120 := by rw [Nat.card_perm,Nat.card_fin]; decide
lemma alt : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide

lemma normal (H : Subgroup G) : H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤ := by
  constructor
  · intro h
    have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (H.subgroupOf A) with e|e
    · have dis := subgroupOf_eq_bot.mp e
      let f := sign.comp H.subtype
      have inj : Function.Injective f := by
        apply (injective_iff_map_eq_one f).mpr
        intro z hz
        exact Subtype.ext (Subgroup.disjoint_def.mp dis z.property (mem_alternatingGroup.mpr hz))
      left
      apply eq_bot_iff.mpr
      intro z hz
      have central : z ∈ center G := by
        apply mem_center_iff.mpr
        intro g
        apply mul_inv_eq_iff_eq_mul.mp
        have ee : f ⟨g*z*g⁻¹,h.conj_mem z hz g⟩ = f ⟨z,hz⟩ := by
          change sign (g*z*g⁻¹) = sign z
          rw [map_mul,map_mul,map_inv,mul_comm (sign g),mul_inv_cancel_right]
        exact congrArg Subtype.val (inj ee)
      rw [Symmetric.center] at central
      exact central
    · have le := subgroupOf_eq_top.mp e
      have d := card_dvd_of_le le
      have b := H.card_le_card_group
      rw [size] at b
      rw [alt] at d
      obtain ⟨k,hk⟩ := d
      have hp : 0 < Nat.card H := Nat.card_pos
      right
      by_cases hc : Nat.card H = 60
      · exact .inl (eq_of_le_of_card_ge le (by rw [alt,hc])).symm
      · exact .inr (H.eq_top_of_card_eq (by
          rw [size,hk]
          rw [hk] at b hp hc
          omega))
  · rintro (rfl|rfl|rfl) <;> infer_instance

lemma two (H : Subgroup G) (hi : H.index = 2) : H = A := by
  have hc := H.index_mul_card
  rw [hi,size] at hc
  rcases (normal H).mp (normal_of_index_eq_two hi) with rfl|rfl|rfl
  · rw [card_bot] at hc; omega
  · rfl
  · rw [card_top,size] at hc; omega

lemma derived : _root_.commutator G = A := by
  have le : _root_.commutator G ≤ A := Group.Abelianization.commutator_le_ker sign
  rcases (normal (_root_.commutator G)).mp inferInstance with h|h|h
  · have eq := ((commutator_eq_bot_iff G).mp h).is_comm.comm (swap 1 2) (swap 1 3)
    exact (False.elim ((by decide : (swap 1 2 : G) * swap 1 3 ≠ swap 1 3 * swap 1 2) eq))
  · exact h
  · rw [h] at le
    have := Nat.le_of_dvd (show 0 < Nat.card A from Nat.card_pos) (Subgroup.card_dvd_of_le le)
    rw [card_top,size,alt] at this
    omega

lemma six : (row 5).ncard = 6 := by
  classical
  have e := elementCount (G := G) Nat.prime_five
  have h : Nat.card {g : G // orderOf g = 5} = 24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact Symmetric.totals.2.2.2.2.1
  rw [h] at e
  rw [← Nat.card_coe_set_eq]
  exact Nat.eq_of_mul_eq_mul_right (show 0 < 5 - 1 by decide) e.symm

lemma conjugate {P : Subgroup G} (h : P ∈ row 5) :
    ∃ g : G, (zpowers x).map (MulAut.conj g).toMonoidHom = P := by
  change Nat.card P = 5 at h
  have : IsCyclic P := isCyclic_of_prime_card h
  obtain ⟨s,hs⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have he : orderOf s.val = 5 := (Subgroup.orderOf_coe s).trans (hs.trans h)
  have ct : s.val.cycleType = {5} := by
    rcases Symmetric.props s.val with ⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨k,_,_⟩
    all_goals first | exact k | rw [he] at e; contradiction
  obtain ⟨g,hg⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr
    ((show x.cycleType = {5} by decide +kernel).trans ct.symm))
  refine ⟨g,?_⟩
  rw [MonoidHom.map_zpowers]
  change zpowers (g*x*g⁻¹) = P
  rw [hg]
  exact eq_of_le_of_card_ge (zpowers_le.mpr s.property) (by rw [Nat.card_zpowers,he,h])

lemma cx : Nat.card (zpowers x) = 5 := by
  rw [Nat.card_zpowers,← lcm_cycleType,show x.cycleType = {5} by decide +kernel]; decide

open scoped Pointwise in
lemma nc {P : Subgroup G} (h : P ∈ row 5) : Nat.card (N P) = 20 := by
  let : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
  have orb : MulAction.orbit G P = row 5 := by
    obtain ⟨g,hg⟩ := conjugate h
    have he : P ∈ MulAction.orbit G (zpowers x) := ⟨g,hg⟩
    rw [MulAction.orbit_eq_iff.mpr he]
    ext Q
    constructor
    · rintro ⟨k,rfl⟩
      exact (Nat.card_congr ((MulAut.conj k).subgroupMap (zpowers x)).symm.toEquiv).trans cx
    · exact conjugate
  have stab : MulAction.stabilizer G P = N P := by
    ext g
    exact Subgroup.mem_normalizer_iff_map_conj_eq.symm
  have idx := MulAction.index_stabilizer G P
  rw [stab,orb,six] at idx
  have eq := (N P).index_mul_card
  rw [size,idx] at eq
  omega

lemma transitive {P : Subgroup G} (h : P ∈ row 5) (a b : Fin 5) :
    ∃ u ∈ N P, u a = b := by
  obtain ⟨g,rfl⟩ := conjugate h
  have orbit : ∀ a b : Fin 5, ∃ k : Fin 5, (x ^ k.val) a = b := by decide +kernel
  obtain ⟨k,hk⟩ := orbit (g.symm a) (g.symm b)
  refine ⟨_,le_normalizer ⟨_,pow_mem (mem_zpowers x) k.val,rfl⟩,?_⟩
  change (g * x ^ k.val * g⁻¹) a = b
  rw [Perm.mul_apply,Perm.inv_def,Perm.mul_apply,hk,g.apply_symm_apply]

lemma unique {H : Subgroup G} (hh : H ∈ row 20) :
    Nat.card {P : Subgroup H // Nat.card P = 5} = 1 :=
  oneOfLt (G := H) Nat.prime_five (by decide : 0 < 4) (by decide) hh

lemma recover {H : Subgroup G} (hh : H ∈ row 20) :
    ∃ P ∈ row 5, N P = H := by
  obtain ⟨_,⟨Q,hq⟩⟩ := Nat.card_eq_one_iff_unique.mp (unique hh)
  let P := Q.map H.subtype
  have hp : Nat.card P = 5 :=
    (Nat.card_congr (Q.equivMapOfInjective _ H.subtype_injective).symm.toEquiv).trans hq
  have le : P ≤ H := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  have hn : (P.subgroupOf H).Normal :=
    normalOfOne Nat.prime_five (show Nat.card H = 5*4 from hh) (by decide) (unique hh) _
      ((Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans hp)
  exact ⟨P,hp,(eq_of_le_of_card_ge ((normal_subgroupOf_iff_le_normalizer le).mp hn)
    (show Nat.card (N P) ≤ Nat.card H from (nc hp).le.trans (Eq.ge hh))).symm⟩

lemma bij : Set.BijOn N (row 5) (row 20) := by
  refine ⟨fun _ hp => nc hp, ?_, fun _ hh => recover hh⟩
  intro P hp Q hq eq
  have pl : P ≤ N P := le_normalizer
  have ql : Q ≤ N P := eq.symm ▸ le_normalizer
  have ss := (Nat.card_eq_one_iff_unique.mp (unique (H := N P) (nc hp))).1
  have e : P.subgroupOf (N P) = Q.subgroupOf (N P) := congrArg Subtype.val (ss.elim
    ⟨_,(Nat.card_congr (subgroupOfEquivOfLe pl).toEquiv).trans hp⟩
    ⟨_,(Nat.card_congr (subgroupOfEquivOfLe ql).toEquiv).trans hq⟩)
  exact (map_subgroupOf_eq_of_le pl).symm.trans
    ((congrArg (Subgroup.map (N P).subtype) e).trans (map_subgroupOf_eq_of_le ql))

abbrev L := Subgroup.closure ({x,y} : Set G)

lemma gen : L = N (zpowers x) := by
  have xy : y*x*y⁻¹ = x^2 := by decide
  have le : L ≤ N (zpowers x) := by
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|hg)
    · exact le_normalizer (mem_zpowers x)
    · obtain rfl : g = y := hg
      apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      rw [MonoidHom.map_zpowers]
      change zpowers (y*x*y⁻¹) = zpowers x
      rw [xy]
      exact eq_of_le_of_card_ge (zpowers_le.mpr (pow_mem (mem_zpowers x) 2))
        (by rw [cx,Nat.card_zpowers,← lcm_cycleType,show (x^2).cycleType = {5} by decide +kernel]; decide)
  have a := card_dvd_of_le (show zpowers x ≤ L from zpowers_le.mpr (subset_closure (by simp)))
  have b := card_dvd_of_le (show zpowers y ≤ L from zpowers_le.mpr (subset_closure (by simp)))
  rw [cx] at a
  rw [Nat.card_zpowers,← lcm_cycleType,show y.cycleType = {4} by decide +kernel] at b
  have d : 20 ∣ Nat.card L := (show Nat.Coprime 5 4 by decide).mul_dvd_of_dvd_of_dvd a b
  apply eq_of_le_of_card_ge le
  rw [nc cx]
  exact Nat.le_of_dvd Nat.card_pos d

lemma affine : L = SemiNamedAffineMaps (ZMod 5) := by
  apply eq_of_le_of_card_ge
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨semiNamedAffinePair (ZMod 5) 1 1,by apply Equiv.ext; intro i; fin_cases i <;> rfl⟩
    · exact ⟨semiNamedAffinePair (ZMod 5) 0 (Units.mk0 2 (by decide)),by apply Equiv.ext; intro i; fin_cases i <;> rfl⟩
  · rw [gen,nc cx]
    exact Arche.Lessons.Products.Holomorph.holNamedFiveOpeningProper.1.le

abbrev onZ (f : G) : Perm (ZMod 5) := f

theorem certificate :
    (∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤) ∧
    (∀ H : Subgroup G, H.index = 2 ↔ H = A) ∧ _root_.commutator G = A ∧
    (row 5).ncard = 6 ∧ (row 20).ncard = 6 ∧ Set.BijOn N (row 5) (row 20) ∧
    (∀ H ∈ row 20, ∃ P ∈ row 5, H = N P ∧ ∀ a b : Fin 5, ∃ u ∈ H, u a = b) ∧
    (∀ i : ZMod 5, onZ x i = i+1 ∧ onZ y i = 2*i) ∧
    N (zpowers x) = L ∧ Nat.card L = 20 ∧
    (1 + 15 + 24 = (40 : ℕ) ∧ 40 ∣ Nat.card G ∧ ∀ H : Subgroup G, Nat.card H ≠ 40) ∧
    (∀ g : G, g ∈ N (zpowers x) ↔ ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ i : ZMod 5, onZ g i = a*i+b) := by
  refine ⟨normal,fun H => ⟨two H,by rintro rfl; exact alternatingGroup.index_eq_two⟩,derived,
    six,bij.ncard_eq.symm.trans six,bij,?_,by decide,gen.symm,gen ▸ nc cx,?_,?_⟩
  · intro H hh
    obtain ⟨P,hp,rfl⟩ := recover hh
    exact ⟨P,hp,rfl,transitive hp⟩
  · refine ⟨rfl,by rw [size]; decide,fun H h => ?_⟩
    have e := H.index_mul_card
    rw [h,size] at e
    have c := H.index_normalCore_le_factorial_index
    rw [show H.index = 3 by omega,show (3 : ℕ).factorial = 6 by decide] at c
    have le := Nat.le_of_dvd (show 0 < Nat.card H from Nat.card_pos)
      (card_dvd_of_le H.normalCore_le)
    rw [h] at le
    rcases (normal H.normalCore).mp inferInstance with z|z|z
    · rw [z,index_bot,size] at c; omega
    · rw [z,alt] at le; omega
    · rw [z,card_top,size] at le; omega
  · intro g
    rw [← gen,affine]
    constructor
    · rintro ⟨⟨b,a⟩,rfl⟩
      exact ⟨a,b.toAdd,a.ne_zero,fun _ => rfl⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨semiNamedAffinePair (ZMod 5) b (Units.mk0 a h), (Equiv.ext e).symm⟩

end Arche.Lessons.Astra.ZooA5AndS52.Five
