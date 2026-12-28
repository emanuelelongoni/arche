import Arche.Lessons.CertFour.PermSmall.A5Census
import Arche.Lessons.Astra.ZooA5AndS51.Symmetric

namespace Arche.Lessons.Astra.ZooA5AndS52.SplitFive
open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall
open Shared Arche.Lessons.Permutations.ClassSplitting
open Arche.Lessons.Astra.ZooA5AndS51

abbrev G := A 5
abbrev d : G := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
abbrev r : G := ⟨c[0,1,2], by rw [mem_alternatingGroup]; decide⟩
abbrev x : G := ⟨c[0,1,2,3,4], by rw [mem_alternatingGroup]; decide⟩
abbrev t : Perm (Fin 5) := swap 0 1
abbrev y : G := moved x t

lemma no_odd : ¬ CommutesWithOdd x.val := by
  have central : Symmetric.C x.val = Subgroup.zpowers x.val := by
    apply Symmetric.powers
    rw [show Nat.card (Symmetric.C x.val) = 5 from Symmetric.size_x,
      ← lcm_cycleType,show x.val.cycleType = {5} by decide +kernel]
    decide
  rintro ⟨a,ha,e⟩
  have h : a ∈ Symmetric.C x.val := Subgroup.mem_centralizer_singleton_iff.mpr e
  rw [central] at h
  have even := (Subgroup.zpowers_le.mpr x.property) h
  exact signsDiffer ((mem_alternatingGroup.mp even).symm.trans ha)

lemma inClassG (a b : G) : b ∈ conjugatesOf a ↔ b.val ∈ anClass a := by
  rw [← mk_eq_iff,ConjClasses.mk_eq_mk_iff_isConj,isConj_comm]
  rfl

lemma cardClass (a : G) : (conjugatesOf a).ncard = (anClass a).ncard := by
  rw [ncard_anClass]
  congr 1

lemma whole (a : G) (h : CommutesWithOdd a.val) :
    conjugatesOf a = {b | typeA b = typeA a} ∧
    (conjugatesOf a).ncard = countS 5 (typeA a) := by
  have e := (splitting_criterion (by decide) a _ rfl).2.1 h
  constructor
  · ext b
    rw [inClassG,← e,mem_snClass]
    rfl
  · rw [cardClass,← e,ncard_snClass]

lemma of_center {a b : G} (ha : a ∈ Subgroup.center G) (h : a ∈ conjugatesOf b) :
    (conjugatesOf b).ncard = 1 := by
  rw [(show IsConj b a from h).conjugatesOf_eq]
  suffices conjugatesOf a = {a} by rw [this,Set.ncard_singleton]
  ext z
  change IsConj a z ↔ z = a
  constructor
  · intro e
    obtain ⟨u,rfl⟩ := isConj_iff.mp e
    rw [Subgroup.mem_center_iff.mp ha u,mul_inv_cancel_right]
  · rintro rfl
    exact IsConj.refl _

theorem certificate :
    conjugatesOf (1 : G) = {1} ∧
    conjugatesOf d = {a | typeA a = {2,2}} ∧ (conjugatesOf d).ncard = 15 ∧
    conjugatesOf r = {a | typeA a = {3}} ∧ (conjugatesOf r).ncard = 20 ∧
    conjugatesOf x ∪ conjugatesOf y = {a | typeA a = {5}} ∧
    Disjoint (conjugatesOf x) (conjugatesOf y) ∧
    (conjugatesOf x).ncard = 12 ∧ (conjugatesOf y).ncard = 12 ∧
    MulAut.conj t '' anClass x = anClass y ∧ MulAut.conj t '' anClass y = anClass x ∧
    (∀ a : G, orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 5) ∧
    {a : G | orderOf a = 1}.ncard = 1 ∧ {a : G | orderOf a = 2}.ncard = 15 ∧
    {a : G | orderOf a = 3}.ncard = 20 ∧ {a : G | orderOf a = 5}.ncard = 24 ∧
    Subgroup.center G = ⊥ := by
  obtain ⟨ed,cd⟩ := whole d ⟨t,by decide,by decide⟩
  obtain ⟨er,cr⟩ := whole r ⟨swap 3 4,by decide,by decide⟩
  rw [show typeA d = {2,2} by decide +kernel] at ed cd
  rw [show typeA r = {3} by decide +kernel] at er cr
  have nd : (conjugatesOf d).ncard = 15 := cd.trans (by decide +kernel)
  have nr : (conjugatesOf r).ncard = 20 := cr.trans (by decide +kernel)
  have two := (splitting_criterion (by decide) x _ rfl).2.2.1 no_odd
  obtain ⟨_,_,cover5,_,dis,forward,cx,cy,back⟩ := two.2.2 t (by decide)
  have tx : x.val.cycleType = {5} := by decide +kernel
  have c5 : (snClass x.val).ncard = 24 := by rw [ncard_snClass,tx]; decide +kernel
  have nx : (conjugatesOf x).ncard = 12 := by rw [cardClass]; omega
  have ny : (conjugatesOf y).ncard = 12 := by rw [cardClass]; unfold y; omega
  have union5 : conjugatesOf x ∪ conjugatesOf y = {a | typeA a = {5}} := by
    ext a
    rw [Set.mem_union,inClassG,inClassG,← Set.mem_union,← cover5,mem_snClass,tx]
    rfl
  have separate5 : Disjoint (conjugatesOf x) (conjugatesOf y) :=
    Set.disjoint_left.mpr fun a hx hy =>
      Set.disjoint_left.mp dis ((inClassG x a).mp hx) ((inClassG y a).mp hy)
  refine ⟨?_,ed,nd,er,nr,union5,separate5,nx,ny,forward,back,A5Census.orders,
    A5Census.count1,?_,?_,?_,?_⟩
  · ext a
    change IsConj (1 : G) a ↔ a = 1
    simp [eq_comm]
  · simp only [fun g => (A5Census.order_type g).2.1]
    rwa [← ed]
  · simp only [fun g => (A5Census.order_type g).2.2.1]
    rwa [← er]
  · simp only [fun g => (A5Census.order_type g).2.2.2]
    rw [← union5,Set.ncard_union_eq separate5,nx,ny]
  · refine eq_bot_iff.mpr fun a ha => ?_
    rcases A5Census.types a with h|h|h|h
    · exact Subtype.ext (cycleType_eq_zero.mp h)
    · have := of_center ha (b := d) (by rw [ed]; exact h)
      omega
    · have := of_center ha (b := r) (by rw [er]; exact h)
      omega
    · have mem : a ∈ conjugatesOf x ∪ conjugatesOf y := by rw [union5]; exact h
      rcases mem with l | l <;> have := of_center ha l <;> omega

end Arche.Lessons.Astra.ZooA5AndS52.SplitFive
