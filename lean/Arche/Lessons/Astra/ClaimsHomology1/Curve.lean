import Arche.Lessons.Astra.ClaimsHomology1.Shared
import Arche.Lessons.Astra.ClaimsHomology1.Arc
import Arche.Lessons.Astra.ClaimsHomology1.Degree
import Arche.Lessons.Astra.ClaimsHomology1.Separation
import Arche.Lessons.Astra.ClaimsHomology1.FlatCycle

namespace Arche.Lessons.Astra.ClaimsHomology1.Curve

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small Shared
noncomputable section
variable {R : Type} [CommRing R]


open Set Degree Separation
abbrev PathArc (A : Set Space3) (p q : Space3) :=
  ∃ f : C(unitInterval,Space3), Function.Injective f ∧ f 0 = p ∧ f 1 = q ∧ range f = A

structure Loop (A B : Set Space3) (p q : Space3) : Prop where
  left : PathArc A p q
  right : PathArc B p q
  meet : A ∩ B = {p,q}
  ne : p ≠ q

variable {A B : Set Space3} {p q : Space3} {z w : Chain R Space3 2} {n m : R}

lemma PathArc.compact (a : PathArc A p q) : IsCompact A := by
  obtain ⟨f,_,_,_,rfl⟩ := a
  exact isCompact_range f.continuous

lemma PathArc.constant (a : PathArc A p q) {u v : Chain R Space3 3}
    (hu : u ∈ region R Aᶜ 3) (hv : v ∈ region R Aᶜ 3)
    (h : bd R Space3 2 u = bd R Space3 2 v) :
    deg p (u-v) = deg q (u-v) := by
  obtain ⟨f,_,rfl,rfl,rfl⟩ := a
  exact along f (Submodule.sub_mem _ hu hv) (by rw [map_sub,h,sub_self])

/-- Oriented from p to q on the second arc. The signed count of passages
is the change of the winding number of the difference of the fillings. -/
def Links (A B : Set Space3) (p q : Space3) (z : Chain R Space3 2) (n : R) :=
  ∃ a ∈ region R Aᶜ 3, ∃ b ∈ region R Bᶜ 3,
    bd R Space3 2 a = z ∧ bd R Space3 2 b = z ∧ deg p (a-b) - deg q (a-b) = n

theorem existsLink (l : Loop A B p q) (hz : z ∈ region R (A ∪ B)ᶜ 2)
    (hc : bd R Space3 1 z = 0) : ∃ n, Links A B p q z n := by
  obtain ⟨f,hi,_,_,rfl⟩ := l.left
  obtain ⟨g,hj,_,_,rfl⟩ := l.right
  obtain ⟨a,ha,da⟩ := Arc.outside f hi (narrow subset_union_left hz) hc
  obtain ⟨b,hb,db⟩ := Arc.outside g hj (narrow subset_union_right hz) hc
  exact ⟨_,a,ha,b,hb,da,db,rfl⟩

theorem unique (l : Loop A B p q) (h : Links A B p q z n) (g : Links A B p q z m) :
    n = m := by
  obtain ⟨a,ha,b,hb,da,db,rfl⟩ := h
  obtain ⟨c,hc,d,hd,dc,dd,rfl⟩ := g
  have e := PathArc.constant l.left ha hc (da.trans dc.symm)
  have f := PathArc.constant l.right hb hd (db.trans dd.symm)
  simp only [map_sub] at e f ⊢
  linear_combination e - f

lemma Links.sub (h : Links A B p q z n) (g : Links A B p q w m) :
    Links A B p q (z-w) (n-m) := by
  obtain ⟨a,ha,b,hb,da,db,rfl⟩ := h
  obtain ⟨c,hc,d,hd,dc,dd,rfl⟩ := g
  refine ⟨a-c,Submodule.sub_mem _ ha hc,b-d,Submodule.sub_mem _ hb hd,
    by rw [map_sub,da,dc],by rw [map_sub,db,dd],?_⟩
  simp only [map_sub]; abel

lemma zeroLink (h : Fills (A ∪ B)ᶜ z) : Links A B p q z 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,narrow subset_union_left ha,a,narrow subset_union_right ha,rfl,rfl,by simp⟩

lemma twoPoints {s : Chain R Space3 3} (ne : p ≠ q)
    (hs : s ∈ region R {p,q}ᶜ 3) (hc : bd R Space3 2 s = 0)
    (hp : deg p s = 0) (hq : deg q s = 0) : Fills {p,q}ᶜ s := by
  obtain ⟨a,ha,da⟩ := (deg_zero p (atPoint (show p ∈ ({p,q} : Set Space3) by simp) hs) hc).mp hp
  obtain ⟨b,hb,db⟩ := (deg_zero q (atPoint (show q ∈ ({p,q} : Set Space3) by simp) hs) hc).mp hq
  rw [show ({p,q} : Set Space3) = {p} ∪ {q} by rw [singleton_union],compl_union]
  apply glue isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl ha hb da
  rw [← compl_inter,Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr ne),compl_empty]
  apply full
  rw [map_sub,da,db,sub_self]

theorem fill (l : Loop A B p q) (h : Links A B p q z 0) : Fills (A ∪ B)ᶜ z := by
  obtain ⟨a,ha,b,hb,da,db,e⟩ := h
  have hs : a-b ∈ region R {p,q}ᶜ 3 := by
    rw [← l.meet]
    exact Submodule.sub_mem _ (narrow inter_subset_left ha) (narrow inter_subset_right hb)
  have ds : bd R Space3 2 (a-b) = 0 := by rw [map_sub,da,db,sub_self]
  obtain ⟨u,hu,du,fu⟩ := Point.move p (PathArc.compact l.right).isBounded
    (atPoint (mem_insert _ _) hs) ds
  have dp := degBd (mem_singleton p) fu
  have eq := PathArc.constant l.right hu (Submodule.zero_mem _) (by rw [du,map_zero])
  rw [sub_zero] at eq
  rw [compl_union]
  apply glue (PathArc.compact l.left).isClosed.isOpen_compl
    (PathArc.compact l.right).isClosed.isOpen_compl ha (Submodule.add_mem (region R Bᶜ 3) hb hu) da
  rw [← compl_inter,l.meet,← sub_sub]
  have hu' : u ∈ region R {p,q}ᶜ 3 := by rw [← l.meet]; exact narrow inter_subset_right hu
  apply twoPoints (s := a-b-u) l.ne (Submodule.sub_mem _ hs hu') (by rw [map_sub,ds,du,sub_zero]) dp
  rwa [map_sub,← sub_eq_zero.mp e,← eq,← map_sub]

theorem generator (l : Loop A B p q) :
    ∃ z ∈ region R (A ∪ B)ᶜ 2, bd R Space3 1 z = 0 ∧ Links A B p q z 1 := by
  obtain ⟨s,hs,ds,ep,eq⟩ := separator (R := R) (isCompact_singleton (x := p))
    (isCompact_singleton (x := q)) (disjoint_singleton.mpr l.ne) (mem_singleton p) (mem_singleton q)
  rw [singleton_union,← l.meet] at hs
  obtain ⟨a,ha,b,hb,d,h⟩ := cut (PathArc.compact l.left).isClosed (PathArc.compact l.right).isClosed hs ds
  rw [l.meet] at h
  have g := degBd (mem_insert p {q}) h
  have j := degBd (show q ∈ ({p,q} : Set Space3) by simp) h
  rw [map_sub,ep,sub_eq_zero] at g
  rw [map_sub,eq,sub_eq_zero] at j
  refine ⟨bd R Space3 2 a,?_,bdd _ _,a,ha,b,hb,rfl,d.symm,by rw [← g,← j,sub_zero]⟩
  rw [compl_union,reg_inter]
  exact ⟨(within R Aᶜ).cl _ _ ha,by rw [d]; exact (within R Bᶜ).cl _ _ hb⟩

theorem certificate (l : Loop A B p q) :
    (∀ z ∈ region R (A ∪ B)ᶜ 2, bd R Space3 1 z = 0 → Flat z →
      (∃! n, Links A B p q z n) ∧ (Links A B p q z 0 ↔ FlatFills (A ∪ B)ᶜ z)) ∧
    ∃ w ∈ region R (A ∪ B)ᶜ 2, Flat w ∧ bd R Space3 1 w = 0 ∧ Links A B p q w 1 := by
  have ho := ((PathArc.compact l.left).union (PathArc.compact l.right)).isClosed.isOpen_compl
  constructor
  · intro z hz hc hf
    obtain ⟨n,hn⟩ := existsLink l hz hc
    refine ⟨⟨n,hn,fun _ h => unique l h hn⟩,fun h => affine ho hf (fill l h),?_⟩
    rintro ⟨c,hu,_,e⟩
    exact zeroLink ⟨c,hu,e⟩
  obtain ⟨z,hz,hc,h⟩ := generator (R := R) l
  obtain ⟨w,hw,hf,dc,he⟩ := FlatCycle.replace ho hz hc
  refine ⟨w,hw,hf,dc,?_⟩
  simpa using h.sub (zeroLink (p := p) (q := q) he)

end
end Arche.Lessons.Astra.ClaimsHomology1.Curve
