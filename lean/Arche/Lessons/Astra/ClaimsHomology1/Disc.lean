import Arche.Lessons.Astra.ClaimsHomology1.Arc
import Arche.Lessons.Astra.ClaimsHomology1.Degree

namespace Arche.Lessons.Astra.ClaimsHomology1.Disc

open Arche.Lessons.Singular
open Chains Pairs Arche.Lessons.Singular.Small
open Arche.Lessons.Astra.ClaimsHomology1.Shared
open Set unitInterval

noncomputable section
variable {R : Type} [CommRing R]

/-- Fill outside arbitrarily thin strips, joining across one fibre at a time. -/
private theorem strips {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : C(I × K, Space3)) (hi : Function.Injective f) {k : ℕ} {z : Chain R Space3 k}
    (localFill : ∀ t : I, Fills (range (fun y => f (t,y)))ᶜ z)
    (join : ∀ A B : Set Space3, IsCompact A → IsCompact B → ∀ t : I,
      A ∩ B = range (fun y => f (t,y)) →
      Fills Aᶜ z → Fills Bᶜ z → Fills (A ∪ B)ᶜ z) : Fills (range f)ᶜ z := by
  choose a ha da using localFill
  let U (t : I) := (Prod.fst '' (f ⁻¹' (Arc.carrier (a t))))ᶜ
  have opened (t : I) : IsOpen (U t) :=
    (((Arc.compact_carrier _).isClosed.preimage f.continuous).isCompact.image
      continuous_fst).isClosed.isOpen_compl
  have covers : univ ⊆ ⋃ t, U t := by
    intro t _
    refine mem_iUnion.mpr ⟨t, ?_⟩
    rintro ⟨⟨s,y⟩,h,e⟩
    change s = t at e
    subst s
    exact Arc.carrier_le.mp (ha t) h ⟨y,rfl⟩
  have fibre (t : I) : f '' ({t} ×ˢ (univ : Set K)) = range (fun y => f (t,y)) := by
    ext x
    constructor
    · rintro ⟨⟨s,y⟩,⟨hs,_⟩,rfl⟩
      change s = t at hs
      subst s
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨(t,y), ⟨rfl,trivial⟩,rfl⟩
  obtain ⟨s,s0,mono,⟨m,hm⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := U) opened covers
  have step (i : ℕ) : Fills (f '' (Icc 0 (s i) ×ˢ (univ : Set K)))ᶜ z := by
    induction i with
    | zero => rw [s0,Icc_self,fibre]; exact ⟨_,ha 0,da 0⟩
    | succ i ih =>
      have h : s i ≤ s (i+1) := mono (Nat.le_succ _)
      rw [← Icc_union_Icc_eq_Icc (show (0:I) ≤ s i from bot_le) h, union_prod, image_union]
      refine join _ _ ((isCompact_Icc.prod isCompact_univ).image f.continuous)
        ((isCompact_Icc.prod isCompact_univ).image f.continuous) (s i) ?_ ih ?_
      · have eq : Icc 0 (s i) ∩ Icc (s i) (s (i+1)) = {s i} := by
          ext x
          exact ⟨fun h => le_antisymm h.1.2 h.2.1,by rintro rfl; exact ⟨⟨bot_le,le_rfl⟩,le_rfl,h⟩⟩
        rw [← image_inter hi, prod_inter_prod, eq, inter_self, fibre]
      · obtain ⟨t,ht⟩ := small i
        refine ⟨a t, Arc.carrier_le.mpr ?_, da t⟩
        rintro _ hx ⟨x,hx',rfl⟩
        exact ht hx'.1 ⟨x,hx,rfl⟩
  have e : Icc (0:I) 1 = univ := eq_univ_of_forall fun _ => ⟨bot_le,le_top⟩
  simpa only [hm m le_rfl,e,univ_prod_univ,image_univ] using step m

/-- A 3-cycle in punctured three-space bounds, since the retract is a 2-sphere. -/
private lemma high (p : Space3) {z : Chain R Space3 4} (hz : z ∈ region R {p}ᶜ 4)
    (hc : bd R Space3 3 z = 0) : Fills {p}ᶜ z := by
  let U := ({p}ᶜ : Set Space3)
  let T := ({0}ᶜ : Set Space3)
  let shift : U ≃ₜ T := {
    toFun := fun x => ⟨x.val - p, sub_ne_zero.mpr x.property⟩
    invFun := fun x => ⟨x.val + p, fun h => x.property (add_right_cancel
      ((show x.val + p = p from h).trans (zero_add p).symm))⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hs : Subsingleton (HRed R (Excision.Sph 3) 4) :=
    (Excision.sphere 3).2 4 (by decide)
  have ho : Subsingleton (HRed R T 4) :=
    (Homotopy.partB_red (R := R) (Excision.radial 3) 4).1.subsingleton
  have hp : Subsingleton (HRed R U 4) :=
    (Homotopy.partB_red (R := R) shift.toHomotopyEquiv 4).1.subsingleton
  have sub : Subsingleton (H (within R U) (Pairs.none _) 4) :=
    (sub_bij_red (R := R) U 4).2.subsingleton
  have cycle : z ∈ Z (within R U) (Pairs.none _) 4 := ⟨hz,mem_none.mpr hc⟩
  have zero : cls cycle = 0 := Subsingleton.elim _ _
  obtain ⟨a,ha,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp zero)
  rw [mem_none.mp hq, add_zero] at e
  exact ⟨a,ha,e⟩

/-- The degree at one endpoint tests whether a skin fills off the whole arc. -/
theorem skin (f : C(I,Space3)) (hi : Function.Injective f) {z : Chain R Space3 3}
    (hz : z ∈ region R (range f)ᶜ 3) (hc : bd R Space3 2 z = 0)
    (h : Fills {f 0}ᶜ z) : Fills (range f)ᶜ z := by
  have avoid (t : I) : z ∈ region R {f t}ᶜ 3 :=
    within_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_range_self t))) _ hz
  have each (t : I) : Fills {f t}ᶜ z := by
    let γ : C(I,I) := ⟨fun u => u * t, by fun_prop⟩
    let g : C(I,Space3) := f.comp γ
    have hg : z ∈ region R (range g)ᶜ 3 := within_mono (compl_subset_compl.mpr
      (show range g ⊆ range f by rintro _ ⟨u,rfl⟩; exact ⟨γ u,rfl⟩)) _ hz
    have e := Degree.along g hg hc
    rw [show g 0 = f 0 from congrArg f (zero_mul t), show g 1 = f t from congrArg f (one_mul t)] at e
    exact (Degree.deg_zero _ (avoid t) hc).mp
      (e.symm.trans ((Degree.deg_zero _ (avoid 0) hc).mpr h))
  let G : C(I × Unit,Space3) := ⟨fun x => f x.1, by fun_prop⟩
  have inj : Function.Injective G := fun _ _ e => Prod.ext (hi e) (Subsingleton.elim _ _)
  have eg : range G = range f := by
    ext x
    exact ⟨by rintro ⟨u,rfl⟩; exact ⟨u.1,rfl⟩,by rintro ⟨u,rfl⟩; exact ⟨(u,()),rfl⟩⟩
  have fibre (t : I) : range (fun y => G (t,y)) = {f t} := by
    change range (fun _ : Unit => f t) = {f t}
    exact Set.range_const
  rw [← eg]
  refine strips G inj (fun t => by rw [fibre]; exact each t) ?_
  rintro A B ha hb t e ⟨a,ha',da⟩ ⟨b,hb',db⟩
  rw [fibre] at e
  rw [compl_union]
  apply glue ha.isClosed.isOpen_compl hb.isClosed.isOpen_compl ha' hb' da
  rw [← compl_inter, e]
  apply high
  · rw [← e]
    exact Submodule.sub_mem _ (within_mono (compl_subset_compl.mpr inter_subset_left) _ ha')
      (within_mono (compl_subset_compl.mpr inter_subset_right) _ hb')
  · rw [map_sub,da,db,sub_self]

theorem joinArc {A B : Set Space3} (ha : IsCompact A) (hb : IsCompact B)
    (f : C(I,Space3)) (hi : Function.Injective f) (e : A ∩ B = range f)
    {z : Chain R Space3 2} (fa : Fills Aᶜ z) (fb : Fills Bᶜ z) : Fills (A ∪ B)ᶜ z := by
  obtain ⟨a,ha',da⟩ := fa
  obtain ⟨b,hb',db⟩ := fb
  have h : a-b ∈ region R (range f)ᶜ 3 := by
    rw [← e]
    exact Submodule.sub_mem _ (within_mono (compl_subset_compl.mpr inter_subset_left) _ ha')
      (within_mono (compl_subset_compl.mpr inter_subset_right) _ hb')
  have hp : a-b ∈ region R {f 0}ᶜ 3 :=
    within_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_range_self 0))) _ h
  obtain ⟨w,hw,dw,hf⟩ := Point.move (f 0) hb.isBounded hp (by rw [map_sub,da,db,sub_self])
  rw [compl_union]
  apply glue ha.isClosed.isOpen_compl hb.isClosed.isOpen_compl ha'
    (Submodule.add_mem (region R Bᶜ 3) hb' hw) da
  rw [← compl_inter,e,← sub_sub]
  have sub : range f ⊆ B := by rw [← e]; exact inter_subset_right
  exact skin f hi (Submodule.sub_mem _ h (within_mono (compl_subset_compl.mpr sub) _ hw))
    (by rw [map_sub,map_sub,da,db,dw,sub_self,sub_zero]) hf

theorem outside (f : C(I × I,Space3)) (hi : Function.Injective f)
    {z : Chain R Space3 2} (hz : z ∈ region R (range f)ᶜ 2)
    (hc : bd R Space3 1 z = 0) : Fills (range f)ᶜ z := by
  let arc (t : I) : C(I,Space3) := ⟨fun y => f (t,y), by fun_prop⟩
  have inject (t : I) : Function.Injective (arc t) := fun _ _ e => congrArg Prod.snd (hi e)
  refine strips f hi (fun t => Arc.outside (arc t) (inject t) ?_ hc)
    (fun _ _ ha hb t e => joinArc ha hb (arc t) (inject t) e)
  have sub : range (arc t) ⊆ range f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(t,x),rfl⟩
  exact within_mono (compl_subset_compl.mpr sub) _ hz

end
end Arche.Lessons.Astra.ClaimsHomology1.Disc
