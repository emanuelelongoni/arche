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
    | zero => rw [s0,Icc_self,fibre]; exact localFill 0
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
