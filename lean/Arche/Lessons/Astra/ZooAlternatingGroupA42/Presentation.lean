import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Triangle
import Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups
import Arche.Lessons.CertFour.PermSmall.KleinFour

namespace Arche.Lessons.Astra.ZooAlternatingGroupA42.Presentation
open Arche.Drills.Claims.AlternatingFour
open Arche.Lessons.CertFour.PermSmall.Shared (VA card_VA d1 d2 d3 mem_VA mem_V)
open Arche.Lessons.CertFour.PermSmall.KleinFour (four type_iff)
open Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups (sizes mv)
open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Triangle
open Subgroup

lemma three {s : A4} (h : s.val.IsThreeCycle) : orderOf s = 3 :=
  orderOf_eq_prime (Subtype.ext ((three_cycle_iff _).mp h).1)
    fun e => ((three_cycle_iff _).mp h).2 (congrArg Subtype.val e)

lemma large (H : Subgroup A4) (s : A4) (hs : s ∈ H) (t : s.val.IsThreeCycle)
    (more : 3 < Nat.card H) : H = ⊤ := by
  have hd := H.orderOf_dvd_natCard hs
  rw [three t] at hd
  apply Subgroup.eq_top_of_card_eq
  rw [card_a4]
  have := sizes H
  omega

lemma mixed (H : Subgroup A4) (s t : A4) (hs : s ∈ H) (ht : t ∈ H)
    (ts : s.val.IsThreeCycle) (tt : t.val.cycleType = {2,2}) : H = ⊤ := by
  have o : orderOf t = 2 := by
    rw [order_two_iff]
    rw [type_iff] at tt
    rcases tt with e|e|e <;> constructor
    all_goals first
      | apply Subtype.ext; rw [Subgroup.coe_pow,e]; decide +kernel
      | intro eq; rw [eq] at e; exact absurd e (by decide +kernel)
  have d := H.orderOf_dvd_natCard ht
  have d' := H.orderOf_dvd_natCard hs
  rw [o] at d
  rw [three ts] at d'
  have := sizes H
  exact large H s hs ts (by omega)

lemma two (H : Subgroup A4) (s t : A4) (hs : s ∈ H) (ht : t ∈ H)
    (ts : s.val.IsThreeCycle) (tt : t.val.IsThreeCycle) (ne : t ≠ s) (ni : t ≠ s⁻¹) :
    H = ⊤ := by
  have lt : zpowers s < H := by
    refine lt_of_le_not_ge (zpowers_le.mpr hs) fun le => ?_
    have h := mem_zpowers_iff_mem_range_orderOf.mp (le ht)
    rw [three ts] at h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hi
    interval_cases i
    · simp at tt
      exact ((three_cycle_iff _).mp tt).2 rfl
    · exact ne (pow_one _)
    · exact ni (inv_eq_of_mul_eq_one_left (show s^2 * s = 1 by
        rw [← pow_succ, show 2+1 = (3:ℕ) by rfl, ← three ts, pow_orderOf_eq_one])).symm
  have sz := Subgroup.card_lt_of_lt lt
  rw [Nat.card_zpowers,three ts] at sz
  exact large H s hs ts sz

lemma gen :
    (∀ H : Subgroup A4, ∀ s t : A4, s ∈ H → t ∈ H → s.val.IsThreeCycle →
      t.val.cycleType = {2,2} → H = ⊤) ∧
    (∀ s t : A4, s.val.IsThreeCycle → t.val.IsThreeCycle → t ≠ s → t ≠ s⁻¹ →
      closure ({s,t} : Set A4) = ⊤) ∧
    Nat.card {s : A4 // s.val.IsThreeCycle} = 8 ∧
    closure {s : A4 | s.val.IsThreeCycle} = ⊤ ∧
    (∀ S : Set A4, S ⊆ VA → closure S ≠ ⊤) := by
  refine ⟨mixed, fun s t => two _ s t (subset_closure (by simp)) (subset_closure (by simp)),
    three_cycles.1, ?_, ?_⟩
  · have hc : c.val.IsThreeCycle := (three_cycle_iff _).mpr (by decide +kernel)
    have hcd : (c*d).val.IsThreeCycle := (three_cycle_iff _).mpr (by decide +kernel)
    exact two _ c (c*d) (subset_closure hc) (subset_closure hcd) hc hcd
      (by decide +kernel) (by decide +kernel)
  · intro S h e
    have le : closure S ≤ VA := by rw [closure_le]; exact h
    rw [e,top_le_iff] at le
    have := card_VA
    rw [le,card_top,card_a4] at this
    contradiction

abbrev G := T 3 2 3
noncomputable section
abbrev X : G := a 3 2 3
abbrev Y : G := b 3 2 3
def v : G := X * Y * X⁻¹
def w : G := X⁻¹ * Y * X

lemma xy (H : Subgroup G) (hx : X ∈ H) (hy : Y ∈ H) : H = ⊤ := by
  apply top_le_iff.mp
  rw [← PresentedGroup.closure_range_of (rels 3 2 3),closure_le]
  rintro _ ⟨i,rfl⟩
  cases i
  · exact hx
  · exact hy

lemma squares : Y*Y = 1 ∧ v*v = 1 ∧ w*w = 1 ∧ Y*v = w := by
  obtain ⟨p,q,r⟩ := rules 3 2 3
  have h : Y*Y = 1 := (sq Y).symm.trans q
  have x2 : X*X = X⁻¹ := (inv_eq_of_mul_eq_one_left (show X*X*X = 1 by
    rw [← sq,← pow_succ]; exact p)).symm
  have middle : Y*X*Y = X⁻¹*Y*X⁻¹ := by
    have m : X*Y*(X*Y) = (X*Y)⁻¹ := (inv_eq_of_mul_eq_one_left (show
        X*Y*(X*Y)*(X*Y) = 1 by rw [← sq,← pow_succ]; exact r)).symm
    rw [mul_inv_rev,inv_eq_of_mul_eq_one_left h] at m
    calc
      _ = X⁻¹ * (X*Y*(X*Y)) := by group
      _ = _ := by rw [m,mul_assoc]
  refine ⟨h,?_,?_,?_⟩
  · calc v*v = X*(Y*Y)*X⁻¹ := by unfold v; group
         _ = 1 := by rw [h]; group
  · calc w*w = X⁻¹*(Y*Y)*X := by unfold w; group
         _ = 1 := by rw [h]; group
  · have ix : X⁻¹ * X⁻¹ = X := by rw [← mul_inv_rev,x2,inv_inv]
    unfold v w
    rw [← mul_assoc,← mul_assoc,middle,mul_assoc,ix]

def W : Subgroup G := four squares.1 squares.2.1 squares.2.2.1 squares.2.2.2

lemma Wset : (W : Set G) = {1,Y,v,w} := rfl

lemma norm : W.Normal := by
  have x2 : X*X = X⁻¹ := (inv_eq_of_mul_eq_one_left (show X*X*X = 1 by
    rw [← sq,← pow_succ]; exact (rules 3 2 3).1)).symm
  have cv : MulAut.conj X v = w := by
    rw [MulAut.conj_apply]
    calc X*v*X⁻¹ = X*X*Y*(X*X)⁻¹ := by unfold v; group
         _ = w := by rw [x2,inv_inv]; rfl
  have cw : MulAut.conj X w = Y := by rw [MulAut.conj_apply]; unfold w; group
  apply normalizer_eq_top_iff.mp
  refine xy _ (mem_normalizer_iff_conj_image_eq.mpr ?_) (le_normalizer (show Y ∈ W from Or.inr (Or.inl rfl)))
  rw [Wset,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
      map_one,cv,cw,show MulAut.conj X Y = v from rfl]
  ext
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

lemma bound : Finite G ∧ Nat.card G ≤ 12 := by
  have hn := norm
  let f : Fin 4 → W := ![1,⟨Y,Or.inr (Or.inl rfl)⟩,⟨v,Or.inr (Or.inr (Or.inl rfl))⟩,
    ⟨w,Or.inr (Or.inr (Or.inr rfl))⟩]
  have fs : Function.Surjective f := by
    rintro ⟨g,hg⟩
    change g ∈ (W : Set G) at hg
    rw [Wset] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have fw := Finite.of_surjective _ fs
  have wc := Nat.card_le_card_of_surjective f fs
  rw [Nat.card_fin] at wc
  have dvd := orderOf_dvd_of_pow_eq_one (show X ^ 3 = 1 from (rules 3 2 3).1)
  rw [← Nat.card_zpowers] at dvd
  have fc := Nat.finite_of_card_ne_zero (Nat.pos_of_dvd_of_pos dvd (by decide)).ne'
  have top : W ⊔ zpowers X = ⊤ :=
    xy _ ((show zpowers X ≤ W ⊔ zpowers X from le_sup_right) (mem_zpowers X)) ((show W ≤ W ⊔ zpowers X from le_sup_left) (show Y ∈ W from Or.inr (Or.inl rfl)))
  let m : W × zpowers X → G := fun z => z.1.val * z.2.val
  have sur : Function.Surjective m := by
    intro g
    have h : g ∈ W ⊔ zpowers X := top.symm ▸ mem_top g
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup_of_normal_left.mp h
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),e⟩
  have sz := Nat.card_le_card_of_surjective _ sur
  rw [Nat.card_prod] at sz
  exact ⟨Finite.of_surjective _ sur,sz.trans (Nat.mul_le_mul wc (Nat.le_of_dvd (by decide) dvd))⟩

theorem present :
    (c*d).val = [0,2,3].formPerm ∧ c^3 = 1 ∧ d^2 = 1 ∧ (c*d)^3 = 1 ∧
    W.Normal ∧ ∃ e : G ≃* A4, e X = c ∧ e Y = d ∧ (e v).val = d3 ∧ (e w).val = d2 ∧
      W.map e.toMonoidHom = VA := by
  have p : c^3 = 1 := by decide +kernel
  have q : d^2 = 1 := by decide +kernel
  have r : (c*d)^3 = 1 := by decide +kernel
  obtain ⟨f,fx,fy⟩ := send c d p q r
  have sur : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    exact mixed _ c d ⟨X,fx⟩ ⟨Y,fy⟩ ((three_cycle_iff _).mpr (by decide +kernel))
      ((type_iff _).mpr (Or.inl rfl))
  obtain ⟨fg,hg⟩ := bound
  have le := Nat.card_le_card_of_surjective f sur
  let e := MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨sur,le_antisymm (hg.trans_eq card_a4.symm) le⟩)
  have ev : e v = c*d*c⁻¹ := by change f (X*Y*X⁻¹) = _; rw [map_mul,map_mul,map_inv,fx,fy]
  have ew : e w = c⁻¹*d*c := by change f (X⁻¹*Y*X) = _; rw [map_mul,map_mul,map_inv,fx,fy]
  refine ⟨by decide +kernel,p,q,r,norm,e,fx,fy,ev ▸ ?_,ew ▸ ?_,?_⟩
  · decide +kernel
  · decide +kernel
  · apply SetLike.coe_injective
    rw [Subgroup.coe_map,Wset,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,
      Set.image_singleton,map_one]
    change ({1,e Y,e v,e w} : Set A4) = _
    rw [ev,ew,show e Y = d from fy]
    ext g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,SetLike.mem_coe,mv]
    revert g
    decide +kernel

theorem exceptions (s t : A4) (hs : s.val.IsThreeCycle) (ht : t.val.IsThreeCycle) :
    closure ({s,t} : Set A4) = ⊤ ↔ t ≠ s ∧ t ≠ s⁻¹ := by
  refine ⟨fun h => ?_,fun e => gen.2.1 s t hs ht e.1 e.2⟩
  have notMem : t ∉ zpowers s := by
    intro mem
    have le : closure ({s,t} : Set A4) ≤ zpowers s := by
      rw [closure_le]
      rintro _ (rfl|rfl)
      · exact mem_zpowers _
      · exact mem
    rw [h,top_le_iff] at le
    have sz := Nat.card_zpowers s
    rw [le,card_top,card_a4,three hs] at sz
    contradiction
  exact ⟨fun e => notMem (e.symm ▸ mem_zpowers s),
    fun e => notMem (e.symm ▸ (zpowers s).inv_mem (mem_zpowers s))⟩

theorem certificate : (type_of% gen) ∧ (type_of% exceptions) ∧ (type_of% present) :=
  ⟨gen,exceptions,present⟩

end
end Arche.Lessons.Astra.ZooAlternatingGroupA42.Presentation
