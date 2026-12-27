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
        rw [← pow_succ, ← three ts, pow_orderOf_eq_one])).symm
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
    have le := closure_le.mpr h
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
