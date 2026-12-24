import Mathlib
import Arche.Lessons.Undecidable.Listable

namespace Arche.Lessons.Undecidable.SimpleSet

open Universal Listable Nat.Partrec.Code Denumerable Primrec

def trial (e i : ℕ) :=
  if 2*e < i.unpair.1 then
    (evaln i.unpair.2 (ofNat Nat.Partrec.Code e) i.unpair.1).map (fun _ => i.unpair.1)
  else none

def pick (e : ℕ) := Nat.rfindOpt (trial e)
def S : Set ℕ := {y | ∃ e, y ∈ pick e}

lemma search : Partrec pick := by
  apply Partrec.rfindOpt (f := trial)
  have x := fst.comp (unpair.comp (snd (α := ℕ) (β := ℕ)))
  have t := snd.comp (unpair.comp (snd (α := ℕ) (β := ℕ)))
  have v := primrec_evaln.comp ((t.pair ((Primrec.ofNat _).comp fst)).pair x)
  exact (Primrec.ite (nat_lt.comp (nat_mul.comp (const 2) fst) x)
    (v.option_map (g := fun p _ => p.2.unpair.1) (x.comp fst).to₂) (const none)).to_comp

lemma listed : REPred (· ∈ S) := by
  obtain ⟨c,hc⟩ := indexOfPart search
  let R (p : ℕ × ℕ) := evaln p.2.unpair.2 (ofNat Nat.Partrec.Code c) p.2.unpair.1 = some p.1
  have r : PrimrecPred R := Primrec.eq.comp
    (primrec_evaln.comp (((snd.comp (unpair.comp snd)).pair (const (ofNat _ c))).pair
      (fst.comp (unpair.comp snd)))) (Primrec.option_some.comp fst)
  refine reIff.mp (listProjection ⟨R,⟨_,r.decide.to_comp⟩,fun y => ?_⟩)
  change (∃ e, y ∈ pick e) ↔ _
  rw [← hc]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨t,ht⟩ := evaln_complete.mp he
    exact ⟨Nat.pair e t,by simpa [R] using ht⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.unpair.1,evaln_sound hi⟩

lemma spec {e y : ℕ} (h : y ∈ pick e) : 2*e < y ∧ (φ e y).Dom := by
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec h
  unfold trial at hi
  split at hi
  · cases hv : evaln i.unpair.2 (ofNat Nat.Partrec.Code e) i.unpair.1 with
    | none => simp [hv] at hi
    | some v =>
      simp [hv] at hi
      subst y
      exact ⟨by assumption,Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩⟩
  · simp at hi

def Meets (A : Set ℕ) := ∀ W : Set ℕ, REPred (· ∈ W) → W.Infinite → ∃ y ∈ W, y ∈ A

lemma meets : Meets S := by
  intro W hw inf
  obtain ⟨g,hg,H⟩ := searchDomain (reIff.mpr hw)
  obtain ⟨e,rfl⟩ := indexOfPart hg
  obtain ⟨x,hx,large⟩ := inf.exists_gt (2*e)
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp ((H x).mp hx)
  obtain ⟨t,ht⟩ := evaln_complete.mp hv
  have d : (pick e).Dom := Nat.rfindOpt_dom.mpr
    ⟨Nat.pair x t,x,by simp [trial,large,show evaln t (ofNat _ e) x = some v from ht]⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp d
  exact ⟨y,(H y).mpr (spec hy).2,e,hy⟩

lemma infinite : Sᶜ.Infinite := by
  classical
  let out (e : ℕ) := if h : (pick e).Dom then (pick e).get h else 0
  intro fin
  let n := fin.toFinset.card
  have sub : Finset.range (2*n+1) ⊆ (Finset.range n).image out ∪ fin.toFinset := by
    intro y hy
    by_cases h : y ∈ S
    · obtain ⟨e,he⟩ := h
      have lt := (spec he).1
      have := Finset.mem_range.mp hy
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_range.mpr (by omega),?_⟩)
      obtain ⟨d,rfl⟩ := he
      simp [out,d]
    exact Finset.mem_union_right _ (fin.mem_toFinset.mpr h)
  have bound := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))
  simp only [Finset.card_range] at bound
  change 2*n+1 ≤ n+n at bound
  omega

lemma undecidable (A : Set ℕ) (inf : Aᶜ.Infinite) (hit : Meets A) :
    ¬ ComputablePred (· ∈ A) := by
  intro dec
  obtain ⟨y,hy,h⟩ := hit Aᶜ (reIff.mp (both.mp dec).2) inf
  exact hy h

/-- logic.diagonal.simple-set.proof. First successful pair, intersection, counting and complement. -/
theorem certificate : ∃ A : Set ℕ, REPred (· ∈ A) ∧ Aᶜ.Infinite ∧ Meets A ∧
    ¬ ComputablePred (· ∈ A) :=
  ⟨S,listed,infinite,meets,undecidable S infinite meets⟩

end Arche.Lessons.Undecidable.SimpleSet
