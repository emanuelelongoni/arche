import Arche.Lessons.Undecidable.Listable

namespace Arche.Lessons.Astra.LogicProceduresComputation3.Questions

open Arche.Lessons.Undecidable Universal Halting Listable
open Computable

def within (e : ℕ) := 0 < clock ((e,0),100)
def atZero (e : ℕ) := (φ e 0).Dom
def small (e : ℕ) := ∀ x y, y ∈ φ e x → y ≤ 100
def finiteDomain (e : ℕ) := {x | (φ e x).Dom}.Finite

private lemma transfer {P : ℕ → Prop} {s : ℕ → ℕ} (hs : Computable s)
    (h : ∀ x, ¬ K x ↔ P (s x)) : ¬ Listed P := by
  intro l
  obtain ⟨g, hg, H⟩ := searchDomain l
  exact haltListed.2 (domainIff.mpr ⟨_, hg.comp hs, fun x => (h x).trans (H (s x))⟩)

/-- Search input and clock bound together for an output above 100. -/
private lemma large : Listed (fun e => ¬ small e) := by
  let R (p : ℕ × ℕ) := 101 < clock ((p.1, p.2.unpair.1), p.2.unpair.2)
  have hc : Computable (fun p : ℕ × ℕ => clock ((p.1, p.2.unpair.1), p.2.unpair.2)) :=
    timed.1.to_comp.comp ((fst.pair (fst.comp (unpair.comp snd))).pair
      (snd.comp (unpair.comp snd)))
  have hr : ComputablePred R :=
    (Primrec.nat_lt.decide.to_comp.comp (Computable.const 101) hc).computablePred
  refine listProjection ⟨R, hr, fun e => ?_⟩
  unfold small
  push Not
  constructor
  · rintro ⟨x, y, h, hy⟩
    obtain ⟨t, ht⟩ := timed.2.1 e x y h
    exact ⟨Nat.pair x t, by simp [R, ht t le_rfl]; omega⟩
  · rintro ⟨n, hn⟩
    change 101 < clock ((e, n.unpair.1), n.unpair.2) at hn
    obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (show clock ((e, n.unpair.1), n.unpair.2) ≠ 0 by omega)
    exact ⟨_, y, timed.2.2.2.1 e _ _ y hy, by omega⟩

private lemma noSmall : ¬ Listed small := by
  obtain ⟨r, hr, hr'⟩ := specializeInput
    (g := fun x _ => (φ x x).map (fun _ => 101))
    ((universal.comp fst fst).map (Computable.const 101).to₂)
  apply transfer hr
  intro x
  constructor
  · intro hn a b hb
    rw [hr', Part.mem_map_iff] at hb
    obtain ⟨_, hy, _⟩ := hb
    exact (hn hy.fst).elim
  · intro h hk
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hk
    have := h 0 101 (by rw [hr']; exact Part.mem_map (fun _ => 101) hy)
    omega

/-- A program accepting precisely those clock bounds before diagonal halting. -/
private lemma noInfinite : ¬ Listed (fun e => ¬ finiteDomain e) := by
  let g (x y : ℕ) : Part ℕ := cond (decide (clock ((x,x),y) = 0)) (Part.some 0) Part.none
  have hg : Partrec₂ g := Partrec.cond
    (Primrec.eq.decide.to_comp.comp (timed.1.to_comp.comp ((fst.pair fst).pair snd))
      (Computable.const 0)) (Computable.const 0).partrec Partrec.none
  obtain ⟨q, hq, H⟩ := specializeInput hg
  have dom (x y : ℕ) : (φ (q x) y).Dom ↔ clock ((x,x),y) = 0 := by
    rw [H]
    by_cases h : clock ((x,x),y) = 0 <;> simp [g, h]
  apply transfer hq
  intro x
  apply not_congr
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨k, hk⟩ := timed.2.1 x x y hy
    refine (Set.finite_Iio k).subset fun t ht => ?_
    have h := (dom x t).mp ht
    exact lt_of_not_ge fun ge => by rw [hk t ge] at h; contradiction
  · intro h
    by_contra hn
    apply Set.infinite_univ (α := ℕ)
    exact h.subset fun t _ => (dom x t).mpr (timed.2.2.1 x x hn t)

/-- x.logic.procedures.four-questions.solution: the bounded test and the three classifications. -/
theorem certificate :
    ComputablePred within ∧
    (¬ ComputablePred atZero ∧ Listed atZero ∧ ¬ Listed (fun e => ¬ atZero e)) ∧
    (¬ ComputablePred small ∧ ¬ Listed small ∧ Listed (fun e => ¬ small e)) ∧
    (¬ ComputablePred finiteDomain ∧ ¬ Listed finiteDomain ∧ ¬ Listed (fun e => ¬ finiteDomain e)) := by
  obtain ⟨s, hs, H⟩ := specializeInput (g := fun x _ => φ x x) (universal.comp fst fst)
  have nz : ¬ Listed (fun e => ¬ atZero e) := transfer hs fun x => by simp [atZero, K, H]
  have nf : ¬ Listed finiteDomain := by
    apply transfer hs
    intro x
    by_cases h : (φ x x).Dom <;> simp [finiteDomain, K, H, h, Set.infinite_univ]
  refine ⟨?_, ⟨fun h => nz (both.mp h).2, ?_, nz⟩,
    ⟨fun h => noSmall (both.mp h).1, noSmall, large⟩,
    ⟨fun h => nf (both.mp h).1, nf, noInfinite⟩⟩
  · exact (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (timed.1.to_comp.comp ((Computable.id.pair (Computable.const 0)).pair
        (Computable.const 100)))).computablePred
  · exact reIff.mpr (universal.comp Computable.id (Computable.const 0)).dom_re

end Arche.Lessons.Astra.LogicProceduresComputation3.Questions
