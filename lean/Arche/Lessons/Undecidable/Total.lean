import Mathlib
import Arche.Lessons.Undecidable.Universal
import Arche.Lessons.Undecidable.Halting
import Arche.Lessons.Undecidable.Listable
namespace Arche.Lessons.Undecidable.Total
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Universal Halting Listable

def T (e : ℕ) := ∀ n, (φ e n).Dom

theorem positive : ¬ Listed T := by
  rintro (empty | ⟨g,hg,H⟩)
  · obtain ⟨e,he⟩ := indexOfPart (Computable.id (α := ℕ)).partrec
    exact empty e (fun n => by rw [he]; trivial)
  have hd : ∀ n, (φ (g n) n).Dom := fun n => (H _).mpr ⟨n,rfl⟩ n
  let h (n : ℕ) := Nat.succ ((φ (g n) n).get (hd n))
  have ch : Computable h := by
    refine ((universal.comp hg Computable.id).map
      (Computable.succ.comp snd).to₂).of_eq_tot ?_
    intro n
    exact ⟨hd n,rfl⟩
  obtain ⟨e,he⟩ := indexOfPart ch.partrec
  obtain ⟨n,hn⟩ := (H e).mp (fun x => by rw [he]; trivial)
  have hm : h n ∈ φ (g n) n := by rw [hn,he]; exact Part.mem_some _
  exact Nat.succ_ne_self _ (Part.mem_unique hm (show (φ (g n) n).get (hd n) ∈ φ (g n) n
    from ⟨hd n,rfl⟩))

theorem negative : ¬ Listed (fun e => ¬ T e) := by
  obtain ⟨s,hs,H⟩ := specializeInput (g := fun x _ => φ x x) (universal.comp fst fst)
  have eq : ∀ x, T (s x) ↔ K x := by
    intro x
    simp [T,K,H]
  intro h
  obtain ⟨g,hg,G⟩ := searchDomain h
  apply haltListed.2
  exact domainIff.mpr ⟨_,hg.comp hs,fun x => (not_congr (eq x)).symm.trans (G (s x))⟩

/-- x.logic.diagonal.total.solution. Diagonal successor and precomposition with s. -/
theorem neither : ¬ Listed T ∧ ¬ Listed (fun e => ¬ T e) := ⟨positive,negative⟩

end Arche.Lessons.Undecidable.Total
