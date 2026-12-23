import Mathlib
import Arche.Lessons.Undecidable.Universal
import Arche.Lessons.Undecidable.Halting
import Arche.Lessons.Undecidable.Recursion
namespace Arche.Lessons.Undecidable.Rice
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Universal Halting Recursion

def Invariant (S : Set ℕ) := ∀ i j, φ i = φ j → i ∈ S → j ∈ S

variable {S : Set ℕ}

-- Normalize before choosing the program to run after the wait.
theorem normalize (h : ComputablePred (· ∈ S)) (H : Invariant S)
    (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∉ S) :
    ∃ P : Set ℕ, ComputablePred (· ∈ P) ∧ Invariant P ∧
      (∀ i, φ i = (fun _ => Part.none) → i ∉ P) ∧ P.Nonempty := by
  by_cases hn : ∃ i ∈ S, φ i = (fun _ => Part.none)
  · obtain ⟨i,hi,he⟩ := hn
    refine ⟨Sᶜ,h.not,?_,?_,b,hb⟩
    · exact fun j k eq hj hk => hj (H k j eq.symm hk)
    · exact fun j eq hj => hj (H i j (he.trans eq.symm) hi)
  · exact ⟨S,h,H,fun i eq hi => hn ⟨i,hi,eq⟩,a,ha⟩

/-- logic.diagonal.rice.proof-by-reduction. Reduce diagonal halting after normalization. -/
theorem reduction (h : ComputablePred (· ∈ S)) (H : Invariant S) :
    S = ∅ ∨ S = Set.univ := by
  by_contra! hne
  obtain ⟨i,hi⟩ := hne.1
  obtain ⟨j,hj⟩ := not_forall.mp (mt Set.eq_univ_of_forall hne.2)
  obtain ⟨P,⟨d,hp⟩,E,N,a,ha⟩ := normalize h H i hi j hj
  let g (x y : ℕ) := (φ x x).bind fun _ => φ a y
  have hg : Partrec₂ g := (universal.comp fst fst).bind
    (universal.comp (Computable.const a) (snd.comp fst)).to₂
  obtain ⟨s,hs,hspec⟩ := specializeInput hg
  have test : ∀ x, s x ∈ P ↔ K x := by
    intro x
    by_cases hx : K x
    · obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hx
      have eq : φ (s x) = φ a := by
        funext y
        simp [hspec,g,Part.eq_some_iff.mpr hz]
      exact iff_of_true (E _ _ eq.symm ha) hx
    · have eq : φ (s x) = (fun _ => Part.none) := by
        have hn : φ x x = Part.none := Part.eq_none_iff.mpr fun _ hm => hx hm.fst
        funext y
        simp [hspec,g,hn]
      exact iff_of_false (N _ eq) hx
  exact diagonal (ComputablePred.of_eq (p := fun x => s x ∈ P)
    ⟨fun x => d (s x),hp.comp hs⟩ test)

/-- logic.diagonal.rice.proof-by-self-reference. Switch to the opposite behavior. -/
theorem reference (h : ComputablePred (· ∈ S)) (H : Invariant S) :
    S = ∅ ∨ S = Set.univ := by
  by_contra! hne
  obtain ⟨a,ha⟩ := hne.1
  obtain ⟨b,hb⟩ := not_forall.mp (mt Set.eq_univ_of_forall hne.2)
  classical
  let k (x : ℕ) := if x ∈ S then b else a
  have hk : Computable k := ComputablePred.ite (Computable.const b) (Computable.const a) h
  obtain ⟨e,he⟩ := Recursion.self (g := fun x y => φ (k x) y)
    (universal.comp (hk.comp fst) snd)
  have eq : φ e = φ (k e) := funext he
  by_cases h' : e ∈ S
  · simp [k,h'] at eq
    exact hb (H _ _ eq h')
  · simp [k,h'] at eq
    exact h' (H _ _ eq.symm ha)


def Claim := ∀ S : Set ℕ, ComputablePred (· ∈ S) → Invariant S → S = ∅ ∨ S = Set.univ

def Examples :=
  (¬ ComputablePred fun e => ∀ x, (φ e x).Dom) ∧
  (¬ ComputablePred fun e => ∃ x, 0 ∈ φ e x) ∧
  (∀ f : ℕ →. ℕ, Partrec f → ¬ ComputablePred fun e => φ e = f)

theorem applications (r : Claim) : Examples := by
  have separate (P : (ℕ →. ℕ) → Prop) (a b : ℕ) (ha : P (φ a)) (hb : ¬ P (φ b)) :
      ¬ ComputablePred (fun e => P (φ e)) := by
    intro h
    let A : Set ℕ := {e | P (φ e)}
    have H : Invariant A := by
      intro i j eq
      change P (φ i) → P (φ j)
      rw [eq]
      exact fun t => t
    rcases r A h H with he | hu
    · exact Set.notMem_empty a (he ▸ (show a ∈ A from ha))
    · exact hb (show b ∈ A by rw [hu]; trivial)
  obtain ⟨z,hz⟩ := indexOfPart (Computable.const 0).partrec
  obtain ⟨b,hb⟩ := indexOfPart Partrec.none
  have ne : φ z ≠ φ b := by
    intro eq
    have h : 0 ∈ φ b 0 := by rw [← eq,hz]; exact Part.mem_some _
    simp [hb] at h
  refine ⟨separate (fun f => ∀ x, (f x).Dom) z b ?_ ?_,
    separate (fun f => ∃ x, 0 ∈ f x) z b ?_ ?_,?_⟩
  · rw [hz]; intro; trivial
  · simp [hb]
  · rw [hz]; exact ⟨0,Part.mem_some _⟩
  · simp [hb]
  · intro f hf
    obtain ⟨e,he⟩ := indexOfPart hf
    by_cases h : φ z = f
    · exact separate (· = f) e b he (fun k => ne (h.trans k.symm))
    · exact separate (· = f) e z he h

/-- logic.diagonal.rice.proof-by-reduction and the three applications. -/
theorem byReduction : Claim ∧ Examples :=
  let r : Claim := fun _ => reduction
  ⟨r,applications r⟩

/-- logic.diagonal.rice.proof-by-self-reference and the three applications. -/
theorem byReference : Claim ∧ Examples :=
  let r : Claim := fun _ => reference
  ⟨r,applications r⟩

end Arche.Lessons.Undecidable.Rice
