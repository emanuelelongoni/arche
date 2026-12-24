import Mathlib
import Arche.Lessons.Undecidable.Listable
namespace Arche.Lessons.Undecidable.DecidablePart
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Listable

theorem increasing {S : Set ℕ} (hi : S.Infinite) (h : Listed (· ∈ S)) :
    ∃ g : ℕ → ℕ, Computable g ∧ StrictMono g ∧ Set.range g ⊆ S := by
  rcases h with empty | ⟨f,hf,H⟩
  · obtain ⟨x,hx⟩ := hi.nonempty
    exact (empty x hx).elim
  have ex : ∀ x, ∃ n, x < f n := by
    intro x
    obtain ⟨y,hy,lt⟩ := hi.exists_gt x
    obtain ⟨n,rfl⟩ := (H y).mp hy
    exact ⟨n,lt⟩
  have ht := Computable.find (P := fun x n => x < f n)
    (Primrec.nat_lt.decide.to_comp.comp fst (hf.comp snd)).computablePred ex
  let next (x : ℕ) := f (Nat.find (ex x))
  have hn : Computable next := hf.comp ht
  let g (n : ℕ) := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ z => next z) n
  have hg : Computable g := Computable.nat_rec (h := fun _ p => next p.2)
    Computable.id (Computable.const (f 0)) (hn.comp (snd.comp snd))
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun n => Nat.find_spec (ex (g n))
  refine ⟨g,hg,mono,?_⟩
  rintro _ ⟨n,rfl⟩
  apply (H _).mpr
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n => exact ⟨Nat.find (ex (g n)),rfl⟩

-- The accumulator starts at g(0) and includes g(n+1) at the next stage.
def scan (g : ℕ → ℕ) (x : ℕ) : ℕ → Bool
  | 0 => decide (g 0 = x)
  | n+1 => scan g x n || decide (g (n+1) = x)

theorem scan_spec (g : ℕ → ℕ) (x n : ℕ) :
    scan g x n = true ↔ ∃ i ≤ n, g i = x := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Bool.or_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨n+1,le_rfl,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · exact Or.inr he
      · exact Or.inl ⟨i,by omega,he⟩

theorem bounded {g : ℕ → ℕ} (hg : Computable g) (hm : StrictMono g) :
    ComputablePred (· ∈ Set.range g) := by
  have hc : Computable (fun x => scan g x x) := by
    let step (x : ℕ) (p : ℕ × Bool) := p.2 || decide (g (p.1+1) = x)
    have hs : Computable₂ step := Primrec.or.to_comp.comp (snd.comp snd)
      (Primrec.eq.decide.to_comp.comp (hg.comp (Computable.succ.comp (fst.comp snd))) fst)
    refine (Computable.nat_rec Computable.id
      (Primrec.eq.decide.to_comp.comp (Computable.const (g 0)) Computable.id) hs).of_eq ?_
    intro x

    suffices ∀ n : ℕ, Nat.rec (motive := fun _ => Bool) (decide (g 0 = x))
        (fun i b => step x (i,b)) n = scan g x n from this x
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [scan,step,ih]
  apply ComputablePred.of_eq (ComputablePred.computable_iff.mpr ⟨_,hc,rfl⟩)
  intro x
  rw [scan_spec]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,h ▸ hm.id_le i,h⟩⟩

/-- x.logic.diagonal.decidable-part.solution. Increasing subselection and bounded scan. -/
theorem subset {S : Set ℕ} (hi : S.Infinite) (h : Listed (· ∈ S)) :
    ∃ D : Set ℕ, D ⊆ S ∧ D.Infinite ∧ ComputablePred (· ∈ D) := by
  obtain ⟨g,hg,hm,hs⟩ := increasing hi h
  exact ⟨_,hs,Set.infinite_range_of_injective hm.injective,bounded hg hm⟩

end Arche.Lessons.Undecidable.DecidablePart
