import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Growth
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Primitive

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Closure
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Represent Primitive Facts Growth

variable {M : Str X} {h : ℕ → X}

lemma member (s : Sequence M h) (i : ℕ) : h i ∈ M.Segment h :=
  ⟨i+1,s.inc (Nat.lt_succ_self _)⟩

lemma one_index {i j : ℕ} (p : i < j) : Later i ![j] :=
  ⟨fun a b e => (e.ne (Subsingleton.elim a b)).elim,fun k => by fin_cases k; exact p⟩

variable [LinearOrder X]

lemma increasing (o : Matches M) (s : Sequence M h) : StrictMono h :=
  fun _ _ e => (o _ _).mp (s.inc e)

lemma down (o : Matches M) {x y : X} (p : x ≤ y) (hy : y ∈ M.Segment h) :
    x ∈ M.Segment h := by
  obtain ⟨i,r⟩ := hy
  exact ⟨i,(o _ _).mpr (p.trans_lt ((o _ _).mp r))⟩

lemma bottom (t : M.Arithmetic) (o : Matches M) (s : Sequence M h) : M.zero ∈ M.Segment h :=
  down o (at_bottom t o _) (member s 0)

lemma successor (t : M.Arithmetic) (o : Matches M) (s : Sequence M h)
    {x : X} (p : x ∈ M.Segment h) : M.succ x ∈ M.Segment h := by
  obtain ⟨i,e⟩ := p
  exact down o (discrete t o ((o _ _).mp e)) (member s i)

lemma reaches (o : Matches M) (s : Sequence M h) {x : X} (p : x ∈ M.Segment h) (i : ℕ) :
    ∃ j, i < j ∧ x < h j := by
  obtain ⟨k,q⟩ := p
  exact ⟨max (i+1) k,by omega, ((o _ _).mp q).trans_le
    ((increasing o s).monotone (le_max_right _ _))⟩

lemma threshold (t : M.Arithmetic) (o : Matches M) (k : ℕ) :
    ∃ g : Sym 2, ∀ x z, holds M g ![z] x ↔ z ≤ rho M k x := by
  have E := ((var (M := M) (n := 2) 0).unary (iterSym k))
  obtain ⟨g,e⟩ := compile t (E.lt (var 1)).neg
    (Primrec.nat_lt.comp (expr_pr E) (proj_pr 1)).not
  refine ⟨g,fun x z => ?_⟩
  have w := e (Fin.cons x ![z])
  unfold Matches at o
  simp only [Fin.cons_zero, o, not_lt] at w
  exact w

/-- A least crossing cannot jump outside the whole cut. Indiscernibility
would make the very same argument cross every later threshold. -/
lemma iter_closed (t : M.Arithmetic) (o : Matches M) (s : Sequence M h) (k : ℕ)
    (ih : ∀ x ∈ M.Segment h, A M k x ∈ M.Segment h) (x : X) (p : x ∈ M.Segment h) :
    rho M k x ∈ M.Segment h := by
  obtain ⟨i,b⟩ := p
  obtain ⟨g,e⟩ := threshold t o k
  by_contra outside
  have high : h (i+1) ≤ rho M k x := le_of_not_gt fun q =>
    outside ⟨i+1,(o _ _).mpr q⟩
  obtain ⟨u,hu,low⟩ := least t o g ![h (i+1)] ⟨x,(e _ _).mpr high⟩
  have small : M.lt u (h i) := (o _ _).mpr
    ((low x ((e _ _).mpr high)).trans_lt ((o _ _).mp b))
  have beyond : rho M k u ∉ M.Segment h := by
    intro mem
    obtain ⟨j,ij,above⟩ := reaches o s mem i
    have same := s.same g ![i+1] ![j] u small (one_index i.lt_succ_self) (one_index ij)
    have h' : holds M g ![h j] u := by
      have eq (z : ℕ) : h ∘ ![z] = ![h z] := by ext a; fin_cases a; rfl
      rw [eq,eq] at same
      exact same.mp hu
    exact above.not_ge ((e _ _).mp h')
  have ne : u ≠ M.zero := by
    intro eu
    have start : M.succ (M.succ M.zero) ≤ h 0 :=
      le_of_not_gt fun r => s.start ((o _ _).mpr r)
    have l := (step t o (M.succ M.zero)).trans_le
      (start.trans ((increasing o s).monotone (Nat.zero_le (i+1))))
    have high' := (e _ _).mp hu
    rw [eu,base t] at high'
    exact l.not_ge high'
  obtain ⟨v,rfl⟩ := previous t u ne
  have prev : rho M k v < h (i+1) := lt_of_not_ge fun r =>
    (step t o v).not_ge (low v ((e _ _).mpr r))
  rw [rec_step t] at beyond
  exact beyond (ih _ ⟨_,(o _ _).mpr prev⟩)

lemma ack_closed (t : M.Arithmetic) (o : Matches M) (s : Sequence M h) (k : ℕ) :
    ∀ x ∈ M.Segment h, A M k x ∈ M.Segment h := by
  induction k with
  | zero =>
    intro x p
    rw [first t]
    exact successor t o s p
  | succ k ih =>
    intro x p
    rw [up t]
    exact iter_closed t o s k ih _ (successor t o s p)

/-- Step 1, including nullary symbols. A single h i bounds the whole
finite tuple and is itself in the segment. -/
theorem closed (t : M.Arithmetic) (o : Matches M) (s : Sequence M h) :
    M.Closed (M.Segment h) := by
  intro n f a p
  choose i hi using (show ∀ j, ∃ i, M.lt (a j) (h i) from p)
  let m := Finset.univ.sup i
  have b (j : Fin n) : a j ≤ h m := ((o _ _).mp (hi j)).le.trans
    ((increasing o s).monotone (Finset.le_sup (f := i) (Finset.mem_univ _)))
  obtain ⟨k,e⟩ := bound t o f
  exact down o (e a (h m) b).le (ack_closed t o s k _ (member s m))

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Closure
