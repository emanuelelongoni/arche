import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Enumerate

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Symbol
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Enumerate

lemma sets_pr : Primrec sets := by
  let step (_ : List ℕ) (p : ℕ × List (List ℕ)) := p.2 ++ p.2.map (p.1 :: ·)
  have st : Primrec₂ step := Primrec.list_append.comp (Primrec.snd.comp .snd)
    (Primrec.list_map (g := fun a b => a.2.1 :: b)
      (Primrec.snd.comp .snd) (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd))
  exact Primrec.list_foldr (h := step) .id (.const [[]]) st

lemma base_pr : Primrec base :=
  Primrec.list_map (g := fun (_ : ℕ) => Nat.succ) Primrec.list_range (Primrec.succ.comp .snd)

lemma words_pr : Primrec₂ words := by
  let step (a : ℕ × ℕ) (p : ℕ × List (List ℕ)) :=
    (List.range a.1).flatMap (fun x => p.2.map (x :: ·))
  have st : Primrec₂ step := by
    refine Primrec.list_flatMap (g := fun (a : (ℕ × ℕ) × ℕ × List (List ℕ)) x => a.2.2.map (x :: ·))
      (Primrec.list_range.comp (Primrec.fst.comp .fst)) ?_
    change Primrec (fun a : ((ℕ × ℕ) × ℕ × List (List ℕ)) × ℕ =>
      a.1.2.2.map (a.2 :: ·))
    refine Primrec.list_map (f := fun a : ((ℕ × ℕ) × ℕ × List (List ℕ)) × ℕ => a.1.2.2)
      (g := fun a (b : List ℕ) => a.2 :: b)
      (Primrec.snd.comp (Primrec.snd.comp .fst)) ?_
    change Primrec (fun a : (((ℕ × ℕ) × ℕ × List (List ℕ)) × ℕ) × List ℕ => a.1.2 :: a.2)
    exact Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd
  exact Primrec.nat_rec' (h := step) .snd (.const [[]]) st

variable {A B : Type} [Primcodable A] [Primcodable B]

lemma allIn {f : A → List B} {P : A → B → Prop} (d : Primrec f)
    (p : PrimrecPred (fun z : B × A => P z.2 z.1)) :
    PrimrecPred fun a => ∀ x ∈ f a, P a x :=
  (PrimrecRel.forall_mem_list (R := fun x a => P a x) p).comp d .id

lemma someIn {f : A → List B} {P : A → B → Prop} (d : Primrec f)
    (p : PrimrecPred (fun z : B × A => P z.2 z.1)) :
    PrimrecPred fun a => ∃ x ∈ f a, P a x :=
  (PrimrecRel.exists_mem_list (R := fun x a => P a x) p).comp d .id

lemma digit_pr {N : A → ℕ} {u S : A → List ℕ} (a : Primrec N) (b : Primrec u)
    (c : Primrec S) : Primrec fun x => digit (N x) (u x) (S x) :=
  by
    have e : (List.instBEq : BEq (List ℕ)) = instBEqOfDecidableEq :=
      congrArg BEq.mk (funext fun x => funext fun y => Bool.beq_eq_decide_eq x y)
    unfold digit
    rw [e]
    exact (Primrec.list_getD 0).comp b (Primrec.list_idxOf.comp c (sets_pr.comp (base_pr.comp a)))

/-- The loops over words, candidate sets, a small member, a colour
and the sublists of the candidate are primitive recursive uniformly
in all four inputs. -/
lemma check_pr : PrimrecPred (fun a : Vec ℕ 4 => check (a 0) (a 1) (a 2) (a 3)) := by
  unfold check
  apply allIn (words_pr.comp (proj_pr 1) (Primrec.list_length.comp (sets_pr.comp
    (base_pr.comp (proj_pr 3)))))
  apply someIn (sets_pr.comp (base_pr.comp ((proj_pr 3).comp .snd)))
  apply PrimrecPred.and (Primrec.nat_le.comp
    ((proj_pr 2).comp (Primrec.snd.comp .snd)) (Primrec.list_length.comp .fst))
  apply PrimrecPred.and
  · apply someIn (Primrec.fst)
    exact Primrec.nat_le.comp .fst (Primrec.list_length.comp (Primrec.fst.comp .snd))
  apply someIn (Primrec.list_range.comp ((proj_pr 1).comp (Primrec.snd.comp .snd)))
  apply allIn (sets_pr.comp (Primrec.fst.comp .snd))
  have a : Primrec (fun x : List ℕ × ℕ × List ℕ × List ℕ × Vec ℕ 4 => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact (Primrec.eq.comp (Primrec.list_length.comp .fst) ((proj_pr 0).comp a)).not.or
    (Primrec.eq.comp (digit_pr ((proj_pr 3).comp a)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))) .fst)
      (Primrec.fst.comp .snd))

theorem symbol_exists : ∃ P : Sym 4, Describes P := by
  classical
  obtain ⟨P,e⟩ := Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared.symbol_exists
    (Primrec.ite check_pr (Primrec.const (0:ℕ)) (.const 1))
  refine ⟨P,fun r c m N _ => ?_⟩
  rw [e,← correct]
  change (if check r c m N then (0:ℕ) else 1) = 0 ↔ _
  split <;> simp_all

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Symbol
