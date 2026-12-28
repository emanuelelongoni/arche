import Arche.Lessons.Astra.ClaimsColouring1.Shared
import Arche.Lessons.Heights.Camps

/-! Longer journeys, longer odd closed walks. -/

namespace Arche.Lessons.Astra.ClaimsColouring1.Journeys
open SimpleGraph

/-- Level k consists of journeys through k+1 stations, numbered from zero. -/
abbrev Journey (n k : ℕ) := {x : Fin (k+1) → Fin n // StrictMono x}

variable {n k q : ℕ}

/-- Drop the first station and add a new last station. At level zero all
stations are joined in increasing order. -/
def Next (x y : Journey n k) : Prop :=
  x.val 0 < y.val 0 ∧ ∀ i : Fin k, x.val i.succ = y.val i.castSucc

def graph (n k : ℕ) : SimpleGraph (Journey n k) where
  Adj x y := Next x y ∨ Next y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (lt_irrefl _ (h.elim And.left And.left))⟩

def first (x : Journey n (k+1)) : Journey n k :=
  ⟨fun i => x.val i.castSucc, x.property.comp Fin.strictMono_castSucc⟩

def last (x : Journey n (k+1)) : Journey n k :=
  ⟨fun i => x.val i.succ, x.property.comp Fin.strictMono_succ⟩

lemma endpoints (x : Journey n (k+1)) : Next (first x) (last x) :=
  ⟨x.property (Fin.castSucc_lt_succ (0 : Fin (k+1))), fun i => rfl⟩

lemma overlap (x y : Journey n (k+1)) : Next x y ↔ last x = first y := by
  constructor
  · exact fun h => Subtype.ext (funext h.2)
  · intro h
    have e (i : Fin (k+1)) : x.val i.succ = y.val i.castSucc :=
      congrArg (fun z : Journey n k => z.val i) h
    exact ⟨lt_of_lt_of_eq (x.property (Fin.castSucc_lt_succ (0 : Fin (k+1)))) (e 0), e⟩

/-- Combine two consecutive journeys into one longer journey. -/
def join (x y : Journey n k) (h : Next x y) : Journey n (k+1) :=
  ⟨Fin.cons (x.val 0) y.val, Fin.strictMono_cons.mpr
    ⟨fun i => h.1.trans_le (y.property.monotone (Fin.zero_le i)), y.property⟩⟩

lemma first_join (x y : Journey n k) (h : Next x y) : first (join x y h) = x := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change Fin.cons (x.val 0) y.val j.castSucc.succ = x.val j.succ
    rw [Fin.cons_succ, h.2 j]

lemma last_join (x y : Journey n k) (h : Next x y) : last (join x y h) = y := by
  apply Subtype.ext
  funext i
  exact Fin.cons_succ _ _ _

lemma descend (hc : (graph n (k+1)).Colorable q) : (graph n k).Colorable (2^q) := by
  obtain ⟨c⟩ := hc
  obtain ⟨d,hd⟩ := Shared.arrows (Next (n := n) (k := k))
    (fun e => c (join e.val.1 e.val.2 e.property)) (by
      intro a b h
      apply c.valid
      exact Or.inl ((overlap _ _).mpr (by rw [last_join, first_join, h])))
  exact ⟨Coloring.mk d fun {x y} h => h.elim (hd x y) (fun e => (hd y x e).symm)⟩

/-- Starting with sufficiently many stations beats any fixed colour budget. -/
lemma many (k q : ℕ) : ∃ n, ¬ (graph n k).Colorable q := by
  induction k generalizing q with
  | zero =>
    refine ⟨q+1, ?_⟩
    rintro ⟨c⟩
    let station (i : Fin (q+1)) : Journey (q+1) 0 :=
      ⟨fun _ => i, Subsingleton.strictMono _⟩
    have inj : Function.Injective (fun i => c (station i)) := by
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (c.valid (v := station i) (w := station j)
          (Or.inl ⟨l, fun r => Fin.elim0 r⟩) e).elim
      · exact l
      · exact (c.valid (v := station i) (w := station j)
          (Or.inr ⟨l, fun r => Fin.elim0 r⟩) e).elim
    simpa using Fintype.card_le_of_injective _ inj
  | succ k ih =>
    obtain ⟨n,h⟩ := ih (2^q)
    exact ⟨n, fun c => h (descend c)⟩
