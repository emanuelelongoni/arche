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
  ⟨x.property (show (0 : Fin (k+1)).castSucc < (0 : Fin (k+1)).succ from Fin.castSucc_lt_succ), fun _ => rfl⟩

lemma overlap (x y : Journey n (k+1)) : Next x y ↔ last x = first y := by
  constructor
  · exact fun h => Subtype.ext (funext h.2)
  · intro h
    have e (i : Fin (k+1)) : x.val i.succ = y.val i.castSucc :=
      congrArg (fun z : Journey n k => z.val i) h
    exact ⟨lt_of_lt_of_eq (x.property (show (0 : Fin (k+1)).castSucc < (0 : Fin (k+1)).succ from Fin.castSucc_lt_succ)) (e 0), e⟩

/-- Combine two consecutive journeys into one longer journey. -/
def join (x y : Journey n k) (h : Next x y) : Journey n (k+1) :=
  ⟨Fin.cons (x.val 0) y.val, Fin.strictMono_cons.mpr
    ⟨fun i => h.1.trans_le (y.property.monotone (Fin.zero_le i)), y.property⟩⟩

lemma first_join (x y : Journey n k) (h : Next x y) : first (join x y h) = x := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [first, join, h.2]

lemma last_join (x y : Journey n k) (h : Next x y) : last (join x y h) = y := by
  apply Subtype.ext
  funext i
  simp [last, join]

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
      ⟨fun _ => i, fun a b hab => by omega⟩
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

/-- The common part with an incoming neighbour, for a forward or a backward step. -/
def side (x : Journey n (k+1)) (forward : Bool) : Journey n k :=
  if forward then first x else last x

lemma crossing (x : Journey n (k+1)) (b : Bool) :
    (graph n k).Adj (side x b) (side x (!b)) := by
  cases b
  · exact Or.inr (endpoints x)
  · exact Or.inl (endpoints x)

lemma direction {x y : Journey n (k+1)} (a : (graph n (k+1)).Adj x y) :
    ∃ b : Bool, side x (!b) = side y b ∧
      (if b then x.val 0 < y.val 0 else y.val 0 < x.val 0) := by
  rcases a with h|h
  · exact ⟨true, (overlap _ _).mp h, h.1⟩
  · exact ⟨false, ((overlap _ _).mp h).symm, h.1⟩

/-- Count a visit for each vertex including both ends, specifying the directions
of the steps just before and after the walk. At a turn the two common parts
coincide, and otherwise we traverse the lower arrow. Parity records whether
the directions at the ends agree. Full length forces monotonicity. -/
private lemma eraseTurns {x y : Journey n (k+1)} (p : (graph n (k+1)).Walk x y)
    (i j : Bool) :
    ∃ r : (graph n k).Walk (side x i) (side y (!j)),
      r.length ≤ p.length + 1 ∧
      r.length % 2 = (p.length + if i = j then 1 else 0) % 2 ∧
      (r.length = p.length + 1 →
        if i then x.val 0 ≤ y.val 0 else y.val 0 ≤ x.val 0) := by
  induction p generalizing i with
  | @nil x =>
    by_cases h : i = j
    · subst j
      refine ⟨.cons (crossing x i) .nil, ?_⟩
      simp
    · have e : i = !j := by cases i <;> cases j <;> simp_all
      refine ⟨(.nil : (graph n k).Walk (side x i) (side x i)).copy rfl
        (congrArg (side x) e), ?_⟩
      simp [h]
  | @cons x y z a p ih =>
    obtain ⟨b,eq,lt⟩ := direction a
    obtain ⟨r,le,par,mono⟩ := ih b
    by_cases h : i = b
    · subst i
      refine ⟨.cons (crossing x b) (r.copy eq.symm rfl), ?_⟩
      simp only [Walk.length_cons, Walk.length_copy]
      refine ⟨by omega, by by_cases hj : b = j <;> simp only [hj, ↓reduceIte] at par ⊢ <;> omega, ?_⟩
      intro he
      specialize mono (by omega)
      cases b
      · exact le_trans mono (le_of_lt lt)
      · exact le_trans (le_of_lt lt) mono
    · have e : i = !b := by cases i <;> cases b <;> simp at h ⊢
      refine ⟨r.copy (eq.symm.trans (congrArg (side x) e.symm)) rfl, ?_⟩
      simp only [Walk.length_copy, Walk.length_cons]
      refine ⟨by omega, ?_, fun he => False.elim (by omega)⟩
      cases i <;> cases b <;> cases j <;> simp at h par ⊢ <;> omega

/-- On a closed walk use the first step as both boundary directions for
the remaining walk. There must be a turn since the first station cannot
move strictly in the same direction all the way around. -/
private lemma shorten {x : Journey n (k+1)} (p : (graph n (k+1)).Walk x x)
    (odd : Odd p.length) :
    ∃ (y : Journey n k) (r : (graph n k).Walk y y), Odd r.length ∧ r.length + 2 ≤ p.length := by
  cases p with
  | nil => simp at odd
  | @cons _ y _ a p =>
    obtain ⟨b,e,lt⟩ := direction a
    obtain ⟨r,le,par,mono⟩ := eraseTurns p b b
    have ne : r.length ≠ p.length + 1 := by
      intro he
      specialize mono he
      cases b
      · exact (not_le_of_gt lt) mono
      · exact (not_le_of_gt lt) mono
    refine ⟨_, r.copy rfl e, ?_⟩
    simp only [Walk.length_copy, Walk.length_cons, Nat.odd_iff, ite_true] at par odd ⊢
    omega


theorem odd_length (x : Journey n k) (p : (graph n k).Walk x x)
    (odd : Odd p.length) : 2*(k+1)+1 ≤ p.length := by
  induction k with
  | zero =>
    have ne := p.length_ne_one
    rw [Nat.odd_iff] at odd
    omega
  | succ k ih =>
    obtain ⟨y,r,hr,lt⟩ := shorten p odd
    have := ih y r hr
    omega

/-- This covers arbitrary subgraphs, even allowing a homomorphism in
place of their inclusion. -/
theorem small {V : Type} [Finite V] (B : SimpleGraph V) (f : B →g graph n k)
    (size : Nat.card V ≤ 2*(k+1)) : B.Colorable 2 := by
  apply (Arche.Lessons.Heights.Camps.partB B).mpr
  rintro ⟨x,p,cyc,odd⟩
  have h := odd_length (f x) (p.map f) (by rwa [Walk.length_map])
  rw [Walk.length_map] at h
  have := cyc.length_le_natCard
  omega

/-- Every odd closed walk among journeys through k+1 stations has at least
2(k+1)+1 steps. The small-parts examples are these same finite graphs. -/
theorem certificate :
    (∀ n k (x : Journey n k) (p : (graph n k).Walk x x),
      Odd p.length → 2*(k+1)+1 ≤ p.length) ∧
    ∀ q m : ℕ, ∃ n k : ℕ, Finite (Journey n k) ∧ ¬ (graph n k).Colorable q ∧
      ∀ (V : Type) [Finite V] (B : SimpleGraph V),
        Nat.card V ≤ m → (B →g graph n k) → B.Colorable 2 := by
  refine ⟨fun _ _ => odd_length, ?_⟩
  intro q m
  obtain ⟨n,h⟩ := many (m+1) q
  exact ⟨n,m+1,inferInstance,h,fun V _ B bound f => small B f (by omega)⟩

end Arche.Lessons.Astra.ClaimsColouring1.Journeys
