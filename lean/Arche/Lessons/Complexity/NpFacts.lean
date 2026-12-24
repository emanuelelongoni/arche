import Mathlib

namespace Arche.Lessons.Complexity.NpFacts

abbrev Word := List Bool
abbrev Lang := Word → Prop

def words : ℕ → List Word
  | 0 => [[]]
  | m+1 => [] :: ((words m).map (false :: ·) ++ (words m).map (true :: ·))

lemma mem (m : ℕ) (w : Word) : w ∈ words m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => simp [words]
  | succ m ih =>
    match w with
    | [] => simp [words]
    | false::xs | true::xs => simp [words,ih]

lemma count (m : ℕ) : (words m).length + 1 = 2^(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ,← ih]; simp [words]; omega

/-- logic.complexity.np-facts.proof (a). Exhaustion with a uniform per-test budget. -/
theorem exhaust (R : Word → Word → Prop) (x : Word) (m budget : ℕ) :
    ((∃ w, w.length ≤ m ∧ R x w) ↔ ∃ w ∈ words m, R x w) ∧
    (words m).length * budget ≤ 2^(m+1+budget) := by
  constructor
  · simp_rw [mem]
  rw [pow_add,← count]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.lt_two_pow_self.le)

-- A straight-line language over an arbitrary set of timed primitives.
-- Each primitive writes at most one symbol per unit of the charged cost.
structure Op where
  eval : Word → Word
  ticks : Word → ℕ
  writes : ∀ x, (eval x).length ≤ ticks x

def seq (g h : Op) : Op where
  eval x := h.eval (g.eval x)
  ticks x := g.ticks x + h.ticks (g.eval x)
  writes _ := (h.writes _).trans (Nat.le_add_left _ _)

inductive Built (base : Set Op) : Op → Prop
  | prim {p} : p ∈ base → Built base p
  | comp {p q} : Built base p → Built base q → Built base (seq p q)

def fast (g : Op) := ∃ C k : ℕ, ∀ x, g.ticks x ≤ C*(x.length+1)^k

lemma composition {g h : Op} (u : fast g) (v : fast h) : fast (seq g h) := by
  obtain ⟨C,k,p⟩ := u
  obtain ⟨D,l,q⟩ := v
  refine ⟨C+D*(C+1)^l,k+k*l,fun x => ?_⟩
  let a := x.length+1
  have one : 1 ≤ a^k := by unfold a; exact Nat.one_le_pow _ _ (by omega)
  have length : (g.eval x).length + 1 ≤ (C+1)*a^k := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add ((g.writes x).trans (p x)) one
  have second := (q (g.eval x)).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left length l))
  rw [mul_pow,← mul_assoc,← pow_mul] at second
  rw [add_mul]
  exact Nat.add_le_add ((p x).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (by omega) (by omega)))) (second.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold a; omega) (by omega))))

variable (base : Set Op)
def red (A B : Lang) := ∃ g, Built base g ∧ fast g ∧ ∀ x, A x ↔ B (g.eval x)
def P (A : Lang) := red base A (fun w => w = [true])

def NP (A : Lang) := ∃ R : Word → Word → Prop, ∃ C k : ℕ,
  (P base (fun x => R x []) ∧ (∀ x w, R x w ↔ R x []) ∨
    ∃ B, P base B ∧ ∀ x w, R x w ↔ B (List.replicate x.length true ++ false::(x ++ w))) ∧
  ∀ x, A x ↔ ∃ w, w.length ≤ C*(x.length+1)^k ∧ R x w

def complete (A : Lang) := NP base A ∧ ∀ B, NP base B → red base B A

lemma inclusion {A} (h : P base A) : NP base A := by
  exact ⟨fun x _ => A x,0,0,.inl ⟨h,fun _ _ => Iff.rfl⟩,by simp⟩

/-- logic.complexity.np-facts.proof (b). Compose the two computations. -/
theorem trans {A B D} (h : red base A B) (k : red base B D) : red base A D := by
  obtain ⟨g,b,u,e⟩ := h
  obtain ⟨f,c,v,d⟩ := k
  exact ⟨seq g f,.comp b c,composition u v,fun x => (e x).trans (d _)⟩

/-- logic.complexity.np-facts.proof (c). Both consequences in the timed language. -/
theorem consequences {A} (h : complete base A) :
    (P base A → P base = NP base) ∧
    ∀ B, NP base B → red base A B → complete base B := by
  constructor
  · intro p
    funext B
    exact propext ⟨inclusion base,fun b => trans base (h.2 B b) p⟩
  · exact fun B b e => ⟨b,fun D d => trans base (h.2 D d) e⟩

end Arche.Lessons.Complexity.NpFacts
