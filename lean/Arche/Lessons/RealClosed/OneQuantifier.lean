import Arche.Lessons.RealClosed.Conditions

/-! # One quantifier is enough (step 1 of logic.real.elimination.proof)

A formula without quantifiers is a combination with "and" and "or" of conditions `p = 0` and `p > 0`
with polynomials `p` over `ℤ`. If the quantifier of `∃ x` can be removed for such combinations, then all
quantifiers can be removed. All functions in this file can be computed. -/

open FirstOrder FirstOrder.Language FirstOrder.Ring
namespace Arche.Lessons.RealClosed.OneQuantifier
open Formulas Conditions

universe u
variable {α β : Type u}

open Comb

/-! ### Remove the quantifiers from the inside to the outside -/

/-- The last bound variable becomes the new variable `none`. -/
def split {n : ℕ} : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n)
  | .inl a => some (.inl a)
  | .inr i => if h : i < n then some (.inr ⟨i, h⟩) else none

/-- Remove all quantifiers with the help of a function `ex` that removes one quantifier `∃` for the
variable `none`. Here `∀` is `¬ ∃ ¬`. -/
def ofFormula (ex : ∀ {β : Type u}, Comb (Option β) → Comb β) :
    ∀ {n : ℕ}, L.BoundedFormula α n → Comb (α ⊕ Fin n)
  | _, .falsum => ff
  | _, .equal s t => zero (.ofTerm s + -.ofTerm t)
  | _, .rel (.inr .le) t =>
    or (zero (.ofTerm (t 1) + -.ofTerm (t 0))) (pos (.ofTerm (t 1) + -.ofTerm (t 0)))
  | _, .imp p q => or (ofFormula ex p).neg (ofFormula ex q)
  | _, .all p => (ex ((ofFormula ex p).map split).neg).neg

/-- The function `ex` removes the quantifier `∃` for the variable `none` in the field `R`. -/
def Removes (R : Type*) [CommRing R] [LT R] (ex : ∀ {β : Type u}, Comb (Option β) → Comb β) : Prop :=
  ∀ {β : Type u} (c : Comb (Option β)) (v : β → R),
    (ex c).Holds v ↔ ∃ x : R, c.Holds fun o => o.elim x v

section Remove
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {ex : ∀ {β : Type u}, Comb (Option β) → Comb β}

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
lemma split_eq {n : ℕ} (v : α → R) (x : Fin n → R) (a : R) :
    (fun o : Option (α ⊕ Fin n) => o.elim a (Sum.elim v x)) ∘ split = Sum.elim v (Fin.snoc x a) := by
  funext b
  rcases b with b | i
  · rfl
  · by_cases h : (i : ℕ) < n <;> simp [split, Fin.snoc, h, Fin.castLT]

omit [IsStrictOrderedRing R] in
lemma holds_equal {n : ℕ} (v : α → R) (x : Fin n → R) (s t : L.Term (α ⊕ Fin n)) :
    (zero (.ofTerm s + -.ofTerm t)).Holds (Sum.elim v x) ↔ (s.bdEqual t).Realize v x := by
  simp only [Holds, Poly.eval_add, Poly.eval_neg, Poly.eval_ofTerm]
  exact add_neg_eq_zero

lemma holds_le {n : ℕ} (v : α → R) (x : Fin n → R) (s t : L.Term (α ⊕ Fin n)) :
    (or (zero (.ofTerm t + -.ofTerm s)) (pos (.ofTerm t + -.ofTerm s))).Holds (Sum.elim v x) ↔
      s.realize (Sum.elim v x) ≤ t.realize (Sum.elim v x) := by
  simp only [Holds, Poly.eval_add, Poly.eval_neg, Poly.eval_ofTerm, ← sub_eq_add_neg, sub_pos,
    sub_eq_zero]
  rw [eq_comm, ← le_iff_eq_or_lt]

/-- If one quantifier can be removed, all can be removed. -/
theorem holds_ofFormula (hex : Removes R ex) (v : α → R) : ∀ {n : ℕ} (φ : L.BoundedFormula α n)
    (x : Fin n → R), (ofFormula ex φ).Holds (Sum.elim v x) ↔ φ.Realize v x
  | _, .falsum, x => Iff.rfl
  | _, .equal s t, x => holds_equal v x s t
  | _, .rel (.inr .le) t, x => holds_le v x (t 0) (t 1)
  | _, .imp p q, x => by
    rw [ofFormula, Holds, holds_neg, holds_ofFormula hex, holds_ofFormula hex,
      BoundedFormula.realize_imp, imp_iff_not_or]
  | _, .all p, x => by
    rw [ofFormula, holds_neg, hex]
    simp only [holds_neg, holds_map, split_eq, holds_ofFormula hex, not_exists, not_not]
    exact Iff.rfl

/-- For a formula without quantifiers the function `ex` is not used. -/
theorem holds_ofFormula_of_isQF (ex : ∀ {β : Type u}, Comb (Option β) → Comb β) (v : α → R) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (x : Fin n → R) :
    (ofFormula ex φ).Holds (Sum.elim v x) ↔ φ.Realize v x := by
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic h =>
    cases h with
    | equal s t => exact holds_equal v x s t
    | rel r t =>
      rcases r with r | r
      · exact r.elim
      · cases r
        exact holds_le v x (t 0) (t 1)
  | imp _ _ hp hq =>
    rw [ofFormula, Holds, holds_neg, hp, hq, BoundedFormula.realize_imp, imp_iff_not_or]

end Remove

/-- The condition for a formula with the free variables `α`. -/
def ofFree (ex : ∀ {β : Type u}, Comb (Option β) → Comb β) (φ : L.Formula α) : Comb α :=
  (ofFormula ex φ).map (Sum.elim id Fin.elim0)

section OfFree
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {ex : ∀ {β : Type u}, Comb (Option β) → Comb β}

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
lemma comp_elim (v : α → R) (x : Fin 0 → R) : v ∘ Sum.elim id Fin.elim0 = Sum.elim v x := by
  funext b
  rcases b with b | i
  · rfl
  · exact i.elim0

theorem holds_ofFree (hex : Removes R ex) (φ : L.Formula α) (v : α → R) :
    (ofFree ex φ).Holds v ↔ φ.Realize v := by
  rw [ofFree, holds_map, comp_elim v default, holds_ofFormula hex, Formula.Realize]

/-- A formula without quantifiers is, in every ordered field, a combination with "and" and "or" of
conditions `p = 0` and `p > 0`. -/
theorem holds_ofFree_of_isQF (φ : L.Formula α) (hφ : φ.IsQF) (v : α → R) :
    (ofFree (fun _ => ff) φ).Holds v ↔ φ.Realize v := by
  rw [ofFree, holds_map, comp_elim v default, holds_ofFormula_of_isQF _ _ hφ, Formula.Realize]

end OfFree

/-! ### A combination is an "or" of systems -/

/-- The systems `f₁ = 0 ∧ ⋯ ∧ g₁ > 0 ∧ ⋯`, given by the lists of the `fⱼ` and the `gⱼ`. -/
def systems : Comb β → List (List (Poly β) × List (Poly β))
  | .tt => [([], [])]
  | .ff => []
  | .zero p => [([p], [])]
  | .pos p => [([], [p])]
  | .and c d => (systems c).flatMap fun s => (systems d).map fun t => (s.1 ++ t.1, s.2 ++ t.2)
  | .or c d => systems c ++ systems d

lemma holds_systems {R : Type*} [CommRing R] [LT R] (v : β → R) (c : Comb β) :
    c.Holds v ↔ ∃ s ∈ systems c, (∀ p ∈ s.1, p.eval v = 0) ∧ ∀ p ∈ s.2, 0 < p.eval v := by
  induction c with
  | tt => simp [systems, Holds]
  | ff => simp [systems, Holds]
  | zero p => simp [systems, Holds]
  | pos p => simp [systems, Holds]
  | or c d hc hd =>
    simp only [Holds, hc, hd, systems, List.mem_append, or_and_right, exists_or]
  | and c d hc hd =>
    simp only [Holds, hc, hd, systems, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨s, hs, h1, h2⟩, t, ht, h3, h4⟩
      refine ⟨_, ⟨s, hs, t, ht, rfl⟩, ?_, ?_⟩ <;> simp only [List.mem_append]
      · rintro p (h | h); exacts [h1 p h, h3 p h]
      · rintro p (h | h); exacts [h2 p h, h4 p h]
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, h1, h2⟩
      simp only [List.mem_append] at h1 h2
      exact ⟨⟨s, hs, fun p h => h1 p (.inl h), fun p h => h2 p (.inl h)⟩,
        t, ht, fun p h => h1 p (.inr h), fun p h => h2 p (.inr h)⟩

/-- The "or" of a list of conditions. -/
def any : List (Comb β) → Comb β
  | [] => ff
  | c :: l => .or c (any l)

lemma holds_any {R : Type*} [CommRing R] [LT R] (v : β → R) (l : List (Comb β)) :
    (any l).Holds v ↔ ∃ c ∈ l, c.Holds v := by
  induction l with
  | nil => simp [any, Holds]
  | cons c l ih => simp [any, Holds, ih]

end Arche.Lessons.RealClosed.OneQuantifier
