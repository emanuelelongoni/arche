import Arche.Lessons.Next.N8Truth.IfAlone

/-!
# None of the three axioms can be saved

The formulas, the axioms and the derivations are those of `N8Truth.IfAlone`.
-/

namespace Arche.Lessons.Next.N8Truth.ThreeAxioms

open Arche.Lessons.TruthInStructures.Completeness F IfAlone

/-- The value of a formula if a table gives values to `¬ a` and to `a → b`. -/
def value {V : Type} (n : V → V) (t : V → V → V) (v : ℕ → V) : F → V
  | p i => v i
  | neg a => n (value n t v a)
  | imp a b => t (value n t v a) (value n t v b)

/-- Step 1. If the axioms always get the good value `g`, and `c` is good whenever `b` and `b → c` are
good, then everything that can be derived always gets the good value. -/
theorem table {V : Type} {n : V → V} {t : V → V → V} {g : V} {Ax : Set F}
    (hAx : ∀ a ∈ Ax, ∀ v, value n t v a = g) (hrule : ∀ b c, b = g → t b c = g → c = g)
    {a : F} (h : Derivable Ax a) (v : ℕ → V) : value n t v a = g := by
  obtain ⟨l, hl, ha⟩ := h
  exact line_by_line (G := fun a => value n t v a = g) (fun a ha => hAx a ha v)
    (fun b c hb hbc => hrule _ _ hb hbc) hl a ha

/-- Three variables with given values. -/
def three {V : Type} (a b c : V) : ℕ → V
  | 0 => a
  | 1 => b
  | _ => c

/-! ### Step 2: the third axiom -/

/-- The usual table for `→` on the values `0`, `1`. -/
def usual (a b : Fin 2) : Fin 2 := if a = 1 ∧ b = 0 then 0 else 1

theorem third_needed :
    ¬ Derivable (AxK ∪ AxS) (imp (imp (neg (p 0)) (neg (p 1))) (imp (p 1) (p 0))) := by
  intro h
  refine absurd (table (n := id) (t := usual) (g := 1) ?_ (by decide) h (three 0 1 0)) (by decide)
  rintro _ (⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩) v
  · exact (by decide : ∀ a b, usual a (usual b a) = 1) _ _
  · exact (by decide : ∀ a b c, usual (usual a (usual b c)) (usual (usual a b) (usual a c)) = 1) _ _ _

/-! ### Step 3: the second axiom -/

/-- `a → b` is `2` if `a ≤ b`, and `2 - a + b` otherwise. -/
def slope (a b : Fin 3) : Fin 3 := if a ≤ b then 2 else 2 - a + b

/-- The sum `2 - a + b` is the one of whole numbers. -/
theorem slope_val : ∀ a b : Fin 3,
    ((slope a b : Fin 3) : ℤ) = if a ≤ b then 2 else 2 - (a : ℤ) + (b : ℤ) := by decide

/-- `2 → b` is `b`. -/
theorem slope_two : ∀ b, slope 2 b = b := by decide

/-- `b → a` is never less than `a`. -/
theorem le_slope : ∀ a b, a ≤ slope b a := by decide

/-- `¬a → ¬b` and `b → a` have the same value. -/
theorem slope_neg : ∀ a b, slope (2 - a) (2 - b) = slope b a := by decide

theorem second_needed : ¬ Derivable (AxK ∪ AxC)
    (imp (imp (p 0) (imp (p 1) (p 2))) (imp (imp (p 0) (p 1)) (imp (p 0) (p 2)))) := by
  intro h
  refine absurd (table (n := fun a => 2 - a) (t := slope) (g := 2) ?_ ?_ h (three 1 1 0)) (by decide)
  · rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩) v
    · exact ite_eq_left (le_slope _ _)
    · simp only [value, slope_neg]
      exact ite_eq_left le_rfl
  · rintro b c rfl hc
    rwa [slope_two] at hc

/-! ### Step 4: the first axiom -/

/-- `a → b` is `2` if `a = 1` or `a = b = 2`, and `1` otherwise. -/
def odd (a b : Fin 3) : Fin 3 := if a = 1 ∨ (a = 2 ∧ b = 2) then 2 else 1

/-- The value of `a → b` is always `1` or `2`. -/
theorem odd_values (a b : Fin 3) : odd a b = 1 ∨ odd a b = 2 := by
  unfold odd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `1 → d` is `2` for every `d`. -/
theorem odd_one (d : Fin 3) : odd 1 d = 2 := ite_eq_left (Or.inl rfl)

theorem odd_eq_two {a b : Fin 3} : odd a b = 2 ↔ a = 1 ∨ (a = 2 ∧ b = 2) := by
  unfold odd
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- The second axiom always gets `2`. -/
theorem odd_second (a b c : Fin 3) : odd (odd a (odd b c)) (odd (odd a b) (odd a c)) = 2 := by
  rcases odd_values a (odd b c) with hu | hu
  · rw [hu, odd_one]
  · rw [hu, odd_eq_two]
    refine Or.inr ⟨rfl, ?_⟩
    rcases odd_eq_two.mp hu with rfl | ⟨rfl, hbc⟩
    · rw [odd_one, odd_one]; rfl
    · rcases odd_eq_two.mp hbc with rfl | ⟨rfl, rfl⟩
      · rw [show odd 2 1 = 1 from rfl, odd_one]
      · rfl

theorem first_needed : ¬ Derivable (AxS ∪ AxC) (imp (p 0) (imp (p 1) (p 0))) := by
  intro h
  refine absurd (table (n := fun _ => 0) (t := odd) (g := 2) ?_ ?_ h (three 2 0 0)) (by decide)
  · rintro _ (⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩) v
    · exact odd_second _ _ _
    · simp only [value]
      rw [show odd 0 0 = 1 from rfl, odd_one]
  · rintro b c rfl hc
    exact ((odd_eq_two.mp hc).resolve_left (by decide)).2

/-- **x.logic.truth.three-axioms.solution.** No axiom can be left out: each of the three has a formula
that cannot be derived from all formulas of the other two. -/
theorem three_axioms :
    (∃ a b, ¬ Derivable (AxS ∪ AxC) (imp a (imp b a))) ∧
    (∃ a b c, ¬ Derivable (AxK ∪ AxC) (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))) ∧
    (∃ a b, ¬ Derivable (AxK ∪ AxS) (imp (imp (neg a) (neg b)) (imp b a))) :=
  ⟨⟨_, _, first_needed⟩, ⟨_, _, _, second_needed⟩, ⟨_, _, third_needed⟩⟩

end Arche.Lessons.Next.N8Truth.ThreeAxioms
