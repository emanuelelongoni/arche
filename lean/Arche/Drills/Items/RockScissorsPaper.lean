import Arche.Developments.OneEqualsTwo.Claim2
import Arche.Lessons.First.W2Laws.Derivation
import Arche.Lessons.First.W2Laws.JonssonTarski
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.RockScissorsPaper

/-!
Certificates for the drills of `library/drills/dev.alg.laws.derivation.rock-scissors-paper.yaml`.

Terms, `Step E` (a part of a term, or the whole term, is exchanged by an equation of `E` in one of the
two directions, with terms inserted), `Chain E` (finitely many such steps) and `Derives E` are those of
the certificates of `alg.laws.deduction` and `alg.laws.derivation`.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Laws
open Arche.Lessons.First.W2Laws.Derivation

universe s u v x

/-! ### Products of letters -/

/-- One symbol with two places. -/
def sig : Signature := ⟨Unit, fun _ => 2⟩

section terms
variable {X : Type}

/-- The product of two terms. -/
def mul (t u : Term sig X) : Term sig X := .app (σ := sig) () ![t, u]

local infixl:70 " ⬝ " => mul

theorem mul_eta (c : sig.Sym) (t : Fin (sig.places c) → Term sig X) :
    Term.app c t = t (0 : Fin 2) ⬝ t (1 : Fin 2) :=
  congrArg (Term.app (σ := sig) ()) (funext fun i : Fin 2 => by fin_cases i <;> rfl)

theorem mul_inj {t u t' u' : Term sig X} : t ⬝ u = t' ⬝ u' ↔ t = t' ∧ u = u' := by
  constructor
  · intro h
    have h' := eq_of_heq (Term.app.inj h).2
    exact ⟨congrFun h' (0 : Fin 2), congrFun h' (1 : Fin 2)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem var_ne_mul (x : X) (t u : Term sig X) : Term.var x ≠ t ⬝ u := fun h => by cases h

/-- Every term is a letter or a product of two terms. -/
theorem term_induction {P : Term sig X → Prop} (letter : ∀ x, P (.var x))
    (product : ∀ t u, P t → P u → P (t ⬝ u)) (t : Term sig X) : P t := by
  induction t with
  | var x => exact letter x
  | app c t ih => rw [mul_eta]; exact product _ _ (ih _) (ih _)

theorem subst_mul (τ : Subst sig X) (t u : Term sig X) : τ (t ⬝ u) = τ t ⬝ τ u :=
  (τ.map_op () ![t, u]).trans (mul_eta _ _)

/-- An algebra with one operation. -/
abbrev alg {A : Type v} (op : A → A → A) : Alg.{0, v} sig :=
  ⟨A, fun _ a => op (a (0 : Fin 2)) (a (1 : Fin 2))⟩

/-- The law `x(yz) = (xy)z`, with all terms inserted for `x`, `y`, `z`. -/
def assocLaw (X : Type) : Set (Term sig X × Term sig X) :=
  {e | ∃ p q r, e = (p ⬝ (q ⬝ r), p ⬝ q ⬝ r)}

/-- What one step with `x(yz) = (xy)z` can do: change the whole term from left to right or from right to
left, or change one of the two factors. -/
theorem step_iff (t u : Term sig X) : Step (assocLaw X) t u ↔
    (∃ p q r, t = p ⬝ (q ⬝ r) ∧ u = p ⬝ q ⬝ r) ∨ (∃ p q r, t = p ⬝ q ⬝ r ∧ u = p ⬝ (q ⬝ r)) ∨
      (∃ p p' q, t = p ⬝ q ∧ u = p' ⬝ q ∧ Step (assocLaw X) p p') ∨
      ∃ p q q', t = p ⬝ q ∧ u = p ⬝ q' ∧ Step (assocLaw X) q q' := by
  constructor
  · intro h
    cases h with
    | whole τ h =>
      rcases h with ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
      · exact .inl ⟨τ p, τ q, τ r, by simp only [subst_mul], by simp only [subst_mul]⟩
      · exact .inr (.inl ⟨τ p, τ q, τ r, by simp only [subst_mul], by simp only [subst_mul]⟩)
    | inside c i d h =>
      rw [mul_eta, mul_eta]
      change Fin 2 at i
      fin_cases i
      · exact .inr (.inr (.inl ⟨_, _, d (1 : Fin 2), rfl, rfl, h⟩))
      · exact .inr (.inr (.inr ⟨d (0 : Fin 2), _, _, rfl, rfl, h⟩))
  · have whole : ∀ {p q : Term sig X}, (p, q) ∈ assocLaw X ∨ (q, p) ∈ assocLaw X →
        Step (assocLaw X) p q := fun h => .whole (idHom (T sig X)) h
    rintro (⟨p, q, r, rfl, rfl⟩ | ⟨p, q, r, rfl, rfl⟩ | ⟨p, p', q, rfl, rfl, h⟩ |
      ⟨p, q, q', rfl, rfl, h⟩)
    · exact whole (.inl ⟨p, q, r, rfl⟩)
    · exact whole (.inr ⟨p, q, r, rfl⟩)
    · have e : ∀ w, w ⬝ q = .app (σ := sig) () (Function.update ![p, q] (0 : Fin 2) w) := fun w =>
        (mul_eta (X := X) () (Function.update ![p, q] (0 : Fin 2) w)).symm
      rw [e, e]
      exact .inside (σ := sig) () (0 : Fin 2) ![p, q] h
    · have e : ∀ w, p ⬝ w = .app (σ := sig) () (Function.update ![p, q] (1 : Fin 2) w) := fun w =>
        (mul_eta (X := X) () (Function.update ![p, q] (1 : Fin 2) w)).symm
      rw [e, e]
      exact .inside (σ := sig) () (1 : Fin 2) ![p, q] h

theorem step_letter (x : X) (u : Term sig X) : ¬ Step (assocLaw X) (.var x) u := by
  rw [step_iff]
  rintro (⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩) <;>
    exact var_ne_mul _ _ _ h

/-- In a product of two factors one can change the whole term, or a factor. -/
theorem step_mul (t s u : Term sig X) : Step (assocLaw X) (t ⬝ s) u ↔
    (∃ q r, s = q ⬝ r ∧ u = t ⬝ q ⬝ r) ∨ (∃ p q, t = p ⬝ q ∧ u = p ⬝ (q ⬝ s)) ∨
      (∃ t', u = t' ⬝ s ∧ Step (assocLaw X) t t') ∨
      ∃ s', u = t ⬝ s' ∧ Step (assocLaw X) s s' := by
  rw [step_iff]
  constructor
  · rintro (⟨p, q, r, h, rfl⟩ | ⟨p, q, r, h, rfl⟩ | ⟨p, p', q, h, rfl, h'⟩ | ⟨p, q, q', h, rfl, h'⟩) <;>
      obtain ⟨rfl, rfl⟩ := mul_inj.1 h
    · exact .inl ⟨q, r, rfl, rfl⟩
    · exact .inr (.inl ⟨p, q, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨p', rfl, h'⟩))
    · exact .inr (.inr (.inr ⟨q', rfl, h'⟩))
  · rintro (⟨q, r, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩ | ⟨t', rfl, h⟩ | ⟨s', rfl, h⟩)
    · exact .inl ⟨_, _, _, rfl, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl, h⟩))
    · exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, h⟩))

/-- Two letters: nothing can be done. -/
theorem step_two (x y : X) (u : Term sig X) : ¬ Step (assocLaw X) (.var x ⬝ .var y) u := by
  rw [step_mul]
  rintro (⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩)
  · exact var_ne_mul _ _ _ h
  · exact var_ne_mul _ _ _ h
  · exact step_letter _ _ h
  · exact step_letter _ _ h

/-- The letters of a term from left to right. -/
def letters (t : Term sig X) : List X := value (A := alg fun v w : List X => v ++ w) (fun x => [x]) t

theorem letters_mul (t u : Term sig X) : letters (t ⬝ u) = letters t ++ letters u := rfl

theorem letters_ne_nil (t : Term sig X) : letters t ≠ [] := by
  induction t using term_induction with
  | letter x => exact List.cons_ne_nil _ _
  | product t u ht _ => rw [letters_mul]; simp [ht]

theorem letters_one {t : Term sig X} {x : X} (h : letters t = [x]) : t = .var x := by
  induction t using term_induction with
  | letter y => rw [show y = x from List.singleton_inj.1 h]
  | product t u _ _ =>
    rw [letters_mul, List.append_eq_singleton_iff] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> exact absurd h (letters_ne_nil _)

theorem split_two {v w : List X} {x y : X} (hv : v ≠ []) (hw : w ≠ []) (h : v ++ w = [x, y]) :
    v = [x] ∧ w = [y] := by
  rcases v with _ | ⟨p, _ | ⟨q, v⟩⟩ <;> simp_all

theorem split_three {v w : List X} {x y z : X} (hv : v ≠ []) (hw : w ≠ [])
    (h : v ++ w = [x, y, z]) : (v = [x] ∧ w = [y, z]) ∨ (v = [x, y] ∧ w = [z]) := by
  rcases v with _ | ⟨p, _ | ⟨q, _ | ⟨r, v⟩⟩⟩ <;> simp_all

theorem split_four {v w : List X} {x y z t : X} (hv : v ≠ []) (hw : w ≠ [])
    (h : v ++ w = [x, y, z, t]) :
    (v = [x] ∧ w = [y, z, t]) ∨ (v = [x, y] ∧ w = [z, t]) ∨ (v = [x, y, z] ∧ w = [t]) := by
  rcases v with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, v⟩⟩⟩⟩ <;> simp_all

theorem letters_two {t : Term sig X} {x y : X} (h : letters t = [x, y]) :
    t = .var x ⬝ .var y := by
  induction t using term_induction with
  | letter z => exact absurd (congrArg List.length h) (by change 1 ≠ 2; decide)
  | product t u _ _ =>
    obtain ⟨h1, h2⟩ := split_two (letters_ne_nil t) (letters_ne_nil u) h
    rw [letters_one h1, letters_one h2]

theorem letters_three {t : Term sig X} {x y z : X} (h : letters t = [x, y, z]) :
    t = .var x ⬝ .var y ⬝ .var z ∨ t = .var x ⬝ (.var y ⬝ .var z) := by
  induction t using term_induction with
  | letter z => exact absurd (congrArg List.length h) (by change 1 ≠ 3; decide)
  | product t u _ _ =>
    rcases split_three (letters_ne_nil t) (letters_ne_nil u) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr (by rw [letters_one h1, letters_two h2])
    · exact .inl (by rw [letters_two h1, letters_one h2])

/-- A chain that uses only the associative law does not change the order of the letters. -/
theorem letters_of_derives {t u : Term sig X} (h : Derives (assocLaw X) t u) :
    letters t = letters u := by
  refine sound h (A := alg fun v w : List X => v ++ w) ?_ fun x => [x]
  rintro _ _ ⟨p, q, r, h⟩ a
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
  exact (List.append_assoc _ _ _).symm

/-- Three letters: there is one step, to the other term. -/
theorem step_left (x y z : X) (u : Term sig X) :
    Step (assocLaw X) (.var x ⬝ .var y ⬝ .var z) u ↔ u = .var x ⬝ (.var y ⬝ .var z) := by
  rw [step_mul]
  constructor
  · rintro (⟨_, _, h, -⟩ | ⟨p, q, h, rfl⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩)
    · exact absurd h (var_ne_mul _ _ _)
    · obtain ⟨rfl, rfl⟩ := mul_inj.1 h; rfl
    · exact absurd h (step_two _ _ _)
    · exact absurd h (step_letter _ _)
  · rintro rfl
    exact .inr (.inl ⟨_, _, rfl, rfl⟩)

theorem step_right (x y z : X) (u : Term sig X) :
    Step (assocLaw X) (.var x ⬝ (.var y ⬝ .var z)) u ↔ u = .var x ⬝ .var y ⬝ .var z := by
  rw [step_mul]
  constructor
  · rintro (⟨q, r, h, rfl⟩ | ⟨_, _, h, -⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩)
    · obtain ⟨rfl, rfl⟩ := mul_inj.1 h; rfl
    · exact absurd h (var_ne_mul _ _ _)
    · exact absurd h (step_letter _ _)
    · exact absurd h (step_two _ _ _)
  · rintro rfl
    exact .inl ⟨_, _, rfl, rfl⟩

end terms

/-! ### Step by step -/

local infixl:70 " ⬝ " => mul

/-- The products of the letters `a`, `b`, `c`, `d`. -/
abbrev Tm := Term sig (Fin 4)

/-- The letter `a`. -/
def a : Tm := .var 0
/-- The letter `b`. -/
def b : Tm := .var 1
/-- The letter `c`. -/
def c : Tm := .var 2
/-- The letter `d`. -/
def d : Tm := .var 3

/-- The five terms with the letters `a, b, c, d` in this order, along the pentagon. -/
def corner : Fin 5 → Tm :=
  ![a ⬝ b ⬝ c ⬝ d, a ⬝ b ⬝ (c ⬝ d), a ⬝ (b ⬝ (c ⬝ d)), a ⬝ (b ⬝ c ⬝ d), a ⬝ (b ⬝ c) ⬝ d]

theorem corner_injective : Function.Injective corner := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso; revert h; simp [corner, mul_inj, a, b, c, d, var_ne_mul, (var_ne_mul _ _ _).symm])

/-- One step goes from each corner exactly to its two neighbours. -/
theorem step_corner (i : Fin 5) (u : Tm) :
    Step (assocLaw _) (corner i) u ↔ u = corner (i + 1) ∨ u = corner (i - 1) := by
  fin_cases i
  · change Step _ (a ⬝ b ⬝ c ⬝ d) u ↔ u = a ⬝ b ⬝ (c ⬝ d) ∨ u = a ⬝ (b ⬝ c) ⬝ d
    simp [step_mul, step_letter, mul_inj, a, b, c, d, var_ne_mul]
  · change Step _ (a ⬝ b ⬝ (c ⬝ d)) u ↔ u = a ⬝ (b ⬝ (c ⬝ d)) ∨ u = a ⬝ b ⬝ c ⬝ d
    simp [step_mul, step_letter, mul_inj, a, b, c, d, var_ne_mul, or_comm]
  · change Step _ (a ⬝ (b ⬝ (c ⬝ d))) u ↔ u = a ⬝ (b ⬝ c ⬝ d) ∨ u = a ⬝ b ⬝ (c ⬝ d)
    simp [step_mul, step_letter, mul_inj, a, b, c, d, var_ne_mul, or_comm]
  · change Step _ (a ⬝ (b ⬝ c ⬝ d)) u ↔ u = a ⬝ (b ⬝ c) ⬝ d ∨ u = a ⬝ (b ⬝ (c ⬝ d))
    simp [step_mul, step_letter, mul_inj, a, b, c, d, var_ne_mul]
  · change Step _ (a ⬝ (b ⬝ c) ⬝ d) u ↔ u = a ⬝ b ⬝ c ⬝ d ∨ u = a ⬝ (b ⬝ c ⬝ d)
    simp [step_mul, step_letter, mul_inj, a, b, c, d, var_ne_mul, or_comm]

/-- The terms with the letters `a, b, c, d` in this order are the five corners. -/
theorem letters_iff_corner (t : Tm) : letters t = [0, 1, 2, 3] ↔ ∃ i, t = corner i := by
  constructor
  · intro h
    induction t using term_induction with
    | letter z => exact absurd (congrArg List.length h) (by change 1 ≠ 4; decide)
    | product t u _ _ =>
      rcases split_four (letters_ne_nil t) (letters_ne_nil u) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases letters_three h2 with h2 | h2
        · exact ⟨3, by rw [letters_one h1, h2]; rfl⟩
        · exact ⟨2, by rw [letters_one h1, h2]; rfl⟩
      · exact ⟨1, by rw [letters_two h1, letters_two h2]; rfl⟩
      · rcases letters_three h1 with h1 | h1
        · exact ⟨0, by rw [letters_one h2, h1]; rfl⟩
        · exact ⟨4, by rw [letters_one h2, h1]; rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> rfl

/-- There are `k` steps with the associative law that lead from `t` to `u`. -/
def Walk (k : ℕ) (t u : Tm) : Prop :=
  ∃ w : ℕ → Tm, w 0 = t ∧ w k = u ∧ ∀ j < k, Step (assocLaw _) (w j) (w (j + 1))

/-- The smallest number of steps from `t` to `u` is `n`. -/
def Distance (t u : Tm) (n : ℕ) : Prop := IsLeast {k | Walk k t u} n

theorem distance_zero (t : Tm) : Distance t t 0 :=
  ⟨⟨fun _ => t, rfl, rfl, by simp⟩, fun _ _ => Nat.zero_le _⟩

theorem distance_one {t u : Tm} (h : Step (assocLaw _) t u) (ne : t ≠ u) : Distance t u 1 := by
  refine ⟨⟨fun j => if j = 0 then t else u, rfl, rfl, fun j hj => ?_⟩, fun k hk => ?_⟩
  · obtain rfl : j = 0 := by omega
    exact h
  · rcases Nat.eq_zero_or_pos k with rfl | hk'
    · obtain ⟨w, h0, h1, -⟩ := hk
      exact absurd (h0.symm.trans h1) ne
    · exact hk'

theorem distance_two {t s u : Tm} (h : Step (assocLaw _) t s) (h' : Step (assocLaw _) s u)
    (ne : t ≠ u) (no : ¬ Step (assocLaw _) t u) : Distance t u 2 := by
  refine ⟨⟨fun j => if j = 0 then t else if j = 1 then s else u, rfl, rfl, fun j hj => ?_⟩,
    fun k hk => ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact h
    · exact h'
  · obtain ⟨w, h0, h1, hw⟩ := hk
    by_contra lt
    obtain rfl | rfl : k = 0 ∨ k = 1 := by simp only [not_le] at lt; omega
    · exact ne (h0.symm.trans h1)
    · exact no (h0 ▸ h1 ▸ hw 0 (by omega))

/-- Neighbours in the pentagon have distance `1`, and other different corners have distance `2`. -/
theorem distance_corner (i j : Fin 5) : Distance (corner i) (corner j)
    (if j = i then 0 else if j = i + 1 ∨ j = i - 1 then 1 else 2) := by
  have st : ∀ i j, Step (assocLaw _) (corner i) (corner j) ↔ j = i + 1 ∨ j = i - 1 := fun i j => by
    rw [step_corner, corner_injective.eq_iff, corner_injective.eq_iff]
  have ne : ∀ {i j}, j ≠ i → corner i ≠ corner j := fun h e => h (corner_injective e).symm
  split_ifs with h h'
  · rw [h]; exact distance_zero _
  · exact distance_one ((st i j).2 h') (ne h)
  · obtain ⟨k, h1, h2⟩ : ∃ k, (k = i + 1 ∨ k = i - 1) ∧ (j = k + 1 ∨ j = k - 1) := by
      revert i j; decide
    exact distance_two ((st i k).2 h1) ((st k j).2 h2) (ne h) fun e => h' ((st i j).1 e)

theorem chain_corner (i j : Fin 5) : Chain (assocLaw _) (corner i) (corner j) := by
  obtain ⟨⟨w, h⟩, -⟩ := distance_corner i j
  exact ⟨_, w, h⟩

/-- Drill `dev.alg.laws.derivation.rock-scissors-paper/one-step-away`. -/
theorem one_step_away :
    -- the five options
    (Step (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ (b ⬝ (c ⬝ d))) ∧
      Step (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ b ⬝ c ⬝ d) ∧
      ¬ Step (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ (b ⬝ c ⬝ d)) ∧
      ¬ Step (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ (b ⬝ c) ⬝ d) ∧
      ¬ Step (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ b ⬝ (d ⬝ c))) ∧
    -- no other term arises in one step
    (∀ u, Step (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) u → u = a ⬝ (b ⬝ (c ⬝ d)) ∨ u = a ⬝ b ⬝ c ⬝ d) ∧
    -- what is inserted: `a`, `b`, `cd` from right to left, and `ab`, `c`, `d` from left to right
    ((a ⬝ (b ⬝ (c ⬝ d)), a ⬝ b ⬝ (c ⬝ d)) ∈ assocLaw _ ∧
      (a ⬝ b ⬝ (c ⬝ d), a ⬝ b ⬝ c ⬝ d) ∈ assocLaw _) ∧
    -- nothing can be done in the parts `ab` and `cd`
    (∀ u, ¬ Step (assocLaw _) (a ⬝ b) u ∧ ¬ Step (assocLaw _) (c ⬝ d) u) ∧
    -- the third and the fourth term need two steps
    (Distance (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ (b ⬝ c ⬝ d)) 2 ∧
      Distance (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ (b ⬝ c) ⬝ d) 2) ∧
    -- the law never changes the order of the letters, so the last term is not reached at all
    (∀ t u : Tm, Chain (assocLaw _) t u → letters t = letters u) ∧
      ¬ Chain (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ b ⬝ (d ⬝ c)) := by
  have order : ∀ t u : Tm, Chain (assocLaw _) t u → letters t = letters u :=
    fun t u h => letters_of_derives h.derives
  have last : ¬ Chain (assocLaw _) (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ b ⬝ (d ⬝ c)) := fun h =>
    absurd (order _ _ h) (by change ([0, 1, 2, 3] : List (Fin 4)) ≠ [0, 1, 3, 2]; decide)
  have far : ∀ j : Fin 5, j ≠ 2 → j ≠ 0 → ¬ Step (assocLaw _) (corner 1) (corner j) := by
    intro j h2 h0 h
    rcases (step_corner 1 _).1 h with h | h
    · exact h2 (corner_injective h)
    · exact h0 (corner_injective h)
  exact ⟨⟨(step_corner 1 _).2 (.inl rfl), (step_corner 1 _).2 (.inr rfl),
    far 3 (by decide) (by decide), far 4 (by decide) (by decide), fun h => last h.chain⟩,
    fun u => (step_corner 1 u).1, ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩,
    fun u => ⟨step_two _ _ u, step_two _ _ u⟩, ⟨distance_corner 1 3, distance_corner 1 4⟩, order, last⟩

/-- Drill `dev.alg.laws.derivation.rock-scissors-paper/how-many-steps`. The numbers are 2, 1, 2. -/
theorem how_many_steps :
    (Distance (a ⬝ b ⬝ c ⬝ d) (a ⬝ (b ⬝ (c ⬝ d))) 2 ∧
      Distance (a ⬝ (b ⬝ c) ⬝ d) (a ⬝ (b ⬝ c ⬝ d)) 1 ∧
      Distance (a ⬝ b ⬝ (c ⬝ d)) (a ⬝ (b ⬝ c) ⬝ d) 2) ∧
    -- there are five terms with the letters `a, b, c, d` in this order
    ((∀ t : Tm, letters t = [0, 1, 2, 3] ↔ t = a ⬝ b ⬝ c ⬝ d ∨ t = a ⬝ b ⬝ (c ⬝ d) ∨
        t = a ⬝ (b ⬝ (c ⬝ d)) ∨ t = a ⬝ (b ⬝ c ⬝ d) ∨ t = a ⬝ (b ⬝ c) ⬝ d) ∧
      {t : Tm | letters t = [0, 1, 2, 3]}.ncard = 5) ∧
    -- `corner` lists them in the order of the explanation, and the steps from each of them lead
    -- exactly to the one before and the one after, where the first comes after the last
    (corner = ![a ⬝ b ⬝ c ⬝ d, a ⬝ b ⬝ (c ⬝ d), a ⬝ (b ⬝ (c ⬝ d)), a ⬝ (b ⬝ c ⬝ d),
        a ⬝ (b ⬝ c) ⬝ d] ∧ Function.Injective corner ∧
      ∀ i u, Step (assocLaw _) (corner i) u ↔ u = corner (i + 1) ∨ u = corner (i - 1)) ∧
    -- two of them are never more than two steps apart
    ∀ i j, ∃ n ≤ 2, Distance (corner i) (corner j) n := by
  refine ⟨⟨distance_corner 0 2, distance_corner 4 3, distance_corner 1 4⟩, ⟨fun t => ?_, ?_⟩,
    ⟨rfl, corner_injective, step_corner⟩, fun i j => ⟨_, ?_, distance_corner i j⟩⟩
  · rw [letters_iff_corner]
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    rfl
  · have : {t : Tm | letters t = [0, 1, 2, 3]} = Set.range corner := by
      ext t
      exact (letters_iff_corner t).trans ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ corner_injective, Set.ncard_univ,
      Nat.card_fin]
  · split_ifs <;> omega

/-! ### Find an example -/

/-- The operation satisfies `(xy)z = x(yz)` and `xx = x`. -/
def Laws {A : Type u} (op : A → A → A) : Prop :=
  (∀ x y z, op (op x y) z = op x (op y z)) ∧ ∀ x, op x x = x

/-- The operation shows that `xy = yx` does not follow from the two laws: they hold, and `xy = yx`
fails. -/
def Shows {A : Type u} (op : A → A → A) : Prop := Laws op ∧ ¬ ∀ x y, op x y = op y x

/-- Drill `dev.alg.laws.derivation.rock-scissors-paper/must-it-be-commutative`. Options 0 and 2 show it,
options 1, 3 and 4 do not. In `Fin 2` the sum is taken modulo `2`. -/
theorem must_it_be_commutative :
    (Shows (fun x _ : Fin 2 => x) ∧ ¬ Shows (fun x y : Fin 2 => min x y) ∧
      Shows (fun _ y : Fin 2 => y) ∧ ¬ Shows (fun x y : Fin 2 => x + y) ∧
      ¬ Shows (fun _ _ : Fin 2 => (0 : Fin 2))) ∧
    (∀ x y : Fin 2, ((x + y : Fin 2) : ℕ) = ((x : ℕ) + y) % 2) ∧
    -- first factor: both sides of the first law are `x`, and `0 · 1 = 0`, `1 · 0 = 1`
    (∀ op : Fin 2 → Fin 2 → Fin 2, (∀ x y, op x y = x) →
      (∀ x y z, op (op x y) z = x ∧ op x (op y z) = x) ∧ op 0 1 = 0 ∧ op 1 0 = 1) ∧
    -- second factor: both sides are `z`, and `0 · 1 = 1`, `1 · 0 = 0`
    (∀ op : Fin 2 → Fin 2 → Fin 2, (∀ x y, op x y = y) →
      (∀ x y z, op (op x y) z = z ∧ op x (op y z) = z) ∧ op 0 1 = 1 ∧ op 1 0 = 0) ∧
    -- the other three are commutative
    (∀ x y : Fin 2, min x y = min y x) ∧ (∀ x y : Fin 2, x + y = y + x) := by
  refine ⟨⟨⟨⟨fun _ _ _ => rfl, fun _ => rfl⟩, by decide⟩, fun h => h.2 (by decide),
    ⟨⟨fun _ _ _ => rfl, fun _ => rfl⟩, by decide⟩, fun h => h.2 (by decide),
    fun h => h.2 fun _ _ => rfl⟩, fun x y => Fin.val_add x y, fun op h => ?_, fun op h => ?_,
    by decide, by decide⟩
  · exact ⟨fun x y z => by simp only [h, and_self], h _ _, h _ _⟩
  · exact ⟨fun x y z => by simp only [h, and_self], h _ _, h _ _⟩

/-- Drill `dev.alg.laws.derivation.rock-scissors-paper/what-follows-for-words`. Words are bracketed from
the left; by the first law the brackets do not matter. Options 0, 2 and 4 hold for every operation with
the two laws, options 1 and 3 do not. -/
theorem what_follows_for_words :
    (∀ (A : Type u) (op : A → A → A), Laws op → ∀ x y z,
      op (op (op x y) x) y = op x y ∧ op (op (op x y) y) z = op (op x y) z ∧
        op (op (op x y) y) x = op (op x y) x) ∧
    (¬ ∀ (A : Type) (op : A → A → A), Laws op → ∀ x y, op (op x y) x = op x y) ∧
    (¬ ∀ (A : Type) (op : A → A → A), Laws op → ∀ x y, op (op x y) x = x) ∧
    -- the reasons: `xyxy` is the product of `xy` with itself, and `xyy = xy`
    (∀ (A : Type u) (op : A → A → A), Laws op → ∀ x y,
      op (op (op x y) x) y = op (op x y) (op x y) ∧ op (op x y) y = op x y) ∧
    -- second factor, on any set: the laws hold, `xyx = x` and `xy = y`; so with two different
    -- elements the second equation fails
    (∀ (A : Type u) (op : A → A → A), (∀ x y, op x y = y) → Laws op ∧
      ∀ x y, op (op x y) x = x ∧ op x y = y ∧ (x ≠ y → op (op x y) x ≠ op x y)) ∧
    -- the smaller of two numbers: the laws hold, and with `x = 1`, `y = 0` the left side is `0`
    Laws (fun x y : ℕ => min x y) ∧ min (min 1 0) 1 = 0 ∧ min (min 1 0) 1 ≠ 1 := by
  have second : ∀ (A : Type u) (op : A → A → A), (∀ x y, op x y = y) → Laws op ∧
      ∀ x y, op (op x y) x = x ∧ op x y = y ∧ (x ≠ y → op (op x y) x ≠ op x y) :=
    fun A op h => ⟨⟨fun x y z => by simp only [h], fun x => h _ _⟩,
      fun x y => ⟨h _ _, h _ _, fun ne => by rw [h, h]; exact ne⟩⟩
  have smaller : Laws (fun x y : ℕ => min x y) := ⟨min_assoc, min_self⟩
  have reasons : ∀ (A : Type u) (op : A → A → A), Laws op → ∀ x y,
      op (op (op x y) x) y = op (op x y) (op x y) ∧ op (op x y) y = op x y :=
    fun A op h x y => ⟨h.1 _ _ _, by rw [h.1, h.2]⟩
  refine ⟨fun A op h x y z => ?_, fun h => ?_, fun h => ?_, reasons, second, smaller, rfl, by decide⟩
  · obtain ⟨h1, h2⟩ := reasons A op h x y
    exact ⟨h1.trans (h.2 _), by rw [h2], by rw [h2]⟩
  · exact absurd (h Bool (fun _ y => y) ⟨fun _ _ _ => rfl, fun _ => rfl⟩ true false) (by decide)
  · exact absurd (h ℕ _ smaller 1 0) (by decide)

/-! ### A derivation or an example -/

/-- Drill `dev.alg.laws.derivation.rock-scissors-paper/what-is-a-refutation`. `E` is any set of equations
between terms of any signature, and `Chain E p q` says that there is a derivation. The facts of the
options 0 and 3 exclude one. Those of the options 1 and 4 do not: there is a derivation in an example
where they hold. Option 2 is not a statement about `E` and is left to judgement. -/
theorem what_is_a_refutation :
    -- options 0 and 3
    (∀ (σ : Signature.{s}) (X : Type x) (E : Set (Term σ X × Term σ X)) (p q : Term σ X),
      ((∃ A : Alg.{s, v} σ, Model E A ∧ ∃ w : X → A, value w p ≠ value w q) → ¬ Chain E p q) ∧
      ((∃ A : Alg.{s, v} σ, Infinite A ∧ Model E A ∧ ¬ Holds A p q) → ¬ Chain E p q)) ∧
    -- options 1 and 4: with `E` consisting of `xy = yx` alone, this equation fails in some algebra,
    -- holds in every finite one in which `E` holds, and has a derivation
    (∃ (σ : Signature.{0}) (X : Type) (E : Set (Term σ X × Term σ X)) (p q : Term σ X),
      (∃ A : Alg.{0, 0} σ, ¬ Holds A p q) ∧
        (∀ A : Alg.{0, 0} σ, Finite A → Model E A → Holds A p q) ∧ Chain E p q) ∧
    -- a derivable equation holds in every algebra with `E`, for every choice of values
    (∀ (σ : Signature.{s}) (X : Type x) (E : Set (Term σ X × Term σ X)) (p q : Term σ X),
      Chain E p q → ∀ A : Alg.{s, v} σ, Model E A → ∀ w : X → A, value w p = value w q) ∧
    -- an equation can hold in all finite algebras with `E` and fail in an infinite one; then there is
    -- no derivation
    ∃ (σ : Signature.{0}) (X : Type) (E : Set (Term σ X × Term σ X)) (p q : Term σ X),
      (∀ A : Alg.{0, 0} σ, Finite A → Model E A → Holds A p q) ∧
        (∃ A : Alg.{0, 0} σ, Infinite A ∧ Model E A ∧ ¬ Holds A p q) ∧ ¬ Chain E p q := by
  have holds : ∀ (σ : Signature.{s}) (X : Type x) (E : Set (Term σ X × Term σ X)) (p q : Term σ X),
      Chain E p q → ∀ A : Alg.{s, v} σ, Model E A → ∀ w : X → A, value w p = value w q :=
    fun σ X E p q h A hA => sound h.derives hA
  refine ⟨fun σ X E p q => ⟨?_, ?_⟩, ?_, holds, ?_⟩
  · rintro ⟨A, hA, w, ne⟩ h
    exact ne (holds σ X E p q h A hA w)
  · rintro ⟨A, -, hA, ne⟩ h
    exact ne (holds σ X E p q h A hA)
  · refine ⟨sig, Fin 4, {(a ⬝ b, b ⬝ a)}, a ⬝ b, b ⬝ a, ⟨alg fun x _ : Bool => x, fun h => ?_⟩,
      fun A _ hA => hA _ _ rfl, (derives_iff_chain _ _).1 (.given rfl)⟩
    exact Bool.noConfusion (show true = false from h ![true, false, true, true])
  · have fails : ¬ Holds JonssonTarski.naturals JonssonTarski.x JonssonTarski.y := fun h =>
      Nat.zero_ne_one (h ![(0 : ℕ), (1 : ℕ)])
    have model : Model JonssonTarski.identities JonssonTarski.naturals :=
      fun p q hp => JonssonTarski.naturals_mem (p, q) hp
    refine ⟨JonssonTarski.sig, Fin 2, JonssonTarski.identities, JonssonTarski.x, JonssonTarski.y,
      fun A fin hA w => ?_, ⟨JonssonTarski.naturals, inferInstanceAs (Infinite ℕ), model, fails⟩,
      fun h => fails (sound h.derives model)⟩
    by_contra ne
    exact (JonssonTarski.member_infinite (A := A) (fun p hp => hA p.1 p.2 hp)
      ⟨_, _, ne⟩).not_finite fin

/-! ### Terms up to the laws -/

section classes
variable {X : Type}

/-- The law `xy = x`, with all terms inserted. -/
def firstLaw (X : Type) : Set (Term sig X × Term sig X) := {e | ∃ p q, e = (p ⬝ q, p)}

/-- The law `xy = yx`, with all terms inserted. -/
def commLaw (X : Type) : Set (Term sig X × Term sig X) := {e | ∃ p q, e = (p ⬝ q, q ⬝ p)}

/-- The law `xx = x`, with all terms inserted. -/
def idemLaw (X : Type) : Set (Term sig X × Term sig X) := {e | ∃ p, e = (p ⬝ p, p)}

variable {E : Set (Term sig X × Term sig X)}

theorem congr_mul {t t' u u' : Term sig X} (h : Derives E t t') (k : Derives E u u') :
    Derives E (t ⬝ u) (t' ⬝ u') :=
  .op (σ := sig) () fun i : Fin 2 => by fin_cases i; exacts [h, k]

instance : Mul (Term sig X) := ⟨mul⟩

/-- Terms up to the laws can be multiplied. -/
def con (E : Set (Term sig X × Term sig X)) : Con (Term sig X) where
  r := Derives E
  iseqv := ⟨.refl, .symm, .trans⟩
  mul' h k := congr_mul h k

theorem con_eq {t u : Term sig X} : (t : (con E).Quotient) = u ↔ Derives E t u := Con.eq _

/-- With the associative law among the laws, the classes form a semigroup. -/
abbrev semigroup (h : assocLaw X ⊆ E) : Semigroup (con E).Quotient where
  mul_assoc x y z := by
    induction x using Con.induction_on with | _ x
    induction y using Con.induction_on with | _ y
    induction z using Con.induction_on with | _ z
    exact (con_eq.2 (.given (h ⟨x, y, z, rfl⟩))).symm

/-- How the classes are counted. Suppose that the laws hold for the operation `op` on `N`, that the
letters have the values `g`, and that each `n` in `N` is the value of a term `rep n`, where the letters
stand for themselves. If the product of `rep m` and `rep n` can be changed into `rep (op m n)`, then
each term can be changed into exactly one of the terms `rep n`. If moreover `I` is something that the
laws do not change and that tells the terms `rep n` apart, it decides which terms are the same. -/
theorem count {N : Type} {op : N → N → N} (g : X → N) (rep : N → Term sig X)
    (model : Model E (alg op)) (val : ∀ n, value (A := alg op) g (rep n) = n)
    (letter : ∀ x, rep (g x) = .var x) (prod : ∀ m n, Derives E (rep m ⬝ rep n) (rep (op m n)))
    {J : Type} (I : Term sig X → J) (inv : ∀ t u, Derives E t u → I t = I u)
    (apart : ∀ m n, I (rep m) = I (rep n) → m = n) :
    Nat.card (theta E).quotient = Nat.card N ∧ (∀ t, ∃! n, Derives E t (rep n)) ∧
      ∀ t u, Derives E t u ↔ I t = I u := by
  have normal : ∀ t, Derives E t (rep (value (A := alg op) g t)) := by
    intro t
    induction t using term_induction with
    | letter x => change Derives E _ (rep (g x)); rw [letter]; exact .refl _
    | product t u ht hu => exact (congr_mul ht hu).trans (prod _ _)
  have same : ∀ {t u}, Derives E t u → value (A := alg op) g t = value (A := alg op) g u :=
    fun h => sound h model g
  have unique : ∀ t, ∃! n, Derives E t (rep n) := fun t =>
    ⟨_, normal t, fun n hn => by rw [same hn, val]⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective (fun n => (theta E).proj (rep n)) ⟨?_, ?_⟩)).symm,
    unique, fun t u => ⟨inv t u, fun h => ?_⟩⟩
  · intro m n h
    have := same (((theta E).proj_eq _ _).1 h)
    rwa [val, val] at this
  · intro z
    obtain ⟨t, rfl⟩ := (theta E).proj_surjective z
    exact ⟨_, ((theta E).proj_eq _ _).2 (normal t).symm⟩
  · have e := apart _ _ (((inv _ _ (normal t)).symm.trans h).trans (inv _ _ (normal u)))
    exact (normal t).trans (e ▸ (normal u).symm)

theorem model_assoc {A : Type v} {op : A → A → A} (h : ∀ x y z, op (op x y) z = op x (op y z)) :
    Model (assocLaw X) (alg op) := by
  rintro _ _ ⟨p, q, r, e⟩ w
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
  exact (h _ _ _).symm

theorem model_first {A : Type v} {op : A → A → A} (h : ∀ x y, op x y = x) :
    Model (firstLaw X) (alg op) := by
  rintro _ _ ⟨p, q, e⟩ w
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
  exact h _ _

theorem model_comm {A : Type v} {op : A → A → A} (h : ∀ x y, op x y = op y x) :
    Model (commLaw X) (alg op) := by
  rintro _ _ ⟨p, q, e⟩ w
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
  exact h _ _

theorem model_idem {A : Type v} {op : A → A → A} (h : ∀ x, op x x = x) :
    Model (idemLaw X) (alg op) := by
  rintro _ _ ⟨p, e⟩ w
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
  exact h _

theorem model_union {F : Set (Term sig X × Term sig X)} {A : Alg.{0, v} sig} (h : Model E A)
    (h' : Model F A) : Model (E ∪ F) A := fun p q m => m.elim (h p q) (h' p q)

/-- The first letter of a term. -/
def firstLetter (t : Term sig X) : X := value (A := alg fun x _ : X => x) id t

/-- The last letter of a term. -/
def lastLetter (t : Term sig X) : X := value (A := alg fun _ y : X => y) id t

/-- The set of the letters of a term. -/
def letterSet [DecidableEq X] (t : Term sig X) : Finset X :=
  value (A := alg fun S T : Finset X => S ∪ T) (fun x => {x}) t

theorem firstLetter_eq (t : Term sig X) : (letters t).head? = some (firstLetter t) := by
  induction t using term_induction with
  | letter x => rfl
  | product t u ht _ => rw [letters_mul, List.head?_append, ht]; rfl

theorem lastLetter_eq (t : Term sig X) : (letters t).getLast? = some (lastLetter t) := by
  induction t using term_induction with
  | letter x => rfl
  | product t u _ hu => rw [letters_mul, List.getLast?_append, hu]; rfl

theorem letterSet_eq [DecidableEq X] (t : Term sig X) : letterSet t = (letters t).toFinset := by
  induction t using term_induction with
  | letter x => rfl
  | product t u ht hu =>
    rw [letters_mul, List.toFinset_append, ← ht, ← hu]; rfl

end classes

/-- The products of the letters `a` and `b`. -/
abbrev Two := Term sig (Fin 2)

/-- The letter `a` of these products. -/
def a' : Two := .var 0
/-- The letter `b` of these products. -/
def b' : Two := .var 1

/-- The laws of the first row. -/
abbrev rowOne : Set (Two × Two) := assocLaw _ ∪ firstLaw _
/-- The laws of the second row. -/
abbrev rowTwo : Set (Two × Two) := assocLaw _ ∪ commLaw _ ∪ idemLaw _
/-- The laws of the third row. -/
abbrev rowThree : Set (Two × Two) := assocLaw _ ∪ idemLaw _

theorem row_one : Nat.card (theta rowOne).quotient = 2 ∧
    (∀ t, ∃! n, Derives rowOne t (![a', b'] n)) ∧
    ∀ t u, Derives rowOne t u ↔ firstLetter t = firstLetter u := by
  have model : ∀ {A : Type}, Model rowOne (alg fun x _ : A => x) :=
    model_union (model_assoc fun _ _ _ => rfl) (model_first fun _ _ => rfl)
  have h := count (E := rowOne) (op := fun x _ : Fin 2 => x) id ![a', b'] model
    (by intro n; fin_cases n <;> rfl) (by intro n; fin_cases n <;> rfl)
    (fun m n => .given (.inr ⟨_, _, rfl⟩)) firstLetter (fun t u h => sound h model id)
    (by decide)
  rwa [Nat.card_fin] at h

/-- The product of the three classes `a`, `b`, `ab`. -/
def opTwo (m n : Fin 3) : Fin 3 := if m = n then m else 2

theorem row_two : Nat.card (theta rowTwo).quotient = 3 ∧
    (∀ t, ∃! n, Derives rowTwo t (![a', b', a' ⬝ b'] n)) ∧
    ∀ t u, Derives rowTwo t u ↔ letterSet t = letterSet u := by
  have prod : ∀ m n : Fin 3, Derives rowTwo (![a', b', a' ⬝ b'] m ⬝ ![a', b', a' ⬝ b'] n)
      (![a', b', a' ⬝ b'] (opTwo m n)) := by
    let _ : Semigroup (con rowTwo).Quotient := semigroup fun _ h => .inl (.inl h)
    have comm : ∀ x y : (con rowTwo).Quotient, x * y = y * x := by
      intro x y
      induction x using Con.induction_on with | _ x
      induction y using Con.induction_on with | _ y
      exact con_eq.2 (.given (.inl (.inr ⟨x, y, rfl⟩)))
    have idem : ∀ x : (con rowTwo).Quotient, x * x = x := by
      intro x
      induction x using Con.induction_on with | _ x
      exact con_eq.2 (.given (.inr ⟨x, rfl⟩))
    have idem' : ∀ x y : (con rowTwo).Quotient, x * (x * y) = x * y := fun x y => by
      rw [← mul_assoc, idem]
    have back : ∀ x y : (con rowTwo).Quotient, x * (y * x) = y * x := fun x y => by
      rw [comm y x, idem']
    have key : ∀ (x y : (con rowTwo).Quotient) (m n : Fin 3),
        ![x, y, x * y] m * ![x, y, x * y] n = ![x, y, x * y] (opTwo m n) := by
      intro x y m n
      fin_cases m <;> fin_cases n <;>
        simp [opTwo, mul_assoc, idem, idem', back, comm y x]
    intro m n
    have val : ∀ n : Fin 3, ((![a', b', a' ⬝ b'] n : Two) : (con rowTwo).Quotient) =
        ![(a' : (con rowTwo).Quotient), b', a' * b'] n := by
      intro n; fin_cases n <;> rfl
    refine con_eq.1 ?_
    rw [val, ← key, ← val, ← val]
    rfl
  have h := count (E := rowTwo) (op := opTwo) ![0, 1] ![a', b', a' ⬝ b']
    (model_union (model_union (model_assoc (by decide)) (model_comm (by decide)))
      (model_idem (by decide)))
    (by intro n; fin_cases n <;> rfl) (by intro n; fin_cases n <;> rfl) prod letterSet
    (fun t u h => sound h (model_union (model_union (model_assoc Finset.union_assoc)
      (model_comm Finset.union_comm)) (model_idem Finset.union_self)) _)
    (by decide)
  rwa [Nat.card_fin] at h

/-- The six words that are left in the third row. -/
def six : Fin 6 → Two := ![a', b', a' ⬝ b', b' ⬝ a', a' ⬝ b' ⬝ a', b' ⬝ a' ⬝ b']

/-- The products of the six words, by their places in the list. -/
def opSix (m n : Fin 6) : Fin 6 :=
  ![![0, 2, 2, 4, 4, 2], ![3, 1, 5, 3, 3, 5], ![4, 2, 2, 4, 4, 2], ![3, 5, 5, 3, 3, 5],
    ![4, 2, 2, 4, 4, 2], ![3, 5, 5, 3, 3, 5]] m n

theorem row_three : Nat.card (theta rowThree).quotient = 6 ∧
    (∀ t, ∃! n, Derives rowThree t (six n)) ∧
    ∀ t u, Derives rowThree t u ↔
      (firstLetter t, lastLetter t, letterSet t) = (firstLetter u, lastLetter u, letterSet u) := by
  have prod : ∀ m n : Fin 6, Derives rowThree (six m ⬝ six n) (six (opSix m n)) := by
    let _ : Semigroup (con rowThree).Quotient := semigroup fun _ h => .inl h
    have idem : ∀ x : (con rowThree).Quotient, x * x = x := by
      intro x
      induction x using Con.induction_on with | _ x
      exact con_eq.2 (.given (.inr ⟨x, rfl⟩))
    have idem' : ∀ x y : (con rowThree).Quotient, x * (x * y) = x * y := fun x y => by
      rw [← mul_assoc, idem]
    have pair : ∀ x y : (con rowThree).Quotient, x * (y * (x * y)) = x * y := fun x y => by
      rw [← mul_assoc, idem]
    have key : ∀ (x y : (con rowThree).Quotient) (m n : Fin 6),
        ![x, y, x * y, y * x, x * y * x, y * x * y] m *
          ![x, y, x * y, y * x, x * y * x, y * x * y] n =
            ![x, y, x * y, y * x, x * y * x, y * x * y] (opSix m n) := by
      intro x y m n
      fin_cases m <;> fin_cases n <;> simp [opSix, mul_assoc, idem, idem', pair]
    intro m n
    have val : ∀ n : Fin 6, ((six n : Two) : (con rowThree).Quotient) =
        ![(a' : (con rowThree).Quotient), b', a' * b', b' * a', a' * b' * a', b' * a' * b'] n := by
      intro n; fin_cases n <;> rfl
    refine con_eq.1 ?_
    rw [val, ← key, ← val, ← val]
    rfl
  have h := count (E := rowThree) (op := opSix) ![0, 1] six
    (model_union (model_assoc (by decide)) (model_idem (by decide)))
    (by intro n; fin_cases n <;> rfl) (by intro n; fin_cases n <;> rfl) prod
    (fun t => (firstLetter t, lastLetter t, letterSet t))
    (fun t u h => by
      have h1 : firstLetter t = firstLetter u :=
        sound h (model_union (model_assoc fun _ _ _ => rfl) (model_idem fun _ => rfl)) _
      have h2 : lastLetter t = lastLetter u :=
        sound h (model_union (model_assoc fun _ _ _ => rfl) (model_idem fun _ => rfl)) _
      have h3 : letterSet t = letterSet u :=
        sound h (model_union (model_assoc Finset.union_assoc) (model_idem Finset.union_self)) _
      rw [h1, h2, h3])
    (by decide)
  rwa [Nat.card_fin] at h

/-- Drill `dev.alg.laws.derivation.rock-scissors-paper/terms-up-to-the-laws`. The terms over the letters
`a`, `b` are all products of these letters with any brackets, `Chain E t u` says that `t` can be changed
into `u` by the laws `E`, and `theta E` is the relation that counts such terms as the same. The numbers
are 2, 3, 6. -/
theorem terms_up_to_the_laws :
    -- the relation is the one of the question
    (∀ (E : Set (Two × Two)) (t u : Two),
      (theta E).proj t = (theta E).proj u ↔ Chain E t u) ∧
    (Nat.card (theta rowOne).quotient = 2 ∧ Nat.card (theta rowTwo).quotient = 3 ∧
      Nat.card (theta rowThree).quotient = 6) ∧
    -- first row: each product becomes its first letter, and exactly one of `a`, `b`
    ((∀ t : Two, Chain rowOne t (.var (firstLetter t))) ∧
      ∀ t u : Two, Chain rowOne t u ↔ firstLetter t = firstLetter u) ∧
    -- second row: one only sees which letters occur
    (∀ t u : Two, Chain rowTwo t u ↔ (letters t).toFinset = (letters u).toFinset) ∧
    -- third row: each product becomes exactly one of `a, b, ab, ba, aba, bab`, and `abab` becomes `ab`
    ((∀ t : Two, ∃! n, Chain rowThree t
        (![a', b', a' ⬝ b', b' ⬝ a', a' ⬝ b' ⬝ a', b' ⬝ a' ⬝ b'] n)) ∧
      Chain rowThree (a' ⬝ b' ⬝ a' ⬝ b') (a' ⬝ b')) ∧
    -- the pairs with `(u, v)(u', v') = (u, v')`: the laws hold on every set of pairs, and if each
    -- letter `x` goes to `(x, x)`, the value of a product is its first and its last letter
    ((∀ U V : Type u, Laws fun p q : U × V => (p.1, q.2)) ∧
      ∀ t : Two, value (A := alg fun p q : Fin 2 × Fin 2 => (p.1, q.2)) (fun x => (x, x)) t =
        (firstLetter t, lastLetter t)) ∧
    -- the laws of the third row change neither the first nor the last letter nor the set of the
    -- letters, and these three decide
    (∀ t u : Two, Chain rowThree t u ↔ (letters t).head? = (letters u).head? ∧
      (letters t).getLast? = (letters u).getLast? ∧
        (letters t).toFinset = (letters u).toFinset) ∧
    -- the set of the letters distinguishes `a` from `aba` and `b` from `bab`
    (letters a').toFinset ≠ (letters (a' ⬝ b' ⬝ a')).toFinset ∧
      (letters b').toFinset ≠ (letters (b' ⬝ a' ⬝ b')).toFinset := by
  simp only [← derives_iff_chain]
  refine ⟨fun E t u => (theta E).proj_eq t u, ⟨row_one.1, row_two.1, row_three.1⟩,
    ⟨fun t => (row_one.2.2 _ _).2 rfl, row_one.2.2⟩, fun t u => ?_,
    ⟨row_three.2.1, (row_three.2.2 _ _).2 (by decide)⟩,
    ⟨fun U V => ⟨fun _ _ _ => rfl, fun _ => rfl⟩, fun t => ?_⟩, fun t u => ?_, by decide, by decide⟩
  · rw [row_two.2.2, letterSet_eq, letterSet_eq]
  · induction t using term_induction with
    | letter x => rfl
    | product t u ht hu =>
      exact congrArg₂ (fun p q : Fin 2 × Fin 2 => (p.1, q.2)) ht hu
  · rw [row_three.2.2, Prod.mk_inj, Prod.mk_inj, firstLetter_eq, firstLetter_eq, lastLetter_eq,
      lastLetter_eq, letterSet_eq, letterSet_eq, Option.some_inj, Option.some_inj]

end Arche.Drills.Items.RockScissorsPaper
