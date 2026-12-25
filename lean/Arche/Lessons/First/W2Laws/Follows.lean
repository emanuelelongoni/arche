import Arche.Lessons.First.W2Laws.Derivation

/-! # Deriving and refuting identities

Two chains of replacements and one algebra for the absorption laws, and the three questions of
`x.alg.laws.follows`. Derivations use the predicate `Derives` of `alg.laws.deduction`; that an
identity does not follow is read off from one algebra, by the soundness of the rules. -/

namespace Arche.Lessons.First.W2Laws.Follows
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Derivation

/-! ## From absorption to idempotence -/
namespace Absorption

/-- The two symbols of a lattice. -/
inductive Op | meet | join

/-- The signature of lattices: two symbols with two places. -/
def sig : Signature := ⟨Op, fun _ => 2⟩

/-- Terms in the variables `x` and `y`. -/
abbrev Tm := Term sig (Fin 2)

def meet (t u : Tm) : Tm := .app (σ := sig) Op.meet ![t, u]
def join (t u : Tm) : Tm := .app (σ := sig) Op.join ![t, u]
def x : Tm := .var 0
def y : Tm := .var 1

/-- The absorption laws `x ∧ (x ∨ y) ≈ x` and `x ∨ (x ∧ y) ≈ x`. -/
def E : Set (Tm × Tm) := {(meet x (join x y), x), (join x (meet x y), x)}

/-- The substitution `x ↦ t`, `y ↦ u`. -/
def sub (t u : Tm) : Subst sig (Fin 2) := evaluation (A := T sig (Fin 2)) ![t, u]

lemma sub_x (t u : Tm) : sub t u x = t := rfl
lemma sub_y (t u : Tm) : sub t u y = u := rfl

lemma sub_meet (t u a b : Tm) : sub t u (meet a b) = meet (sub t u a) (sub t u b) :=
  congrArg (Term.app (σ := sig) Op.meet) (funext fun i : Fin 2 => by fin_cases i <;> rfl)

lemma sub_join (t u a b : Tm) : sub t u (join a b) = join (sub t u a) (sub t u b) :=
  congrArg (Term.app (σ := sig) Op.join) (funext fun i : Fin 2 => by fin_cases i <;> rfl)

/-- A replacement in the second place of `∨`. -/
lemma step_right (t : Tm) {u u' : Tm} (h : Step E u u') : Step E (join t u) (join t u') := by
  have e (w : Tm) : join t w = .app (σ := sig) Op.join (Function.update ![t, x] (1 : Fin 2) w) :=
    congrArg (Term.app (σ := sig) Op.join) (funext fun i : Fin 2 => by fin_cases i <;> rfl)
  rw [e, e]
  exact .inside (σ := sig) Op.join (1 : Fin 2) ![t, x] h

/-- First step: the second `x` is replaced by `x ∧ (x ∨ x)`. This is the first identity, read from
right to left, with `y` replaced by `x`. -/
lemma first : Step E (join x x) (join x (meet x (join x x))) := by
  refine step_right x ?_
  have h : Step E (sub x x x) (sub x x (meet x (join x y))) := .whole _ (.inr (.inl rfl))
  simpa only [sub_meet, sub_join, sub_x, sub_y] using h

/-- Second step: the whole term is replaced by `x`. This is the second identity with `y` replaced
by `x ∨ x`. -/
lemma second : Step E (join x (meet x (join x x))) x := by
  have h : Step E (sub x (join x x) (join x (meet x y))) (sub x (join x x) x) :=
    .whole _ (.inl (.inr rfl))
  simpa only [sub_meet, sub_join, sub_x, sub_y] using h

/-- On a set with two elements let `x ∧ y = x` and `x ∨ y = x`. -/
def A : Alg sig where
  carrier := Bool
  op _ a := a (0 : Fin 2)

lemma model : Model E A := by
  rintro p q (h | h) a <;> cases h <;> rfl

/-- `alg.laws.eg-derivation`. The two replacements that lead from `x ∨ x` over `x ∨ (x ∧ (x ∨ x))`
to `x`, the derivability of `x ∨ x ≈ x`, and an algebra with two elements in which the absorption
laws hold and `x ∨ y ≈ y ∨ x` fails, so that this identity cannot be derived. -/
theorem eg_derivation :
    (Step E (join x x) (join x (meet x (join x x))) ∧
      Step E (join x (meet x (join x x))) x ∧ Derives E (join x x) x) ∧
    (Nat.card A = 2 ∧ (∀ a, A.op Op.meet a = a (0 : Fin 2)) ∧
      (∀ a, A.op Op.join a = a (0 : Fin 2)) ∧ Model E A ∧
      ∀ a : Fin 2 → A, value a (join x y) = value a (join y x) ↔ a 0 = a 1) ∧
    ¬ Derives E (join x y) (join y x) := by
  have comm (a : Fin 2 → A) : value a (join x y) = value a (join y x) ↔ a 0 = a 1 := Iff.rfl
  refine ⟨⟨first, second, (first.chain.trans second.chain).derives⟩,
    ⟨by simp [A], fun _ => rfl, fun _ => rfl, model, comm⟩, fun h => ?_⟩
  have := (comm ![true, false]).mp (sound h model _)
  exact Bool.noConfusion this

end Absorption

/-! ## The exercise -/
namespace Exercise

/-- One symbol with two places. -/
def sig : Signature := ⟨Unit, fun _ => 2⟩

/-- Terms in the variables `x`, `y` and `z`. -/
abbrev Tm := Term sig (Fin 3)

def mul (t u : Tm) : Tm := .app (σ := sig) () ![t, u]
local infixl:70 " ⬝ " => mul
def x : Tm := .var 0
def y : Tm := .var 1
def z : Tm := .var 2

/-- The identities `xx ≈ x` and `xy ≈ yx`. -/
def E₁ : Set (Tm × Tm) := {(x ⬝ x, x), (x ⬝ y, y ⬝ x)}

/-- The identities `(xy)z ≈ x(yz)` and `xyx ≈ x`. -/
def E₂ : Set (Tm × Tm) := {(x ⬝ y ⬝ z, x ⬝ (y ⬝ z)), (x ⬝ y ⬝ x, x)}

/-! ### Step 1. Associativity does not follow -/

/-- Rock, scissors, paper. -/
inductive Move | r | s | p
  deriving DecidableEq

/-- The product is the winner. -/
def win : Move → Move → Move
  | .r, .r => .r | .r, .s => .r | .s, .r => .r
  | .s, .s => .s | .s, .p => .s | .p, .s => .s
  | .p, .p => .p | .p, .r => .p | .r, .p => .p

/-- The game as an algebra. -/
def game : Alg sig where
  carrier := Move
  op _ a := win (a (0 : Fin 2)) (a (1 : Fin 2))

lemma game_model : Model E₁ game := by
  rintro p q (h | h) a <;> cases h
  · change win (a 0) (a 0) = a 0
    cases a 0 <;> rfl
  · change win (a 0) (a 1) = win (a 1) (a 0)
    cases a 0 <;> cases a 1 <;> rfl

/-- `(rs)p = rp = p` and `r(sp) = rs = r`. -/
lemma game_not_assoc : ¬ Holds game (x ⬝ y ⬝ z) (x ⬝ (y ⬝ z)) := by
  intro h
  have : win (win .r .s) .p = win .r (win .s .p) := h ![.r, .s, .p]
  exact Move.noConfusion this

/-! ### Rules 1, 3 and 4 for the second set of identities -/

/-- The substitution `x ↦ t`, `y ↦ u`, `z ↦ v`. -/
def sub (t u v : Tm) : Subst sig (Fin 3) := evaluation (A := T sig (Fin 3)) ![t, u, v]

lemma sub_mul (t u v a b : Tm) : sub t u v (a ⬝ b) = sub t u v a ⬝ sub t u v b :=
  congrArg (Term.app (σ := sig) ()) (funext fun i : Fin 2 => by fin_cases i <;> rfl)

lemma sub_x (t u v : Tm) : sub t u v x = t := rfl
lemma sub_y (t u v : Tm) : sub t u v y = u := rfl
lemma sub_z (t u v : Tm) : sub t u v z = v := rfl

lemma congr {t t' u u' : Tm} (h : Derives E₂ t t') (k : Derives E₂ u u') :
    Derives E₂ (t ⬝ u) (t' ⬝ u') :=
  .op (σ := sig) () fun i : Fin 2 => by fin_cases i; exacts [h, k]

/-- `(xy)z ≈ x(yz)` with `t, u, v` inserted. -/
lemma assoc (t u v : Tm) : Derives E₂ (t ⬝ u ⬝ v) (t ⬝ (u ⬝ v)) := by
  have h := Derives.insert (sub t u v) (.given (.inl rfl) : Derives E₂ (x ⬝ y ⬝ z) (x ⬝ (y ⬝ z)))
  simpa only [sub_mul, sub_x, sub_y, sub_z] using h

/-- `xyx ≈ x` with `t, u` inserted. -/
lemma outer (t u : Tm) : Derives E₂ (t ⬝ u ⬝ t) t := by
  have h := Derives.insert (sub t u z) (.given (.inr rfl) : Derives E₂ (x ⬝ y ⬝ x) x)
  simpa only [sub_mul, sub_x, sub_y] using h

/-! ### Step 2. Idempotence follows -/

lemma idempotent : Derives E₂ (x ⬝ x) x := by
  -- with `x` for `y`, and with `xx` for `y`
  have h3 : Derives E₂ (x ⬝ x ⬝ x) x := outer x x
  have h4 : Derives E₂ (x ⬝ (x ⬝ x) ⬝ x) x := outer x (x ⬝ x)
  -- in `xxxx` replace the last three factors by `x`
  have h : Derives E₂ (x ⬝ (x ⬝ x) ⬝ x) (x ⬝ x) := (assoc x (x ⬝ x) x).trans (congr (.refl x) h3)
  exact h.symm.trans h4

/-! ### Step 3. The middle factor can be left out -/

lemma middle : Derives E₂ (x ⬝ y ⬝ z) (x ⬝ z) := by
  -- replace `z` by `zxz`
  have h1 : Derives E₂ (x ⬝ y ⬝ z) (x ⬝ y ⬝ (z ⬝ x ⬝ z)) := congr (.refl _) (outer z x).symm
  -- `xyzxz = (x(yz)x)z`
  have h2 : Derives E₂ (x ⬝ y ⬝ (z ⬝ x ⬝ z)) (x ⬝ (y ⬝ z) ⬝ x ⬝ z) :=
    (assoc (x ⬝ y) (z ⬝ x) z).symm.trans <| congr
      ((assoc (x ⬝ y) z x).symm.trans (congr (assoc x y z) (.refl x))) (.refl z)
  -- replace `x(yz)x` by `x`
  have h3 : Derives E₂ (x ⬝ (y ⬝ z) ⬝ x ⬝ z) (x ⬝ z) := congr (outer x (y ⬝ z)) (.refl z)
  exact h1.trans (h2.trans h3)

/-- `x.alg.laws.follows.solution`. (a) The game is an algebra in which `xx ≈ x` and `xy ≈ yx` hold
and the associative law fails, so this law cannot be derived from them; (b) and (c) from
`(xy)z ≈ x(yz)` and `xyx ≈ x` one derives `xx ≈ x` and `xyz ≈ xz`. -/
theorem follows :
    ((Model E₁ game ∧ ¬ Holds game (x ⬝ y ⬝ z) (x ⬝ (y ⬝ z))) ∧
      ¬ Derives E₁ (x ⬝ y ⬝ z) (x ⬝ (y ⬝ z))) ∧
    Derives E₂ (x ⬝ x) x ∧ Derives E₂ (x ⬝ y ⬝ z) (x ⬝ z) :=
  ⟨⟨⟨game_model, game_not_assoc⟩, fun h => game_not_assoc (sound h game_model)⟩,
    idempotent, middle⟩

end Exercise
end Arche.Lessons.First.W2Laws.Follows
