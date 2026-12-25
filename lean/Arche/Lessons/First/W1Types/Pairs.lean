import Arche.Lessons.First.W1Types.Paths
import Arche.Lessons.TypesAndTruth.LeftZero

/-!
# When are two pairs equal?

Certificate for `x.logic.typed.pairs.solution`. For part (a) we use the system of
`logic.lambda.dependent-types` itself: `a = b` is derivable as a type only if both sides have the type
in question, and there is a family `B` over the numbers with an element of `B(0)` and an element of
`B(1)` between which there is no type of equations. For part (b) the functions are written with the
type of equations of `Paths.lean` and with a type of pairs of our own, by the rule J.
-/

namespace Arche.Lessons.First.W1Types.Pairs

universe u v

/-! ### (a) an equation is a type only for two elements of one type -/

section Syntax
open TypesAndTruth TypesAndTruth.DependentTypes TypesAndTruth.DependentTypes.Tm
  TypesAndTruth.DependentTypes.Judg
open Cardinal

variable {u : Prop}

/-- What a judgement says about the sides of an equation -/
def Sides (u : Prop) : Judg → Prop
  | ty Γ (.eq T b b') => Der u (tm Γ b T) ∧ Der u (tm Γ b' T)
  | tm Γ (.eq T b b') _ => Der u (tm Γ b T) ∧ Der u (tm Γ b' T)
  | _ => True

lemma sides {j} (h : Der u j) : Sides u j := by
  induction h with
  | var | lam | app | pair | fst | snd | refl | J | zero | succ | recN | abort => trivial
  | botU | natU | piU | sigU => trivial
  | eq _ hb hb' => exact ⟨hb, hb'⟩
  | eqU _ _ hb hb' => exact ⟨hb, hb'⟩
  | @conv Γ a A A' _ _ h _ => cases a <;> exact h
  | @code Γ A _ _ h => cases A <;> exact h
  | _ => trivial

/-- If `b = b'` is a type, then `b` and `b'` are elements of the same type. -/
theorem eq_type_sides {T b b' : Tm} (h : Der u (ty Γ (.eq T b b'))) :
    Der u (tm Γ b T) ∧ Der u (tm Γ b' T) := sides h

open SetModel in
/-- In the model in sets, a type of `0` has the value `ℕ`, and a type of `refl_a` has the value `{∅}`. -/
def Only (W : ZFSet.{v}) : Judg → Prop
  | tm Γ .zero T => ∀ ρ, Good W Γ ρ → val W T ρ = Nn
  | tm Γ (.refl _) T => ∀ ρ, Good W Γ ρ → val W T ρ = {∅}
  | _ => True

open SetModel in
lemma only {W : ZFSet.{v}} (hW : u → Closed W) {j} (h : Der u j) : Only W j := by
  induction h with
  | var | lam | app | pair | fst | snd | J | succ | recN | abort => trivial
  | botU | natU | piU | sigU | eqU => trivial
  | zero _ => exact fun _ _ => rfl
  | refl _ _ => exact fun _ _ => by simp [val, eqSet]
  | @conv Γ a A A' _ e h _ =>
    have e := sound hW e
    cases a <;> first
      | trivial
      | exact fun ρ hρ => (e ρ hρ).symm.trans (h ρ hρ)
  | _ => trivial

/-- `0` and `refl_0` have no common type, so there is no type of equations between them. -/
theorem no_equation (T : Tm) : ¬ Der True (ty [] (.eq T .zero (.refl .zero))) := by
  intro h
  obtain ⟨h0, h1⟩ := eq_type_sides h
  have hW := (LeftZero.closed_ins (κ := Cardinal.univ.{0, 1}) IsInaccessible.univ).toClosed
  have e := (only (fun _ => hW) h0 (fun _ => ∅) trivial).symm.trans
    (only (fun _ => hW) h1 (fun _ => ∅) trivial)
  have m : SetModel.num.{1} 1 ∈ SetModel.Nn := SetModel.mem_Nn.2 ⟨1, rfl⟩
  rw [e, ZFSet.mem_singleton] at m
  have : SetModel.num.{1} 0 ∈ SetModel.num 1 := SetModel.num_mem Nat.zero_lt_one
  rw [m] at this
  exact ZFSet.notMem_empty _ this

/-- `B(n) = rec(N, (k, u) ↦ (0 = 0), n)`, so that `B(0) ≡ N` and `B(s n) ≡ (0 = 0)` -/
abbrev Fam : Tm := .recN .nat (.eq .nat .zero .zero) (.var 0)

/-- `B(n)` is a type for `n : N`, `0 : B(0)` and `refl_0 : B(1)`. -/
theorem fam_ok : Der True (ty [.nat] Fam) ∧ Der True (tm [] .zero (Fam.at1 .zero)) ∧
    Der True (tm [] (.refl .zero) (Fam.at1 (.succ .zero))) := by
  have key : ∀ {Γ}, Der True (ctx Γ) → Der True (ty (.nat :: Γ) .U) ∧
      Der True (tm Γ .nat .U) ∧ Der True (tm (.U :: .nat :: Γ) (.eq .nat .zero .zero) .U) := by
    intro Γ c
    have c1 := Der.cons c (.nat c)
    have hU := Der.U trivial c1
    have c2 := Der.cons c1 hU
    exact ⟨hU, .natU trivial c, .eqU trivial (.natU trivial c2) (.zero c2) (.zero c2)⟩
  have c0 : Der True (ctx []) := .nil
  have c1 := Der.cons c0 (.nat c0)
  obtain ⟨a, b, c⟩ := key c0
  obtain ⟨a', b', c'⟩ := key c1
  refine ⟨.code trivial (.recN (C := .U) a' b' c' (.var c1 .zero)), ?_, ?_⟩
  · exact .conv (.zero c0) (.tySymm (.codeEq trivial (.recZero (C := .U) a b c)))
  · exact .conv (.refl (.zero c0))
      (.tySymm (.codeEq trivial (.recSucc (C := .U) a b c (.zero c0))))

end Syntax

/-! ### (b) the two functions -/

open Paths

noncomputable section

/-- The type of pairs `∑ x : A, B(x)` -/
inductive Sig (A : Type u) (B : A → Type v) : Type (max u v)
  | pair (a : A) (b : B a) : Sig A B

variable {A : Type u} {B : A → Type v}

/-- `π₁` -/
def Sig.fst (z : Sig A B) : A := Sig.rec (motive := fun _ => A) (fun a _ => a) z

/-- `π₂` -/
def Sig.snd (z : Sig A B) : B z.fst := Sig.rec (motive := fun z => B z.fst) (fun _ b => b) z

/-- `π₁ (a, b) ≡ a` and `π₂ (a, b) ≡ b` -/
theorem projections (a : A) (b : B a) : (Sig.pair a b).fst = a ∧ (Sig.pair a b).snd = b := ⟨rfl, rfl⟩

/-- The right side: `∑ p : a = a', p_* b = b'`. The element `p_* b` has the type `B(a')`. -/
abbrev Over (B : A → Type v) {a a' : A} (b : B a) (b' : B a') : Type (max u v) :=
  Sig (a ≐ a') fun p => transport B p b ≐ b'

/-- Step 1: the rule J with `C(z, w, r) = ∑ p : π₁ z = π₁ w, p_*(π₂ z) = π₂ w` and
`d(z) = (refl, refl)` -/
def split {z w : Sig A B} (r : z ≐ w) : Over B z.snd w.snd :=
  J (C := fun z w _ => Over B (a := z.fst) (a' := w.fst) z.snd w.snd)
    (fun z => .pair (Paths.refl z.fst) (Paths.refl z.snd)) r

/-- Step 1, for `z = (a, b)` and `w = (a', b')` -/
def toRight {a a' : A} {b : B a} {b' : B a'} (r : Sig.pair a b ≐ Sig.pair a' b') : Over B b b' :=
  split r

/-- Step 2: the rule J with `C(x, y, p) = ∏ u v, (p_* u = v → (x, u) = (y, v))`. For `p = refl_x` the
rule J is used for `s : u = v`. -/
def join {a a' : A} (p : a ≐ a') : ∀ (u : B a) (v : B a'),
    transport B p u ≐ v → Sig.pair a u ≐ Sig.pair a' v :=
  J (C := fun x y p => ∀ (u : B x) (v : B y), transport B p u ≐ v → Sig.pair x u ≐ Sig.pair y v)
    (fun x _ _ s => J (C := fun u v _ => Sig.pair x u ≐ Sig.pair x v)
      (fun u => Paths.refl (Sig.pair x u)) s) p

/-- Step 2, applied to `b`, `b'` and the second member of the given pair -/
def toLeft {a a' : A} {b : B a} {b' : B a'} (t : Over B b b') : Sig.pair a b ≐ Sig.pair a' b' :=
  join t.fst b b' t.snd

/-- **x.logic.typed.pairs.solution.**
(a) In the system of `logic.lambda.dependent-types`, `b = b'` is a type only if `b` and `b'` are elements
of one type. There is a family `B(n)` over `N` with `0 : B(0)` and `refl_0 : B(1)`, such that `0 = refl_0`
is not a type, whatever type `T` one writes at the equality sign.
(b) There are functions in both directions, given for all pairs at once. -/
theorem pairs :
    ((∀ (u : Prop) Γ T b b', TypesAndTruth.DependentTypes.Der u (.ty Γ (.eq T b b')) →
        TypesAndTruth.DependentTypes.Der u (.tm Γ b T) ∧
        TypesAndTruth.DependentTypes.Der u (.tm Γ b' T)) ∧
      (TypesAndTruth.DependentTypes.Der True (.ty [.nat] Fam) ∧
        TypesAndTruth.DependentTypes.Der True (.tm [] .zero (Fam.at1 .zero)) ∧
        TypesAndTruth.DependentTypes.Der True (.tm [] (.refl .zero) (Fam.at1 (.succ .zero))) ∧
        ∀ T, ¬ TypesAndTruth.DependentTypes.Der True (.ty [] (.eq T .zero (.refl .zero))))) ∧
    (∀ (A : Type u) (B : A → Type v),
      Nonempty (∀ (a a' : A) (b : B a) (b' : B a'),
        Sig.pair a b ≐ Sig.pair a' b' → Sig (a ≐ a') fun p => transport B p b ≐ b') ∧
      Nonempty (∀ (a a' : A) (b : B a) (b' : B a'),
        (Sig (a ≐ a') fun p => transport B p b ≐ b') → Sig.pair a b ≐ Sig.pair a' b')) :=
  ⟨⟨fun _ _ _ _ _ => eq_type_sides, fam_ok.1, fam_ok.2.1, fam_ok.2.2, no_equation⟩,
    fun _ _ => ⟨⟨fun _ _ _ _ => toRight⟩, ⟨fun _ _ _ _ => toLeft⟩⟩⟩

end

end Arche.Lessons.First.W1Types.Pairs
