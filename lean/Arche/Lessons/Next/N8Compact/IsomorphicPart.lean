import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.Tactic

namespace Arche.Lessons.Next.N8Compact.IsomorphicPart

open FirstOrder FirstOrder.Language
universe u v w

/-- One relation symbol with two places. -/
inductive Less : ℕ → Type
  | lt : Less 2

/-- The language with the symbol `<`. -/
abbrev orders : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Less⟩

/-- `M` is `{0, 1, 2, …}` with its order. -/
instance : orders.Structure ℕ where
  funMap f := nomatch f
  RelMap r x := match r with
    | Less.lt => x 0 < x 1

/-- `N` is the part `{1, 2, 3, …}`. -/
def N : orders.Substructure ℕ where
  carrier := {n | 1 ≤ n}
  fun_mem f := nomatch f

/-- `n ↦ n + 1` is an isomorphism from `M` to `N`. -/
def shift : ℕ ≃[orders] N where
  toFun n := ⟨n + 1, Nat.le_add_left 1 n⟩
  invFun n := n.1 - 1
  left_inv n := rfl
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.2)
  map_fun' f := nomatch f
  map_rel' r x := by
    cases r
    exact Nat.add_lt_add_iff_right

/-- The number `1` as an element of `N`. -/
def one : N := ⟨1, Nat.le_refl 1⟩

/-- The formula `y < x`, with `x` and `y` numbered `0` and `1`. -/
def below : orders.BoundedFormula (Fin 1) 1 :=
  Relations.boundedFormula₂ (L := orders) Less.lt (.var (.inr 0)) (.var (.inl 0))

/-- The formula `φ(x)`: there is no `y` with `y < x`. -/
def smallest : orders.Formula (Fin 1) := below.ex.not

theorem smallest_nat (x : ℕ) : smallest.Realize (fun _ => x) ↔ ¬ ∃ y : ℕ, y < x := by
  unfold smallest Formula.Realize
  rw [BoundedFormula.realize_not, BoundedFormula.realize_ex]
  exact Iff.rfl

theorem smallest_part (x : N) : smallest.Realize (fun _ => x) ↔ ¬ ∃ y : N, y.1 < x.1 := by
  unfold smallest Formula.Realize
  rw [BoundedFormula.realize_not, BoundedFormula.realize_ex]
  exact Iff.rfl

/-- The formula `x < y` in two variables of the paragraph "What is true". -/
def less : orders.Formula (Fin 2) :=
  Relations.formula₂ (L := orders) Less.lt (.var 0) (.var 1)

/-- logic.compact.false-isomorphic-part.witness. `N` is isomorphic to `M` by `n ↦ n + 1`, and
`φ(1)` is true in `N` and false in `M`. The same sentences are true in both, and `1` has in `N`
the properties that `0` has in `M`. The last two parts are the paragraph "What is true". -/
theorem false_isomorphic_part :
    (∀ n : ℕ, n ∈ N ↔ 1 ≤ n) ∧ (∀ n : ℕ, (shift n : ℕ) = n + 1) ∧
    smallest.Realize (fun _ => one) ∧ ¬ smallest.Realize (fun _ => (one : ℕ)) ∧
    (∀ φ : orders.Sentence, ℕ ⊨ φ ↔ N ⊨ φ) ∧
    shift 0 = one ∧
    (∀ ψ : orders.Formula (Fin 1), ψ.Realize (fun _ => one) ↔ ψ.Realize (fun _ => (0 : ℕ))) ∧
    (∀ (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] (S : L.Substructure M),
      (∀ (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) (b : Fin k → S) (a : M),
        φ.Realize default (Fin.snoc ((↑) ∘ b) a : _ → M) →
          ∃ a' : S, φ.Realize default (Fin.snoc ((↑) ∘ b) a' : _ → M)) → S.IsElementary) ∧
    (∀ a : ℕ, less.Realize ![a, one] ↔ a = 0) ∧ 0 ∉ N := by
  refine ⟨fun _ => Iff.rfl, fun _ => rfl, ?_, ?_, fun φ => StrongHomClass.realize_sentence shift φ,
    Subtype.ext rfl, fun ψ => ?_, fun L M _ S h => S.isElementary_of_exists h, fun a => ?_,
    fun h => Nat.not_succ_le_zero 0 h⟩
  · rw [smallest_part]
    rintro ⟨y, hy⟩
    exact absurd y.2 (not_le.mpr hy)
  · rw [smallest_nat, not_not]
    exact ⟨0, Nat.one_pos⟩
  · exact StrongHomClass.realize_formula shift ψ (v := fun _ => 0)
  · exact (Nat.lt_one_iff : a < 1 ↔ a = 0)

end Arche.Lessons.Next.N8Compact.IsomorphicPart
