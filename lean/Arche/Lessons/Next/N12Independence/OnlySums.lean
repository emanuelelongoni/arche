import Arche.Lessons.Next.N12Chance.Laws

/-! Which averages of a function of two variables depend only on the two separate laws. -/

noncomputable section
namespace Arche.Lessons.Next.N12Independence.OnlySums
open Finset Arche.Lessons.FiniteChance.Space
open Arche.Lessons.Next.N12Chance.Laws (SameLaw transport)
open scoped Classical

variable {S T : Type}

/-- Part (a): `E(g(X, Y))` depends only on the laws of `X` and `Y`. The pair `X, Y` is defined on one
finite probability space and the pair `X', Y'` on one, perhaps another. -/
def OnlyLaws (g : S → T → ℝ) : Prop :=
  ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (p : Law Ω) (q : Law Ω')
    (X : Ω → S) (Y : Ω → T) (X' : Ω' → S) (Y' : Ω' → T),
    SameLaw p X q X' → SameLaw p Y q Y' →
      E p (fun i => g (X i) (Y i)) = E q (fun i => g (X' i) (Y' i))

/-- Part (b): the equation at the four corners. -/
def Corners (g : S → T → ℝ) : Prop := ∀ s s' t t', g s t + g s' t' = g s t' + g s' t

/-- Part (c): a function of the first variable and a function of the second one are added. -/
def IsSum (g : S → T → ℝ) : Prop := ∃ (a : S → ℝ) (b : T → ℝ), ∀ s t, g s t = a s + b t

/-- The expectation of a function of one variable depends only on the law of the variable. -/
lemma one_variable {R Ω Ω' : Type} [Fintype R] [Fintype Ω] [Fintype Ω'] {p : Law Ω} {q : Law Ω'}
    {X : Ω → R} {X' : Ω' → R} (h : SameLaw p X q X') (a : R → ℝ) :
    E p (fun i => a (X i)) = E q (fun i => a (X' i)) := by
  rw [(transport p X).2.2 a, (transport q X').2.2 a]
  exact sum_congr rfl fun s _ => congrArg (a s * ·) (by simpa using h {s})

/-- Step 1. (c) implies (a). -/
theorem sum_onlyLaws [Fintype S] [Fintype T] {g : S → T → ℝ} (h : IsSum g) : OnlyLaws g := by
  obtain ⟨a, b, hg⟩ := h
  intro Ω Ω' _ _ p q X Y X' Y' hX hY
  have add {W : Type} [Fintype W] (r : Law W) (U : W → S) (V : W → T) :
      E r (fun i => g (U i) (V i)) = E r (fun i => a (U i)) + E r (fun i => b (V i)) := by
    simpa [hg] using linear r 1 1 (fun i => a (U i)) (fun i => b (V i))
  rw [add, add, one_variable hX a, one_variable hY b]

/-- The average for a fair coin; `true` is heads. -/
lemma coin (f : Bool → ℝ) : E (uniform Bool) f = 1 / 2 * f true + 1 / 2 * f false := by
  rw [uniformE]
  simp only [Fintype.sum_bool, Fintype.card_bool]
  push_cast
  ring

/-- Step 2. (a) implies (b): one toss of a fair coin decides between two opposite corners. -/
theorem onlyLaws_corners {g : S → T → ℝ} (h : OnlyLaws g) : Corners g := by
  intro s s' t t'
  have same : SameLaw (uniform Bool) (fun c => if c then t else t')
      (uniform Bool) (fun c => if c then t' else t) := by
    intro B
    simp only [P, coin]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  have key := h Bool Bool (uniform Bool) (uniform Bool) (fun c => if c then s else s')
    (fun c => if c then t else t') (fun c => if c then s else s') (fun c => if c then t' else t)
    (fun _ => rfl) same
  simp only [coin, ite_true, Bool.false_eq_true, ite_false] at key
  linarith

/-- Step 3. (b) implies (c). -/
theorem corners_sum [Nonempty S] [Nonempty T] {g : S → T → ℝ} (h : Corners g) : IsSum g := by
  let s₀ : S := Classical.arbitrary S
  let t₀ : T := Classical.arbitrary T
  refine ⟨fun s => g s t₀, fun t => g s₀ t - g s₀ t₀, fun s t => ?_⟩
  have := h s s₀ t t₀
  simp only
  linarith

/-- prob.independence.only-sums.proof. The three properties are equivalent. -/
theorem onlySums [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] (g : S → T → ℝ) :
    List.TFAE [OnlyLaws g, Corners g, IsSum g] := by
  tfae_have 3 → 1 := sum_onlyLaws
  tfae_have 1 → 2 := onlyLaws_corners
  tfae_have 2 → 3 := corners_sum
  tfae_finish

end Arche.Lessons.Next.N12Independence.OnlySums
