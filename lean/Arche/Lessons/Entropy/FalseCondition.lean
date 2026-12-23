import Mathlib
import Arche.Lessons.FiniteChance.Entropy

noncomputable section
namespace Arche.Lessons.Entropy.FalseCondition
open FiniteChance.Space FiniteChance.Entropy Finset Real
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- `I(X;Y) = H(X) - H(X | Y)`, in bits. -/
def I (p : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := H p X - C p X Y

/-- `I(X;Y | Z) = H(X | Z) - H(X | Y,Z)`, in bits. -/
def J (p : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  C p X Z - C p X (pair Y Z)

omit [Fintype α] [Fintype β] in
/-- If `Y` determines `X`, nothing is left to learn. -/
lemma determined (p : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ i j, Y i = Y j → X i = X j) : C p X Y = 0 := by
  rw [C, same p (pair X Y) Y, sub_self]
  intro i j
  simp only [pair, Prod.mk.injEq]
  exact and_iff_right_of_imp (h i j)

abbrev coins : Law (Bool × Bool) := uniform _
def X (w : Bool × Bool) : Bool := w.1
def Y (w : Bool × Bool) : Bool := w.2
def Z (w : Bool × Bool) : Bool := decide (X w ≠ Y w)

lemma indXY (x y) : mass coins (pair X Y) (x,y) = mass coins X x * mass coins Y y := by
  cases x <;> cases y <;>
    simp [mass, pair, X, Y, uniform, Fintype.sum_prod_type] <;> norm_num

/-- All four pairs of values of `X` and `Z` have the probability one quarter. -/
lemma indXZ (x z) : mass coins (pair X Z) (x,z) = 1/4 ∧
    mass coins (pair X Z) (x,z) = mass coins X x * mass coins Z z := by
  cases x <;> cases z <;>
    simp [mass, pair, X, Y, Z, uniform, Fintype.sum_prod_type] <;> norm_num

lemma oneBit : H coins X = 1 := by
  have b := (bounds coins X).2.2.mpr (by
    funext x
    cases x <;> simp [mass, X, uniform, Fintype.sum_prod_type] <;> norm_num)
  rw [b, Fintype.card_bool, Nat.cast_ofNat, div_self two.ne']

/-- The values computed in prob.entropy.false-condition.witness. -/
theorem values : I coins X Y = 0 ∧ C coins X Z = 1 ∧ C coins X (pair Y Z) = 0 ∧
    J coins X Y Z = 1 := by
  have a : C coins X Z = 1 :=
    ((joint coins X Z).2.2.mpr fun x z => (indXZ x z).2).trans oneBit
  have b : C coins X (pair Y Z) = 0 := determined _ _ _ (by
    simp only [pair, X, Y, Z]
    decide)
  exact ⟨by rw [I, (joint coins X Y).2.2.mpr indXY, sub_self], a, b, by rw [J, a, b, sub_zero]⟩

/-- prob.entropy.false-condition.witness: the claim is false. -/
theorem refuted : ¬ ∀ (Ω α β γ : Type) [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (p : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), J p X Y Z ≤ I p X Y := by
  intro h
  have := h _ _ _ _ coins X Y Z
  rw [values.1, values.2.2.2] at this
  linarith

/-- One coin in three roles: here the condition lowers the information from one to zero. -/
theorem oneCoin : I (uniform Bool) id id = 1 ∧ J (uniform Bool) id id id = 0 := by
  have b := (bounds (uniform Bool) id).2.2.mpr (by funext x; cases x <;> simp [mass, uniform])
  rw [Fintype.card_bool, Nat.cast_ofNat, div_self two.ne'] at b
  constructor
  · rw [I, b, determined _ _ _ (fun _ _ h => h), sub_zero]
  · rw [J, determined _ _ _ (fun _ _ h => h), determined _ _ _ (fun i j h => by
      simpa [pair] using h), sub_zero]

omit [Fintype β] in
/-- The claim does hold when `Z` is a function of `Y`. -/
theorem ofFunction (p : Law Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    J p X Y (fun i => g (Y i)) = I p X Y - I p X (fun i => g (Y i)) ∧
    J p X Y (fun i => g (Y i)) ≤ I p X Y := by
  have e : C p X (pair Y fun i => g (Y i)) = C p X Y := by
    rw [C, C, same p (pair Y fun i => g (Y i)) Y (by simp [pair]; intro i j h; rw [h]),
      same p (pair X (pair Y fun i => g (Y i))) (pair X Y)
        (by simp [pair]; intro i j _ h; rw [h])]
  have a : J p X Y (fun i => g (Y i)) = I p X Y - I p X (fun i => g (Y i)) := by
    rw [J, I, I, e]
    ring
  refine ⟨a, a.trans_le (sub_le_self _ (sub_nonneg.mpr (joint p X _).2.1))⟩

/-- prob.entropy.false-condition.witness: the refutation and all of "What is true". -/
theorem certify :
    (I coins X Y = 0 ∧ J coins X Y Z = 1) ∧
    (¬ ∀ (Ω α β γ : Type) [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
      (p : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), J p X Y Z ≤ I p X Y) ∧
    (I (uniform Bool) id id = 1 ∧ J (uniform Bool) id id id = 0) ∧
    ∀ (Ω α β γ : Type) [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
      (p : Law Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ),
      J p X Y (fun i => g (Y i)) = I p X Y - I p X (fun i => g (Y i)) ∧
      J p X Y (fun i => g (Y i)) ≤ I p X Y :=
  ⟨⟨values.1, values.2.2.2⟩, refuted, oneCoin, fun _ _ _ _ _ _ _ _ => ofFunction⟩

end Arche.Lessons.Entropy.FalseCondition
