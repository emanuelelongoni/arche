import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Criterion
import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Unique


namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Hours

open Criterion Shared Matrix
noncomputable section

abbrev Params := Fin 3 → ℝ
variable {n : ℕ}

def predictor (t : ℝ) (b : Params) := b 0 + t * b 1 + (60*t)*b 2

def design (x : Fin n → ℝ) (yes : Fin n → Bool) : Matrix (Fin n) (Fin 3) ℝ :=
  Matrix.of fun i => if yes i then ![1, x i, 60*x i] else ![-1, -x i, -(60*x i)]

def best (Z : Matrix (Fin n) (Fin 3) ℝ) (b : Params) :=
  ∀ c, score (Z *ᵥ c) ≤ score (Z *ᵥ b)

def chance (t : ℝ) (b : Params) := 1 / (1 + Real.exp (-predictor t b))

theorem one_best_or_many (x : Fin n → ℝ) (yes : Fin n → Bool)
    (hn : ∀ b : Params, (∀ i, 0 ≤ (design x yes *ᵥ b) i) → design x yes *ᵥ b = 0) :
    let Z := design x yes
    Set.Infinite {b | best Z b} ∧
    (∀ b, best Z b → ∀ r : ℝ, best Z (b + r • ![0,60,-1])) ∧
    ∀ b c, best Z b → best Z c → ∀ i, chance (x i) b = chance (x i) c := by
  intro Z
  let S := LinearMap.range Z.mulVecLin
  have att : attained S := by
    apply (criterion S).mpr
    rintro _ ⟨b,rfl⟩
    exact hn b
  have row (b : Params) (i : Fin n) : (Z *ᵥ b) i =
      if yes i then predictor (x i) b else -predictor (x i) b := by
    cases e : yes i <;>
      simp [Z, design, mulVec, dotProduct, Fin.sum_univ_succ, e, predictor] <;> ring
  have move (b) (h : best Z b) (r : ℝ) : best Z (b + r • ![0,60,-1]) := by
    have e : Z *ᵥ (b + r • ![0,60,-1]) = Z *ᵥ b := by
      funext i
      rw [row, row]
      have p : predictor (x i) (b + r • ![0,60,-1]) = predictor (x i) b := by
        simp [predictor]
        ring
      rw [p]
    intro c
    rw [e]
    exact h c
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := att
  have bbest : best Z b := fun c => hb _ ⟨c,rfl⟩
  refine ⟨?_,move,?_⟩
  · let f := fun r : ℝ => b + r • ![0,60,-1]
    have inj : Function.Injective f := by
      intro r s e
      have := congrFun e 2
      simpa [f] using this
    exact (Set.infinite_range_of_injective inj).mono (by rintro _ ⟨r,rfl⟩; exact move b bbest r)
  · intro c d hc hd i
    have top (a) (ha : best Z a) : ∀ u ∈ S, score u ≤ score (Z *ᵥ a) := by
      rintro _ ⟨w,rfl⟩
      exact ha w
    have e := congrFun (Unique.unique S ⟨c,rfl⟩ ⟨d,rfl⟩ (top c hc) (top d hd)) i
    change (Z *ᵥ c) i = (Z *ᵥ d) i at e
    rw [row, row] at e
    have he : predictor (x i) c = predictor (x i) d := by split at e <;> simpa using e
    rw [chance, chance, he]

end

end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Hours
