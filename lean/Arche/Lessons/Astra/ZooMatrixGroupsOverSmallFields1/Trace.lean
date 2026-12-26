import Mathlib

open Matrix
open scoped MatrixGroups
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Trace

variable {F : Type*} [Field F]

abbrev Fiber (s : F) := {g : SL(2,F) // g.val.trace = s}
abbrev Roots (s : F) := {x : F // x^2 - s*x + 1 = 0}

-- For a fixed top-left entry x, a nonzero y determines z. If y = 0, x must be a
-- root and then z can be arbitrary, including zero.
def fill (s : F) : (F × Fˣ) ⊕ (Roots s × F) → Fiber s
  | .inl (x,y) => ⟨⟨!![x, y.val; (x * (s-x) - 1) / y.val, s-x], by
      simp [det_fin_two]
      rw [mul_div_cancel₀ _ y.ne_zero]
      ring⟩, by simp [trace_fin_two]⟩
  | .inr (x,z) => ⟨⟨!![x.val, 0; z, s-x.val], by
      simp [det_fin_two]
      linear_combination -x.property⟩, by simp [trace_fin_two]⟩

theorem fill_bijective (s : F) : Function.Bijective (fill s) := by
  constructor
  · rintro (⟨x,y⟩|⟨x,z⟩) (⟨u,v⟩|⟨u,w⟩) h
    all_goals
      have h1 := congrArg (fun A : Fiber s => A.val.val 0 0) h
      have h2 := congrArg (fun A : Fiber s => A.val.val 0 1) h
      have h3 := congrArg (fun A : Fiber s => A.val.val 1 0) h
      simp [fill] at h1 h2 h3
    · exact congrArg Sum.inl (Prod.ext h1 (Units.ext h2))
    · exact (v.ne_zero h2.symm).elim
    · rw [show x = u from Subtype.ext h1,h3]
  · rintro ⟨⟨g,hg⟩,ht⟩
    change g.trace = s at ht
    rw [trace_fin_two] at ht
    have hd : g 1 1 = s - g 0 0 := by linear_combination ht
    rw [det_fin_two,hd] at hg
    by_cases hy : g 0 1 = 0
    · have hx : g 0 0 ^ 2 - s * g 0 0 + 1 = 0 := by
        rw [hy] at hg
        linear_combination -hg
      refine ⟨.inr (⟨_,hx⟩,g 1 0), Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [fill,hy,hd]
    · refine ⟨.inl (g 0 0,Units.mk0 _ hy), Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [fill,hd]
      rw [div_eq_iff hy]
      linear_combination hg

theorem count (s : F) [Finite F] :
    Nat.card {g : SL(2,F) // g.val.trace = s} = Nat.card F ^ 2 - Nat.card F +
      Nat.card {x : F // x^2 - s*x + 1 = 0} * Nat.card F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (fill_bijective s)), Nat.card_sum, Nat.card_prod,
    Nat.card_prod, Nat.card_units, Nat.mul_sub, mul_one, sq]

theorem cases_by_roots (s : F) [Finite F] :
    let p := Nat.card F
    let r := Nat.card (Roots s)
    let k := Nat.card (Fiber s)
    (r = 0 → k = p^2 - p) ∧ (r = 1 → k = p^2) ∧ (r = 2 → k = p^2 + p) := by
  have h : Nat.card F ≤ Nat.card F ^ 2 := Nat.le_self_pow (by decide) _
  have he : Nat.card (Fiber s) = Nat.card F ^ 2 - Nat.card F + Nat.card (Roots s) * Nat.card F :=
    count s
  dsimp only
  refine ⟨fun hz ↦ ?_,fun ho ↦ ?_,fun ht ↦ ?_⟩
  · rw [he,hz]; omega
  · rw [he,ho]; omega
  · rw [he,ht]; omega
end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Trace
