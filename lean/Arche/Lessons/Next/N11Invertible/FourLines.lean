import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! A matrix that keeps four lines in space without being scalar (lane n11-invertible). -/

namespace Arche.Lessons.Next.N11Invertible.FourLines

open Module Submodule

/-- The space `ℝ³`. -/
abbrev V := Fin 3 → ℝ

/-- The line through `0` and `v`. -/
abbrev line (v : V) : Submodule ℝ V := span ℝ {v}

abbrev e₁ : V := ![1, 0, 0]
abbrev e₂ : V := ![0, 1, 0]
abbrev e₃ : V := ![0, 0, 1]

/-- The claim: an invertible real `3 × 3` matrix that maps four different lines, not all in one
plane, into themselves is a scalar matrix. -/
def Claim : Prop :=
  ∀ g : Matrix (Fin 3) (Fin 3) ℝ, IsUnit g → ∀ L : Fin 4 → Submodule ℝ V,
    Function.Injective L → (∀ i, finrank ℝ (L i) = 1) →
    (∀ i, (L i).map g.mulVecLin ≤ L i) →
    (¬ ∃ P : Submodule ℝ V, finrank ℝ P = 2 ∧ ∀ i, L i ≤ P) →
    ∃ c : ℝ, g = Matrix.scalar (Fin 3) c

/-- The matrix `diag(1, 1, 2)`. -/
def g : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 2]

/-- The lines through `e₁`, `e₂`, `e₁ + e₂` and `e₃`. -/
def L : Fin 4 → Submodule ℝ V := ![line e₁, line e₂, line (e₁ + e₂), line e₃]

/-- `g` fixes `e₁`, `e₂`, `e₁ + e₂` and doubles `e₃`. -/
theorem images : g.mulVec e₁ = e₁ ∧ g.mulVec e₂ = e₂ ∧ g.mulVec (e₁ + e₂) = e₁ + e₂ ∧
    g.mulVec e₃ = (2 : ℝ) • e₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [g, Matrix.mulVec_diagonal]

theorem invertible : IsUnit g := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [g, Matrix.det_diagonal, Fin.prod_univ_three]

/-- An eigenvector with a non-zero factor spans a line that is mapped onto itself. -/
theorem line_kept {m : Matrix (Fin 3) (Fin 3) ℝ} {v : V} {c : ℝ} (hc : c ≠ 0)
    (h : m.mulVec v = c • v) : (line v).map m.mulVecLin = line v := by
  rw [line, map_span, Set.image_singleton, Matrix.mulVecLin_apply, h]
  exact span_singleton_smul_eq (IsUnit.mk0 c hc) v

theorem kept : ∀ i, (L i).map g.mulVecLin = L i := by
  obtain ⟨h1, h2, h3, h4⟩ := images
  intro i
  fin_cases i
  · exact line_kept one_ne_zero (by rw [h1, one_smul])
  · exact line_kept one_ne_zero (by rw [h2, one_smul])
  · exact line_kept one_ne_zero (by rw [h3, one_smul])
  · exact line_kept two_ne_zero h4

theorem are_lines : ∀ i, finrank ℝ (L i) = 1 := by
  intro i
  fin_cases i <;> refine finrank_span_singleton (fun h => ?_)
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 0
  · simpa using congrFun h 2

/-- Two spanning vectors of one line are proportional. -/
theorem prop_of_eq {v w : V} (h : line v = line w) : ∃ c : ℝ, c • w = v :=
  mem_span_singleton.1 (h.le (mem_span_singleton_self v))

theorem different : Function.Injective L := by
  have h01 : line e₁ ≠ line e₂ := fun h => by
    obtain ⟨c, hc⟩ := prop_of_eq h; simpa using congrFun hc 0
  have h02 : line e₁ ≠ line (e₁ + e₂) := fun h => by
    obtain ⟨c, hc⟩ := prop_of_eq h.symm; simpa using congrFun hc 1
  have h03 : line e₁ ≠ line e₃ := fun h => by
    obtain ⟨c, hc⟩ := prop_of_eq h; simpa using congrFun hc 0
  have h12 : line e₂ ≠ line (e₁ + e₂) := fun h => by
    obtain ⟨c, hc⟩ := prop_of_eq h.symm; simpa using congrFun hc 0
  have h13 : line e₂ ≠ line e₃ := fun h => by
    obtain ⟨c, hc⟩ := prop_of_eq h; simpa using congrFun hc 1
  have h23 : line (e₁ + e₂) ≠ line e₃ := fun h => by
    obtain ⟨c, hc⟩ := prop_of_eq h; simpa using congrFun hc 0
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij h01
    | exact absurd hij h02
    | exact absurd hij h03
    | exact absurd hij h12
    | exact absurd hij h13
    | exact absurd hij h23
    | exact absurd hij.symm h01
    | exact absurd hij.symm h02
    | exact absurd hij.symm h03
    | exact absurd hij.symm h12
    | exact absurd hij.symm h13
    | exact absurd hij.symm h23

/-- `e₁, e₂, e₃` span the space, so no plane contains the four lines. -/
theorem no_plane : ¬ ∃ P : Submodule ℝ V, finrank ℝ P = 2 ∧ ∀ i, L i ≤ P := by
  rintro ⟨P, hP, h⟩
  have m1 : e₁ ∈ P := h 0 (mem_span_singleton_self e₁)
  have m2 : e₂ ∈ P := h 1 (mem_span_singleton_self e₂)
  have m3 : e₃ ∈ P := h 3 (mem_span_singleton_self e₃)
  have top : P = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e₁ + v 1 • e₂ + v 2 • e₃ := by
      ext i; fin_cases i <;> simp
    rw [hv]
    exact P.add_mem (P.add_mem (P.smul_mem _ m1) (P.smul_mem _ m2)) (P.smul_mem _ m3)
  rw [top, finrank_top] at hP
  simp at hP

theorem not_scalar : ¬ ∃ c : ℝ, g = Matrix.scalar (Fin 3) c := by
  rintro ⟨c, h⟩
  have h0 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 2) 2
  simp [g] at h0 h2
  linarith

/-- Three of the four lines lie in one plane: the four lines are no frame. -/
theorem no_frame : ∃ P : Submodule ℝ V, finrank ℝ P = 2 ∧ L 0 ≤ P ∧ L 1 ≤ P ∧ L 2 ≤ P := by
  have li : LinearIndependent ℝ ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  have m1 : e₁ ∈ span ℝ (Set.range ![e₁, e₂]) := subset_span ⟨0, rfl⟩
  have m2 : e₂ ∈ span ℝ (Set.range ![e₁, e₂]) := subset_span ⟨1, rfl⟩
  exact ⟨span ℝ (Set.range ![e₁, e₂]), by simpa using finrank_span_eq_card li,
    (span_singleton_le_iff_mem _ _).2 m1, (span_singleton_le_iff_mem _ _).2 m2,
    (span_singleton_le_iff_mem _ _).2 (add_mem m1 m2)⟩

section Argument

variable (b : Basis (Fin 3) ℝ V) (f : V →ₗ[ℝ] V) (l : Fin 3 → ℝ) (hf : ∀ i, f (b i) = l i • b i)
include hf

/-- The line of the sum of two basis eigenvectors compares only their two eigenvalues. -/
theorem compares_two : (line (b 0 + b 1)).map f ≤ line (b 0 + b 1) ↔ l 0 = l 1 := by
  rw [line, map_span, Set.image_singleton, span_singleton_le_iff_mem, mem_span_singleton,
    map_add, hf, hf]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrArg (fun v => b.repr v 0) hc
    have h1 := congrArg (fun v => b.repr v 1) hc
    simp at h0 h1
    rw [← h0, ← h1]
  · intro h
    exact ⟨l 0, by rw [smul_add, ← h]⟩

/-- The line of the sum of all three basis eigenvectors compares all three eigenvalues, and then
the map multiplies every vector by one number. -/
theorem compares_three : (line (b 0 + b 1 + b 2)).map f ≤ line (b 0 + b 1 + b 2) ↔
    ∃ c : ℝ, ∀ v, f v = c • v := by
  rw [line, map_span, Set.image_singleton, span_singleton_le_iff_mem, mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [map_add, map_add, hf, hf, hf] at hc
    have h0 := congrArg (fun v => b.repr v 0) hc
    have h1 := congrArg (fun v => b.repr v 1) hc
    have h2 := congrArg (fun v => b.repr v 2) hc
    simp at h0 h1 h2
    refine ⟨c, fun v => ?_⟩
    have : f = c • LinearMap.id := b.ext fun i => by
      fin_cases i <;> simp [hf, ← h0, ← h1, ← h2]
    rw [this]; rfl
  · rintro ⟨c, hc⟩
    exact ⟨c, (hc _).symm⟩

end Argument

/-- Certifies `grp.invertible.false-four-lines.witness`: `diag(1, 1, 2)` refutes the claim. -/
theorem witness :
    (IsUnit g ∧ Function.Injective L ∧ (∀ i, finrank ℝ (L i) = 1) ∧
      (∀ i, (L i).map g.mulVecLin = L i) ∧
      (¬ ∃ P : Submodule ℝ V, finrank ℝ P = 2 ∧ ∀ i, L i ≤ P) ∧
      ¬ ∃ c : ℝ, g = Matrix.scalar (Fin 3) c) ∧
    ¬ Claim ∧
    (∃ P : Submodule ℝ V, finrank ℝ P = 2 ∧ L 0 ≤ P ∧ L 1 ≤ P ∧ L 2 ≤ P) ∧
    ∀ (b : Basis (Fin 3) ℝ V) (f : V →ₗ[ℝ] V) (l : Fin 3 → ℝ), (∀ i, f (b i) = l i • b i) →
      ((line (b 0 + b 1)).map f ≤ line (b 0 + b 1) ↔ l 0 = l 1) ∧
      ((line (b 0 + b 1 + b 2)).map f ≤ line (b 0 + b 1 + b 2) ↔ ∃ c : ℝ, ∀ v, f v = c • v) :=
  ⟨⟨invertible, different, are_lines, kept, no_plane, not_scalar⟩,
    fun h => not_scalar (h g invertible L different are_lines (fun i => (kept i).le) no_plane),
    no_frame, fun b f l hf => ⟨compares_two b f l hf, compares_three b f l hf⟩⟩

end Arche.Lessons.Next.N11Invertible.FourLines
