import Arche.Lessons.Astra.AnaPiecesComputation1.Energy
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Grid

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes

open Set Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry

noncomputable section

def square : Set P := {x | x 0 ∈ Ioo (0:ℝ) 1 ∧ x 1 ∈ Ioo (0:ℝ) 1}

def node (m i j : ℕ) : P := !₂[(i:ℝ)/m,(j:ℝ)/m]

def values (m : ℕ) (v : P → ℝ) : Grid.Field := fun i j => v (node m i j)

theorem boundary {m : ℕ} (hm : 0 < m) {ι : Type} [Fintype ι] {h σ : ℝ}
    (M : Mesh ι square h σ) {f : P → ℝ} (hf : V M f) :
    ∀ i ≤ m, values m f i 0 = 0 ∧ values m f i m = 0 ∧
      values m f 0 i = 0 ∧ values m f m i = 0 := by
  have hn : (m : ℝ) ≠ 0 := by positivity
  intro i _
  unfold values
  refine ⟨hf.1 _ ?_, hf.1 _ ?_, hf.1 _ ?_, hf.1 _ ?_⟩ <;> simp [square, node, hn]

theorem make {m : ℕ} (hm : 0 < m) {ι : Type} [Fintype ι] {h σ : ℝ}
    (M : Mesh ι square h σ) (cover : ∀ i ≤ m, ∀ j ≤ m, ∃ k, node m i j ∈ (M.cell k).corners)
    {v : Grid.Field} (hv : Grid.Solves m v) : ∃ f, V M f ∧ Grid.Solves m (values m f) := by
  classical
  let u (x : P) := if x ∈ square then v ⌊x 0 * m⌋₊ ⌊x 1 * m⌋₊ else 0
  have hu : ∀ x ∈ frontier square, u x = 0 := by
    intro x hx
    unfold u
    exact ite_eq_right (fun h => hx.2 (by rw [M.o.interior_eq]; exact h))
  obtain ⟨f,hf,hit⟩ := interpolate M u hu
  have eq (i : ℕ) (hi : i ≤ m) (j : ℕ) (hj : j ≤ m) : values m f i j = v i j := by
    obtain ⟨k,hk⟩ := cover i hi j hj
    unfold values
    rw [hit k hk]
    have hp : (0 : ℝ) < m := by positivity
    unfold u
    split
    · simp [node, div_mul_cancel₀ _ hp.ne']
    · rename_i ho
      rcases Nat.eq_zero_or_pos i with rfl | h₁
      · exact (hv.1 j hj).2.2.1.symm
      rcases hi.eq_or_lt with rfl | h₂
      · exact (hv.1 j hj).2.2.2.symm
      rcases Nat.eq_zero_or_pos j with rfl | h₃
      · exact (hv.1 i hi).1.symm
      rcases hj.eq_or_lt with rfl | h₄
      · exact (hv.1 i hi).2.1.symm
      exact (ho (by simp [square, node, div_pos_iff_of_pos_right hp, div_lt_one hp,
        h₁, h₂, h₃, h₄])).elim
  refine ⟨f, hf, boundary hm M hf, ?_⟩
  intro i hi j hj
  rw [eq (i+1) (by omega) (j+1) (by omega), eq i (by omega) (j+1) (by omega),
    eq (i+2) (by omega) (j+1) (by omega), eq (i+1) (by omega) j (by omega),
    eq (i+1) (by omega) (j+2) (by omega)]
  exact hv.2 i hi j hj

end

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes
