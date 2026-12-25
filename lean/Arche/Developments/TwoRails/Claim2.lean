import Arche.Lessons.First.G1Affine.Averages
import Arche.Lessons.First.G1Infinity.Height
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.infinity.height.two-rails`, stated in the section "Lines
through zero as points".

From the certificates of the atoms: `lift K O P` is the vector `ι(P) = (1, P - O)` of `K × V`,
`hat K O P` is the point `K ι(P)` of `ℙ(K × V)`, and `average s l P` is the average of the points
`P i`, `i ∈ s`, with the weights `l i`. The height of `(t, v)` is `t`.
-/

open Finset LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Averages (average average_eq pointFrom vectorFrom_indep)
open Arche.Lessons.First.G1Infinity.Height (lift hat lift_ne_zero)

/-- The sum of the vectors `l_i ι(P_i)` is `(∑ l_i, ∑ l_i (P_i - O))`. -/
theorem sum_lift {K V X ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (O : X) (s : Finset ι) (l : ι → K) (P : ι → X) :
    ∑ i ∈ s, l i • lift K O (P i) = (∑ i ∈ s, l i, ∑ i ∈ s, l i • (P i -ᵥ O)) := by
  ext
  · simp [lift, Prod.fst_sum]
  · simp [lift, Prod.snd_sum]

/-- The claim `m2`. -/
theorem certificate :
    (∀ (K V X ι : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (O : X),
      -- `ι(P) = (1, P - O)`
      (∀ P : X, lift K O P = (1, P -ᵥ O)) ∧
      -- let `P_i` be points and `l_i` weights, where `i` runs through a finite set `s`
      ∀ (s : Finset ι) (l : ι → K) (P : ι → X),
        -- the height of the sum of the vectors `l_i ι(P_i)` is the sum of the weights
        (∑ i ∈ s, l i • lift K O (P i)).1 = ∑ i ∈ s, l i ∧
        -- if it is 1, the sum is `ι` of the average, the point `O' + ∑ l_i (P_i - O')` for every
        -- origin `O'`
        (∑ i ∈ s, l i = 1 → ∑ i ∈ s, l i • lift K O (P i) = lift K O (average s l P) ∧
          ∀ O' : X, average s l P = (∑ i ∈ s, l i • (P i -ᵥ O')) +ᵥ O') ∧
        -- if it is 0, the sum is `(0, ∑ l_i (P_i - O))`, and this shift does not depend on `O`
        (∑ i ∈ s, l i = 0 →
          ∑ i ∈ s, l i • lift K O (P i) = (0, ∑ i ∈ s, l i • (P i -ᵥ O)) ∧
          ∀ O' : X, ∑ i ∈ s, l i • (P i -ᵥ O') = ∑ i ∈ s, l i • (P i -ᵥ O))) ∧
    -- `[2 : 6 : 4] = [1 : 3 : 2]`, and this is the point `x = 3`, `y = 2` of the plane `ℝ²`
    ∃ (h : ((2, 6, 4) : ℝ × ℝ × ℝ) ≠ 0) (h' : ((1, 3, 2) : ℝ × ℝ × ℝ) ≠ 0),
      Projectivization.mk ℝ _ h = Projectivization.mk ℝ _ h' ∧
      Projectivization.mk ℝ _ h' = hat ℝ (0 : ℝ × ℝ) (3, 2) := by
  refine ⟨fun K V X ι _ _ _ _ O => ⟨fun P => rfl, fun s l P => ⟨?_, fun h => ⟨?_, fun O' => ?_⟩,
    fun h => ⟨?_, fun O' => vectorFrom_indep h P O O'⟩⟩⟩, by simp, by simp, ?_, ?_⟩
  · rw [sum_lift]
  · rw [sum_lift, h, average_eq h P O, lift, pointFrom, vadd_vsub]
    rfl
  · exact average_eq h P O'
  · rw [sum_lift, h]
  · refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨2, ?_⟩
    ext <;> norm_num
  · refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
    ext <;> simp [lift]

end Arche.Developments.TwoRails.Claim2
