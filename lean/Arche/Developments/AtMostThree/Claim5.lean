import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false

namespace Arche.Developments.AtMostThree.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.nearest.length.at-most-three`, stated in the problem
"How many vectors can avoid each other?". The proof is the one of the page: the rests
perpendicular to the last vector avoid each other too, in a space with one dimension less.
-/

open Module RealInnerProductSpace

universe u

/-- The bound, by induction on the dimension. -/
theorem card_le (n : ℕ) : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], finrank ℝ E = n → ∀ (m : ℕ) (v : Fin m → E),
    (∀ i j, i ≠ j → ⟪v i, v j⟫ < 0) → m ≤ n + 1 := by
  induction n with
  | zero =>
    intro E _ _ _ hE m v hv
    have : Subsingleton E := finrank_zero_iff.1 hE
    by_contra hm
    have h := hv ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    rw [Subsingleton.elim (v ⟨0, by omega⟩) 0, inner_zero_left] at h
    exact lt_irrefl _ h
  | succ n ih =>
    intro E _ _ _ hE m v hv
    obtain _ | k := m
    · omega
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · omega
    -- the last vector `w`, which is not 0
    have hvw : ∀ i : Fin k, ⟪v i.castSucc, v (Fin.last k)⟫ < 0 := fun i =>
      hv _ _ (Fin.castSucc_lt_last i).ne
    generalize v (Fin.last k) = w at hvw
    have hw : w ≠ 0 := by
      rintro rfl
      simpa using hvw ⟨0, hk⟩
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw
    -- the rests
    let a : Fin k → ℝ := fun i => ⟪v i.castSucc, w⟫ / ⟪w, w⟫
    have ha : ∀ i, a i < 0 := fun i => div_neg_of_neg_of_pos (hvw i) hww
    have haw : ∀ i, ⟪v i.castSucc, w⟫ = a i * ⟪w, w⟫ := fun i =>
      (div_mul_cancel₀ _ hww.ne').symm
    have hr : ∀ i, v i.castSucc - a i • w ∈ (ℝ ∙ w)ᗮ := fun i => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, haw, sub_self]
    have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
    have := ih (ℝ ∙ w)ᗮ (Submodule.finrank_orthogonal_span_singleton hw) k
      (fun i => ⟨v i.castSucc - a i • w, hr i⟩) fun i j hij => by
        change ⟪v i.castSucc - a i • w, v j.castSucc - a j • w⟫ < 0
        have h1 := hv i.castSucc j.castSucc fun h => hij (Fin.castSucc_injective k h)
        have h2 := mul_pos (mul_pos_of_neg_of_neg (ha i) (ha j)) hww
        have h3 : ⟪v i.castSucc - a i • w, v j.castSucc - a j • w⟫ =
            ⟪v i.castSucc, v j.castSucc⟫ - a i * a j * ⟪w, w⟫ := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_comm (v j.castSucc) w, haw, haw]
          ring
        rw [h3]
        linarith
    omega

/-- The three vectors of the plane. -/
noncomputable def plane : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[-1, 2], !₂[-1, -2]]

/-- The four vectors of the space. -/
noncomputable def space : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

/-- The claim `m5`. -/
theorem certificate :
    -- at most `n + 1` vectors, in every real inner product space of finite dimension `n`
    (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (m : ℕ) (v : Fin m → E), (∀ i j, i ≠ j → ⟪v i, v j⟫ < 0) → m ≤ finrank ℝ E + 1) ∧
    -- three such vectors in the plane, with the standard inner product
    (∀ i j, i ≠ j → ⟪plane i, plane j⟫ < 0) ∧
    -- four such vectors in the space; all products are -1
    (∀ i j, i ≠ j → ⟪space i, space j⟫ = -1) ∧
    (∀ i j, i ≠ j → ⟪space i, space j⟫ < 0) := by
  have hs : ∀ i j, i ≠ j → ⟪space i, space j⟫ = -1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [space, PiLp.inner_apply, Fin.sum_univ_succ]
  refine ⟨fun E _ _ _ m v hv => card_le _ E rfl m v hv, ?_, hs, fun i j hij => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [plane, PiLp.inner_apply, Fin.sum_univ_succ]
  · rw [hs i j hij]
    norm_num

end Arche.Developments.AtMostThree.Claim5
