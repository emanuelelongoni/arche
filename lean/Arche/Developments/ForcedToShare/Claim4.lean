import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim4

open Module Submodule

/-!
Certificate for the claim `m4` of `dev.lin.dimension.meeting.forced-to-share`, stated in the section
"Three subspaces".
-/

/-- Two lines, spanned by `v` and by `w`, meet only in 0 if no multiple of `v` other than 0 is a
multiple of `w`. -/
theorem line_inf_line {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v w : V}
    (h : ∀ a b : K, a • v = b • w → a = 0) : span K {v} ⊓ span K {w} = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := mem_span_singleton.1 h2
  simp [h a b hb.symm]

/-- The three lines in the plane: spanned by `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def line (K : Type*) [Field K] : Fin 3 → Submodule K (Fin 2 → K) :=
  ![span K {![1, 0]}, span K {![0, 1]}, span K {![1, 1]}]

/-- The three axes in space: spanned by `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`. -/
def axis (K : Type*) [Field K] : Fin 3 → Submodule K (Fin 3 → K) :=
  ![span K {![1, 0, 0]}, span K {![0, 1, 0]}, span K {![0, 0, 1]}]

theorem line_sup (K : Type*) [Field K] : line K 0 ⊔ line K 1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine mem_sup.2 ⟨v 0 • ![1, 0], smul_mem _ _ (mem_span_singleton_self _),
    v 1 • ![0, 1], smul_mem _ _ (mem_span_singleton_self _), ?_⟩
  ext i; fin_cases i <;> simp

theorem axis_sup (K : Type*) [Field K] : axis K 0 ⊔ axis K 1 ⊔ axis K 2 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine mem_sup.2 ⟨v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0],
    add_mem_sup (smul_mem _ _ (mem_span_singleton_self _))
      (smul_mem _ _ (mem_span_singleton_self _)),
    v 2 • ![0, 0, 1], smul_mem _ _ (mem_span_singleton_self _), ?_⟩
  ext i; fin_cases i <;> simp

theorem line_inf (K : Type*) [Field K] :
    line K 0 ⊓ line K 1 = ⊥ ∧ line K 0 ⊓ line K 2 = ⊥ ∧ line K 1 ⊓ line K 2 = ⊥ := by
  refine ⟨line_inf_line fun a b h => ?_, line_inf_line fun a b h => ?_,
    line_inf_line fun a b h => ?_⟩ <;>
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    first | exact h0 | exact h0.trans h1.symm | exact h1.trans h0.symm

theorem axis_inf (K : Type*) [Field K] :
    axis K 0 ⊓ axis K 1 = ⊥ ∧ axis K 0 ⊓ axis K 2 = ⊥ ∧ axis K 1 ⊓ axis K 2 = ⊥ := by
  refine ⟨line_inf_line fun a b h => ?_, line_inf_line fun a b h => ?_,
    line_inf_line fun a b h => ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 0
  · simpa using congrFun h 1

theorem line_finrank (K : Type*) [Field K] (i : Fin 3) : finrank K (line K i) = 1 := by
  fin_cases i
  · exact finrank_span_singleton fun h => one_ne_zero (congrFun h 0)
  · exact finrank_span_singleton fun h => one_ne_zero (congrFun h 1)
  · exact finrank_span_singleton fun h => one_ne_zero (congrFun h 0)

theorem axis_finrank (K : Type*) [Field K] (i : Fin 3) : finrank K (axis K i) = 1 := by
  fin_cases i
  · exact finrank_span_singleton fun h => one_ne_zero (congrFun h 0)
  · exact finrank_span_singleton fun h => one_ne_zero (congrFun h 1)
  · exact finrank_span_singleton fun h => one_ne_zero (congrFun h 2)

/-- `Profile U V W u v w uv uw vw uvw` lists the seven dimensions: of the three subspaces, of the
three intersections of two of them, and of the intersection of all three. -/
def Profile {K X : Type*} [Field K] [AddCommGroup X] [Module K X] (U V W : Submodule K X)
    (u v w uv uw vw uvw : ℕ) : Prop :=
  finrank K U = u ∧ finrank K V = v ∧ finrank K W = w ∧
    finrank K (U ⊓ V : Submodule K X) = uv ∧ finrank K (U ⊓ W : Submodule K X) = uw ∧
    finrank K (V ⊓ W : Submodule K X) = vw ∧ finrank K (U ⊓ V ⊓ W : Submodule K X) = uvw

theorem line_profile (K : Type*) [Field K] :
    Profile (line K 0) (line K 1) (line K 2) 1 1 1 0 0 0 0 := by
  obtain ⟨h1, h2, h3⟩ := line_inf K
  refine ⟨line_finrank K 0, line_finrank K 1, line_finrank K 2, ?_, ?_, ?_, ?_⟩
  · rw [h1, finrank_bot]
  · rw [h2, finrank_bot]
  · rw [h3, finrank_bot]
  · rw [h1, bot_inf_eq, finrank_bot]

theorem axis_profile (K : Type*) [Field K] :
    Profile (axis K 0) (axis K 1) (axis K 2) 1 1 1 0 0 0 0 := by
  obtain ⟨h1, h2, h3⟩ := axis_inf K
  refine ⟨axis_finrank K 0, axis_finrank K 1, axis_finrank K 2, ?_, ?_, ?_, ?_⟩
  · rw [h1, finrank_bot]
  · rw [h2, finrank_bot]
  · rw [h3, finrank_bot]
  · rw [h1, bot_inf_eq, finrank_bot]

theorem line_sum (K : Type*) [Field K] :
    finrank K (line K 0 ⊔ line K 1 ⊔ line K 2 : Submodule K (Fin 2 → K)) = 2 := by
  rw [line_sup, top_sup_eq, finrank_top, finrank_fin_fun]

theorem axis_sum (K : Type*) [Field K] :
    finrank K (axis K 0 ⊔ axis K 1 ⊔ axis K 2 : Submodule K (Fin 3 → K)) = 3 := by
  rw [axis_sup, finrank_top, finrank_fin_fun]

/-- The claim `m4`. -/
theorem certificate (K : Type*) [Field K] :
    -- the lines and the axes have the same seven dimensions
    Profile (line K 0) (line K 1) (line K 2) 1 1 1 0 0 0 0 ∧
    Profile (axis K 0) (axis K 1) (axis K 2) 1 1 1 0 0 0 0 ∧
    -- but the sums have dimension 2 and 3
    finrank K (line K 0 ⊔ line K 1 ⊔ line K 2 : Submodule K (Fin 2 → K)) = 2 ∧
    finrank K (axis K 0 ⊔ axis K 1 ⊔ axis K 2 : Submodule K (Fin 3 → K)) = 3 ∧
    -- so no function of the seven dimensions gives that of the sum, not even in the spaces `K^n`
    (¬ ∃ F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, ∀ (n : ℕ) (U V W : Submodule K (Fin n → K)),
      finrank K (U ⊔ V ⊔ W : Submodule K (Fin n → K)) =
        F (finrank K U) (finrank K V) (finrank K W)
          (finrank K (U ⊓ V : Submodule K (Fin n → K)))
          (finrank K (U ⊓ W : Submodule K (Fin n → K)))
          (finrank K (V ⊓ W : Submodule K (Fin n → K)))
          (finrank K (U ⊓ V ⊓ W : Submodule K (Fin n → K)))) ∧
    -- the third line lies in the sum of the first two and meets each of them only in 0
    line K 2 ≤ line K 0 ⊔ line K 1 ∧
    line K 2 ⊓ line K 0 = ⊥ ∧ line K 2 ⊓ line K 1 = ⊥ ∧
    line K 2 ⊓ (line K 0 ⊔ line K 1) ≠ (line K 2 ⊓ line K 0) ⊔ (line K 2 ⊓ line K 1) := by
  obtain ⟨-, h2, h3⟩ := line_inf K
  rw [inf_comm] at h2 h3
  refine ⟨line_profile K, axis_profile K, line_sum K, axis_sum K, ?_, ?_, h2, h3, ?_⟩
  · rintro ⟨F, hF⟩
    have a := hF 2 (line K 0) (line K 1) (line K 2)
    have b := hF 3 (axis K 0) (axis K 1) (axis K 2)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := line_profile K
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := axis_profile K
    rw [line_sum, a1, a2, a3, a4, a5, a6, a7] at a
    rw [axis_sum, b1, b2, b3, b4, b5, b6, b7] at b
    omega
  · rw [line_sup]; exact le_top
  · rw [line_sup, inf_top_eq, h2, h3, sup_bot_eq]
    intro h
    have := line_finrank K 2
    rw [h, finrank_bot] at this
    omega

end Arche.Developments.ForcedToShare.Claim4
