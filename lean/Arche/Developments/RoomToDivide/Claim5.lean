import Arche.Lessons.First.W7Extensions.FalseQuadratic

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
section "Where nothing can be halved".
-/

open Module
open Arche.Lessons.First.W7Extensions (FalseQuadratic.L FalseQuadratic.elements
  FalseQuadratic.two_zero FalseQuadratic.w_sq FalseQuadratic.w_not_mem)

/-- `F` is a field with exactly the four different elements `0, 1, w, w + 1`, in which `1 + 1 = 0`
and `w² = w + 1`. -/
structure FourElements (F : Type*) [Field F] (w : F) : Prop where
  all : ∀ z : F, z = 0 ∨ z = 1 ∨ z = w ∨ z = w + 1
  different : [0, 1, w, w + 1].Nodup
  two : (1 : F) + 1 = 0
  square : w ^ 2 = w + 1

/-- Such a field exists: the polynomials over `ℤ/2` modulo `X² + X + 1`, with the class of `X`. -/
theorem exists_four : ∃ (F : Type) (_ : Field F) (w : F), FourElements F w := by
  refine ⟨FalseQuadratic.L, inferInstance, Arche.Lessons.First.W7Extensions.FalseQuadratic.w,
    FalseQuadratic.elements, ?_, ?_, FalseQuadratic.w_sq⟩
  · have two : (1 : FalseQuadratic.L) + 1 = 0 := by
      rw [one_add_one_eq_two, FalseQuadratic.two_zero]
    have w0 : Arche.Lessons.First.W7Extensions.FalseQuadratic.w ≠ 0 :=
      fun h => FalseQuadratic.w_not_mem ⟨0, by rw [map_zero, h]⟩
    have w1 : Arche.Lessons.First.W7Extensions.FalseQuadratic.w ≠ 1 :=
      fun h => FalseQuadratic.w_not_mem ⟨1, by rw [map_one, h]⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨zero_ne_one, w0.symm, fun h => w1 ?_⟩, ⟨w1.symm, fun h => w0 ?_⟩, fun h => ?_⟩
    · linear_combination -h - two
    · linear_combination -h
    · exact one_ne_zero (α := FalseQuadratic.L) (by linear_combination -h)
  · rw [one_add_one_eq_two, FalseQuadratic.two_zero]

section
variable {F : Type*} [Field F] {w : F}

/-- The field `{0, 1}` inside `F`. -/
def small (h : FourElements F w) : Subfield F where
  carrier := {0, 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [h.two]
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  neg_mem' := by
    rintro _ (rfl | rfl)
    · simp
    · exact Or.inr (neg_eq_of_add_eq_zero_left h.two)
  inv_mem' := by
    rintro _ (rfl | rfl) <;> simp

end

/-- The claim `m5`. -/
theorem certificate :
    -- such a field exists
    (∃ (F : Type) (_ : Field F) (w : F), FourElements F w) ∧
    -- and in every such field `F`
    ∀ (F : Type*) [Field F] (w : F), FourElements F w →
      -- multiplication by `w` sends 1 to `w`, `w` to `w + 1` and `w + 1` to 1
      (w * 1 = w ∧ w * w = w + 1 ∧ w * (w + 1) = 1) ∧
      -- the sum of any two different ones among `1, w, w + 1` is the third
      (1 + w = w + 1 ∧ w + (w + 1) = 1 ∧ 1 + (w + 1) = w) ∧
      -- the four squares
      ((0 : F) ^ 2 = 0 ∧ (1 : F) ^ 2 = 1 ∧ w ^ 2 = w + 1 ∧ (w + 1) ^ 2 = w) ∧
      -- only 0 and 1 have a square in `{0, 1}`
      (∀ z : F, z ^ 2 ∈ ({0, 1} : Set F) ↔ z = 0 ∨ z = 1) ∧
      -- `{0, 1}` is a field `P` in `F`, with the basis `1, w` of `F` over it
      ∃ P : Subfield F, (P : Set F) = {0, 1} ∧
        (∃ b : Basis (Fin 2) P F, b 0 = 1 ∧ b 1 = w) ∧
        -- and no `s` with its square in `{0, 1}` generates `F` together with `{0, 1}`
        ¬ ∃ s : F, s ^ 2 ∈ ({0, 1} : Set F) ∧ Subfield.closure ({0, 1} ∪ {s}) = ⊤ := by
  refine ⟨exists_four, fun F _ w h => ?_⟩
  have two := h.two
  have sq := h.square
  have d := h.different
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at d
  obtain ⟨⟨-, d02, d03⟩, ⟨d12, d13⟩, -⟩ := d
  have sq' : (w + 1) ^ 2 = w := by linear_combination sq + (w + 1) * two
  have squares : ∀ z : F, z ^ 2 ∈ ({0, 1} : Set F) ↔ z = 0 ∨ z = 1 := by
    intro z
    constructor
    · intro hz
      rcases h.all z with h0 | h1 | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr h1
      · rw [sq] at hz
        exact (hz.elim (fun e => d03 e.symm) fun e => d13 e.symm).elim
      · rw [sq'] at hz
        exact (hz.elim (fun e => d02 e.symm) fun e => d12 e.symm).elim
    · rintro (rfl | rfl) <;> simp
  have wP : w ∉ small h := fun hw => hw.elim (fun e => d02 e.symm) fun e => d12 e.symm
  refine ⟨⟨mul_one w, by rw [← sq, pow_two], by linear_combination sq + w * two⟩,
    ⟨add_comm _ _, by linear_combination w * two, by linear_combination two⟩,
    ⟨by simp, by simp, sq, sq'⟩, squares, small h, rfl, ?_, ?_⟩
  · have ind : LinearIndependent (small h) ![(1 : F), w] := by
      rw [LinearIndependent.pair_iff]
      intro x y hxy
      simp only [Subfield.smul_def, smul_eq_mul, mul_one] at hxy
      have hy : y = 0 := by
        by_contra hy
        refine wP ?_
        have hy' : (y : F) ≠ 0 := fun e => hy (Subtype.ext e)
        have : w = ((-x / y : small h) : F) := by
          push_cast
          rw [eq_div_iff hy']
          linear_combination hxy
        exact Set.mem_of_eq_of_mem (s := (small h : Set F)) this (Subtype.prop _)
      subst hy
      exact ⟨Subtype.ext (by simpa using hxy), rfl⟩
    have span : ⊤ ≤ Submodule.span (small h) (Set.range ![(1 : F), w]) := by
      intro z _
      have m0 : (1 : F) ∈ Submodule.span (small h) (Set.range ![(1 : F), w]) :=
        Submodule.subset_span ⟨0, rfl⟩
      have m1 : w ∈ Submodule.span (small h) (Set.range ![(1 : F), w]) :=
        Submodule.subset_span ⟨1, rfl⟩
      rcases h.all z with rfl | rfl | rfl | rfl
      · exact zero_mem _
      · exact m0
      · exact m1
      · exact add_mem m1 m0
    exact ⟨Basis.mk ind span, by simp, by simp⟩
  · rintro ⟨s, hs, top⟩
    refine wP ?_
    have : Subfield.closure ({0, 1} ∪ {s}) ≤ small h := by
      rw [Subfield.closure_le]
      rintro z (hz | rfl)
      · exact hz
      · exact (squares z).mp hs
    exact this (top ▸ Subfield.mem_top w)

end Arche.Developments.RoomToDivide.Claim5
