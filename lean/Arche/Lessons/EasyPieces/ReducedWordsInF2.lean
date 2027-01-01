import Mathlib

/-! Certificate of `x.grp.free.free-group.01.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.ReducedWordsInF2

namespace Exercise19

inductive Gen
  | a
  | b
  deriving DecidableEq

abbrev F := FreeGroup Gen

def a : F := FreeGroup.of Gen.a
def b : F := FreeGroup.of Gen.b

def u : F := a ^ 2 * b⁻¹
def v : F := b * a⁻¹ * b

/-- The letters used in reduced words: `wA = a`, `wB = b`, `wAi = a⁻¹`, `wBi = b⁻¹`. -/
def wA : Gen × Bool := (Gen.a, true)
def wB : Gen × Bool := (Gen.b, true)
def wAi : Gen × Bool := (Gen.a, false)
def wBi : Gen × Bool := (Gen.b, false)

lemma toWord_uv : (u * v).toWord = [wA, wB] := by
  simp [u, v, a, b, wA, wB, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_vu : (v * u).toWord = [wB, wAi, wB, wA, wA, wBi] := by
  simp [u, v, a, b, wB, wAi, wA, wBi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_u_inv : u⁻¹.toWord = [wB, wAi, wAi] := by
  simp [u, a, b, wB, wAi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_v_inv : v⁻¹.toWord = [wBi, wA, wBi] := by
  simp [v, a, b, wBi, wA, FreeGroup.toWord_mul, FreeGroup.invRev]

lemma toWord_uvuinv : (u * v * u⁻¹).toWord = [wA, wB, wB, wAi, wAi] := by
  simp [u, v, a, b, wA, wB, wAi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_v_sq : (v ^ 2).toWord = [wB, wAi, wB, wB, wAi, wB] := by
  simp [v, a, b, wB, wAi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_ab : (a * b).toWord = [wA, wB] := by
  simp [a, b, wA, wB, FreeGroup.toWord_mul]

lemma toWord_ba_inv_b_a2_b_inv :
    (b * a⁻¹ * b * a ^ 2 * b⁻¹).toWord = [wB, wAi, wB, wA, wA, wBi] := by
  simp [a, b, wB, wAi, wA, wBi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_b_a2_inv : (b * (a ^ 2)⁻¹).toWord = [wB, wAi, wAi] := by
  simp [a, b, wB, wAi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_b_inv_a_b_inv : (b⁻¹ * a * b⁻¹).toWord = [wBi, wA, wBi] := by
  simp [a, b, wBi, wA, FreeGroup.toWord_mul, FreeGroup.invRev]

lemma toWord_a_b2_a2_inv :
    (a * b ^ 2 * (a ^ 2)⁻¹).toWord = [wA, wB, wB, wAi, wAi] := by
  simp [a, b, wA, wB, wAi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma toWord_b_a_inv_b2_a_inv_b :
    (b * a⁻¹ * b ^ 2 * a⁻¹ * b).toWord = [wB, wAi, wB, wB, wAi, wB] := by
  simp [a, b, wB, wAi, FreeGroup.toWord_mul, FreeGroup.toWord_pow,
    FreeGroup.invRev]

lemma isReduced_ab : FreeGroup.IsReduced [wA, wB] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  decide

lemma isReduced_vu : FreeGroup.IsReduced [wB, wAi, wB, wA, wA, wBi] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  decide

lemma isReduced_u_inv : FreeGroup.IsReduced [wB, wAi, wAi] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  decide

lemma isReduced_v_inv : FreeGroup.IsReduced [wBi, wA, wBi] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  decide

lemma isReduced_uvuinv : FreeGroup.IsReduced [wA, wB, wB, wAi, wAi] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  decide

lemma isReduced_v_sq : FreeGroup.IsReduced [wB, wAi, wB, wB, wAi, wB] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  decide

lemma eq_of_toWord_eq {x y : F} (h : x.toWord = y.toWord) : x = y :=
  FreeGroup.toWord_injective h

lemma uv_eq : u * v = a * b := by
  apply eq_of_toWord_eq
  rw [toWord_uv, toWord_ab]

lemma vu_eq : v * u = b * a⁻¹ * b * a ^ 2 * b⁻¹ := by
  apply eq_of_toWord_eq
  rw [toWord_vu, toWord_ba_inv_b_a2_b_inv]

lemma u_inv_eq : u⁻¹ = b * (a ^ 2)⁻¹ := by
  apply eq_of_toWord_eq
  rw [toWord_u_inv, toWord_b_a2_inv]

lemma v_inv_eq : v⁻¹ = b⁻¹ * a * b⁻¹ := by
  apply eq_of_toWord_eq
  rw [toWord_v_inv, toWord_b_inv_a_b_inv]

lemma uvu_inv_eq : u * v * u⁻¹ = a * b ^ 2 * (a ^ 2)⁻¹ := by
  apply eq_of_toWord_eq
  rw [toWord_uvuinv, toWord_a_b2_a2_inv]

lemma v_sq_eq : v ^ 2 = b * a⁻¹ * b ^ 2 * a⁻¹ * b := by
  apply eq_of_toWord_eq
  rw [toWord_v_sq, toWord_b_a_inv_b2_a_inv_b]

theorem main :
    -- (a) uv = ab, reduced word of length 2
    ((u * v).toWord = [wA, wB] ∧
      u * v = a * b ∧
      (u * v).toWord.length = 2 ∧
      FreeGroup.IsReduced [wA, wB]) ∧
    -- (b) vu = b a⁻¹ b a² b⁻¹, reduced word of length 6
    ((v * u).toWord = [wB, wAi, wB, wA, wA, wBi] ∧
      v * u = b * a⁻¹ * b * a ^ 2 * b⁻¹ ∧
      (v * u).toWord.length = 6 ∧
      FreeGroup.IsReduced [wB, wAi, wB, wA, wA, wBi]) ∧
    -- (c) u⁻¹ = b a⁻² and v⁻¹ = b⁻¹ a b⁻¹
    (u⁻¹.toWord = [wB, wAi, wAi] ∧
      u⁻¹ = b * (a ^ 2)⁻¹ ∧
      u⁻¹.toWord.length = 3 ∧
      FreeGroup.IsReduced [wB, wAi, wAi] ∧
      v⁻¹.toWord = [wBi, wA, wBi] ∧
      v⁻¹ = b⁻¹ * a * b⁻¹ ∧
      v⁻¹.toWord.length = 3 ∧
      FreeGroup.IsReduced [wBi, wA, wBi]) ∧
    -- (d) u v u⁻¹ = a b² a⁻², reduced word of length 5
    ((u * v * u⁻¹).toWord = [wA, wB, wB, wAi, wAi] ∧
      u * v * u⁻¹ = a * b ^ 2 * (a ^ 2)⁻¹ ∧
      (u * v * u⁻¹).toWord.length = 5 ∧
      FreeGroup.IsReduced [wA, wB, wB, wAi, wAi]) ∧
    -- (e) v² = b a⁻¹ b² a⁻¹ b, reduced word of length 6
    ((v ^ 2).toWord = [wB, wAi, wB, wB, wAi, wB] ∧
      v ^ 2 = b * a⁻¹ * b ^ 2 * a⁻¹ * b ∧
      (v ^ 2).toWord.length = 6 ∧
      FreeGroup.IsReduced [wB, wAi, wB, wB, wAi, wB]) := by
  refine ⟨⟨toWord_uv, uv_eq, by simp [toWord_uv], isReduced_ab⟩,
    ⟨toWord_vu, vu_eq, by simp [toWord_vu], isReduced_vu⟩,
    ⟨toWord_u_inv, u_inv_eq, by rw [toWord_u_inv]; rfl, isReduced_u_inv,
      toWord_v_inv, v_inv_eq, by rw [toWord_v_inv]; rfl, isReduced_v_inv⟩,
    ⟨toWord_uvuinv, uvu_inv_eq, by simp [toWord_uvuinv], isReduced_uvuinv⟩,
    ⟨toWord_v_sq, v_sq_eq, by simp [toWord_v_sq], isReduced_v_sq⟩⟩

end Exercise19

end Arche.Lessons.EasyPieces.ReducedWordsInF2
