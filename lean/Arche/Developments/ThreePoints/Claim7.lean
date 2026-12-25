import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim7

/-!
Certificate for the claim `m7` of `dev.geo.affine.determined.three-points`, section "Split a map in
two". `v +ᵥ P` is the point `P + v`, and `HasLinearPart f L` says that `f(P + v) = f(P) + L(v)` for
all `P` and `v`.
-/

open Lessons.First.G1Affine.Frames

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The map `O + v ↦ O + M(v)`, which keeps the point `O`. -/
def around (O : X) (M : V →ₗ[K] V) (P : X) : X := M (P -ᵥ O) +ᵥ O

theorem around_apply (O : X) (M : V →ₗ[K] V) (v : V) : around O M (v +ᵥ O) = M v +ᵥ O := by
  rw [around, vadd_vsub]

/-- The shift by `s`. -/
def shift (s : V) (P : X) : X := s +ᵥ P

end

/-- A map `f` moves all points by the same shift if and only if it is a shift. -/
theorem same_shift_iff {V X : Type*} [AddCommGroup V] [AddTorsor V X] (f : X → X) :
    (∀ O O' : X, f O -ᵥ O = f O' -ᵥ O') ↔ ∃ s : V, f = shift s := by
  constructor
  · intro h
    obtain ⟨O⟩ : Nonempty X := inferInstance
    refine ⟨f O -ᵥ O, funext fun P => ?_⟩
    rw [shift, h O P, vsub_vadd]
  · rintro ⟨s, rfl⟩ O O'
    rw [shift, shift, vadd_vsub, vadd_vsub]

/-- The linear part of a quarter turn: `(x, y) ↦ (-y, x)`. -/
def quarter : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun v := (-v.2, v.1)
  map_add' v w := by ext <;> simp; ring
  map_smul' r v := by ext <;> simp

/-- The claim `m7`. -/
theorem certificate :
    -- let `f` be an affine map of an affine space to itself with linear part `L`, and `O` a point
    (∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (f : X → X)
      (L : V →ₗ[K] V), HasLinearPart f L → ∀ O : X,
        -- `around O L` is the map `O + v ↦ O + L(v)`
        (∀ v : V, around O L (v +ᵥ O) = L v +ᵥ O) ∧
        -- `f` is this map followed by the shift by `f(O) - O`,
        f = shift (f O -ᵥ O) ∘ around O L ∧
        -- and this is the only way to write `f` in this form
        ∀ (M : V →ₗ[K] V) (s : V), f = shift s ∘ around O M ↔ M = L ∧ s = f O -ᵥ O) ∧
    -- the shift `f(O) - O` is the same for all points `O` if and only if `f` is itself a shift; this
    -- holds for every map `f`, affine or not
    (∀ (V X : Type*) [AddCommGroup V] [AddTorsor V X] (f : X → X),
      (∀ O O' : X, f O -ᵥ O = f O' -ᵥ O') ↔ ∃ s : V, f = shift s) ∧
    -- the quarter turn about `C`, in either direction, is affine, and seen from `O` its shift
    -- `f(O) - O` is 0 if and only if `O = C`
    (∀ C O : ℝ × ℝ,
      HasLinearPart (around C quarter) quarter ∧ HasLinearPart (around C (-quarter)) (-quarter) ∧
      (around C quarter O - O = 0 ↔ O = C) ∧ (around C (-quarter) O - O = 0 ↔ O = C)) := by
  refine ⟨?_, fun V X _ _ f => same_shift_iff f, ?_⟩
  · intro K V X _ _ _ _ f L hL O
    have h : f = shift (f O -ᵥ O) ∘ around O L := by
      funext P
      conv_lhs => rw [← vsub_vadd P O, hL]
      rw [Function.comp_apply, around, shift, vadd_vadd, add_comm, ← vadd_vadd, vsub_vadd]
    refine ⟨around_apply O L, h, fun M s => ⟨fun h' => ?_, ?_⟩⟩
    · have hO : f O = s +ᵥ O := by
        conv_lhs => rw [h']
        simp [around, shift]
      have hs : s = f O -ᵥ O := by rw [hO, vadd_vsub]
      refine ⟨LinearMap.ext fun v => ?_, hs⟩
      have h1 : f (v +ᵥ O) = s +ᵥ (M v +ᵥ O) := by
        conv_lhs => rw [h']
        rw [Function.comp_apply, around_apply, shift]
      rw [hL, hO, vadd_vadd, vadd_vadd, add_comm] at h1
      exact (add_left_cancel (vadd_right_cancel O h1)).symm
    · rintro ⟨rfl, rfl⟩
      exact h
  · have lin : ∀ (C : ℝ × ℝ) (M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), HasLinearPart (around C M) M := by
      intro C M P v
      rw [around, vadd_vsub_assoc, map_add, around, vadd_vadd]
    rintro ⟨c, d⟩ ⟨x, y⟩
    refine ⟨lin _ _, lin _ _, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · simp only [around, quarter, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, vadd_eq_add,
        Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
        Prod.snd_zero] at h
      ext <;> dsimp only <;> linarith [h.1, h.2]
    · rintro h
      rw [h]
      simp [around]
    · simp only [around, quarter, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk,
        vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h
      ext <;> dsimp only <;> linarith [h.1, h.2]
    · rintro h
      rw [h]
      simp [around]

end Arche.Developments.ThreePoints.Claim7
