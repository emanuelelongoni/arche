import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.invariant.blocks.deck-of-cards`, stated in the opening
and in the section "The line and what lies beside it". The plane over a field `K` is `K × K`.
-/

/-- The shear `(x, y) ↦ (x + y, y)` of the plane over `K`. -/
def shear (K : Type*) [Field K] : K × K →ₗ[K] K × K :=
  (LinearMap.fst K K K + LinearMap.snd K K K).prod (LinearMap.snd K K K)

/-- The line `U` of the vectors `(x, 0)`. -/
def line (K : Type*) [Field K] : Submodule K (K × K) := LinearMap.ker (LinearMap.snd K K K)

theorem shear_apply {K : Type*} [Field K] (v : K × K) : shear K v = (v.1 + v.2, v.2) := rfl

theorem mem_line {K : Type*} [Field K] (v : K × K) : v ∈ line K ↔ v.2 = 0 := Iff.rfl

/-- The line `U` is the span of `(1, 0)`. -/
theorem line_eq_span (K : Type*) [Field K] : line K = Submodule.span K {((1 : K), (0 : K))} := by
  ext v
  rw [mem_line, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨v.1, by ext <;> simp [h]⟩
  · rintro ⟨a, rfl⟩
    simp

theorem finrank_line (K : Type*) [Field K] : Module.finrank K (line K) = 1 := by
  rw [line_eq_span]
  exact finrank_span_singleton (by simp)

/-- The shear keeps `U`. -/
theorem shear_mem {K : Type*} [Field K] : ∀ u ∈ line K, shear K u ∈ line K := fun _ h => h

/-- The claim `m1`: the shear keeps the line `U` and no other line through `0`; it is the identity
on `U` and on the quotient by `U`, and it is not the identity. For every operator `T` on a vector
space and every invariant subspace `U` there is exactly one operator on the quotient that sends
the class of `v` to the class of `T v`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ v : K × K, shear K v = (v.1 + v.2, v.2)) ∧
    (∀ v : K × K, v ∈ line K ↔ ∃ x : K, v = (x, 0)) ∧
    -- `U` is a line, it is kept, and it is the only line that is kept
    Module.finrank K (line K) = 1 ∧
    (∀ L : Submodule K (K × K), Module.finrank K L = 1 →
      ((∀ v ∈ L, shear K v ∈ L) ↔ L = line K)) ∧
    -- the identity on `U` and on the quotient, but not on the plane
    (∀ u ∈ line K, shear K u = u) ∧
    (line K).mapQ (line K) (shear K) shear_mem = LinearMap.id ∧
    shear K ≠ LinearMap.id ∧
    -- the induced operator, for every operator and every invariant subspace
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (U : Submodule K V),
      (∀ u ∈ U, T u ∈ U) →
        ∃! S : (V ⧸ U) →ₗ[K] (V ⧸ U), ∀ v : V, S (U.mkQ v) = U.mkQ (T v)) := by
  refine ⟨fun _ => rfl, fun v => ?_, finrank_line K, fun L hL => ⟨fun h => ?_, ?_⟩, fun u hu => ?_,
    ?_, fun h => ?_, fun V _ _ T U h => ⟨U.mapQ U T h, fun _ => rfl, fun S hS => ?_⟩⟩
  · rw [mem_line]
    exact ⟨fun h => ⟨v.1, Prod.ext rfl h⟩, by rintro ⟨x, rfl⟩; rfl⟩
  · have hle : L ≤ line K := by
      intro w hw
      rw [mem_line]
      by_contra hy
      have hw0 : (⟨w, hw⟩ : L) ≠ 0 := fun h0 => hy (by simpa using congrArg (fun z : L => z.1.2) h0)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hw0).1 hL ⟨shear K w, h w hw⟩
      have hc' : c • w = (w.1 + w.2, w.2) := congrArg Subtype.val hc
      have h1 : c * w.1 = w.1 + w.2 := congrArg Prod.fst hc'
      have h2 : c * w.2 = w.2 := congrArg Prod.snd hc'
      have hc1 : c = 1 := mul_right_cancel₀ hy (by rw [h2, one_mul])
      rw [hc1, one_mul] at h1
      exact hy (by linear_combination -h1)
    exact Submodule.eq_of_le_of_finrank_eq hle (hL.trans (finrank_line K).symm)
  · rintro rfl
    exact shear_mem
  · rw [mem_line] at hu
    ext <;> simp [shear_apply, hu]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    refine (Submodule.Quotient.eq _).2 ?_
    simp [mem_line, shear_apply]
  · have := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
    simp [shear_apply] at this
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun v => hS v)

end Arche.Developments.DeckOfCards.Claim1
