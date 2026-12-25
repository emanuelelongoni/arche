import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.spaces.quotient.make-it-zero`:
the push, and what it does to the quotient.

The plane over a field `K` is `K × K`.
-/

/-- The coset `v + W`, as a set of vectors. -/
def coset {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) (v : V) :
    Set V := {x | ∃ w ∈ W, x = v + w}

/-- The line `W` of all points `(x, 0)`. -/
def level (K : Type*) [Field K] : Submodule K (K × K) := Submodule.span K {(1, 0)}

/-- The push `(x, y) ↦ (x + y, y)`; its inverse is `(x, y) ↦ (x - y, y)`. -/
def push (K : Type*) [Field K] : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' r p := by ext <;> simp; ring
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem mem_level {K : Type*} [Field K] {p : K × K} : p ∈ level K ↔ p.2 = 0 := by
  rw [level, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro h
    exact ⟨p.1, by ext <;> simp [h]⟩

theorem finrank_level (K : Type*) [Field K] : Module.finrank K (level K) = 1 :=
  finrank_span_singleton fun h => one_ne_zero (congrArg Prod.fst h)

/-- A line through 0 that the push maps to itself is the line `W`. -/
theorem eq_level {K : Type*} [Field K] {L : Submodule K (K × K)} (hL : Module.finrank K L = 1)
    (h : L.map (push K : (K × K) →ₗ[K] (K × K)) = L) : L = level K := by
  by_cases hle : L ≤ level K
  · exact Submodule.eq_of_le_of_finrank_eq hle (hL.trans (finrank_level K).symm)
  · obtain ⟨p, hp, hp'⟩ := Set.not_subset.1 hle
    have hb : p.2 ≠ 0 := fun h => hp' (mem_level.2 h)
    have h1 : push K p ∈ L := by
      rw [← h]
      exact Submodule.mem_map_of_mem hp
    have h2 : p.2⁻¹ • (push K p - p) ∈ L := L.smul_mem _ (L.sub_mem h1 hp)
    have h3 : p.2⁻¹ • (push K p - p) = (1, 0) := by
      ext <;> simp [push, hb]
    rw [h3] at h2
    have h4 : level K ≤ L := (Submodule.span_singleton_le_iff_mem _ _).2 h2
    exact (Submodule.eq_of_le_of_finrank_eq h4 ((finrank_level K).trans hL.symm)).symm

/-- The claim `m7`. -/
theorem certificate :
    (∀ (K : Type*) [Field K],
      -- `W` is the line of the points `(x, 0)`
      ((∀ p : K × K, p ∈ level K ↔ ∃ x, p = (x, 0)) ∧ Module.finrank K (level K) = 1) ∧
      -- the push is a linear bijection
      ∃ f : (K × K) ≃ₗ[K] (K × K), (∀ x y : K, f (x, y) = (x + y, y)) ∧
        -- it fixes every point of `W`
        (∀ p ∈ level K, f p = p) ∧
        -- it maps no one-dimensional subspace other than `W` to itself
        (∀ L : Submodule K (K × K), Module.finrank K L = 1 → L ≠ level K →
          f '' (L : Set (K × K)) ≠ L) ∧
        -- it maps every coset of `W` to itself
        (∀ v : K × K, f '' coset (level K) v = coset (level K) v)) ∧
    -- a linear bijection `f` with `f(W) = W` gives a linear bijection of the quotient by `W`
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) (f : V ≃ₗ[K] V),
      f '' (W : Set V) = W →
      ∃ e : (V ⧸ W) ≃ₗ[K] (V ⧸ W),
        ∀ v : V, e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f v)) := by
  refine ⟨fun K _ => ⟨⟨fun p => ?_, finrank_level K⟩, push K, fun _ _ => rfl, fun p hp => ?_,
    fun L hL hne h => hne (eq_level hL (SetLike.coe_injective ?_)), fun v => ?_⟩,
    fun K V _ _ _ W f h => ?_⟩
  · rw [mem_level]
    exact ⟨fun h => ⟨p.1, by rw [← h]⟩, by rintro ⟨x, rfl⟩; rfl⟩
  · ext <;> simp [push, mem_level.1 hp]
  · rw [Submodule.map_coe]
    exact h
  · ext q
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw' := mem_level.1 hw
      exact ⟨(v.2 + w.1, 0), mem_level.2 rfl, by ext <;> simp [push, hw']; ring⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' := mem_level.1 hw
      exact ⟨v + (w.1 - v.2, 0), ⟨_, mem_level.2 rfl, rfl⟩, by ext <;> simp [push, hw']; ring⟩
  · have h' : W.map (f : V →ₗ[K] V) = W := SetLike.coe_injective (by
      rw [Submodule.map_coe]
      exact h)
    exact ⟨Submodule.Quotient.equiv W W f h', fun v => rfl⟩

end Arche.Developments.MakeItZero.Claim7
