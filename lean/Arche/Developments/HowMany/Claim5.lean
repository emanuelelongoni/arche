import Arche.Developments.HowMany.Claim4
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.free.rank.how-many`, stated in "What went wrong?".
-/

open Module Function
open Claim4

/-- In a commutative ring the images of `ps = 1`, `qt = 1` and `pt = 0` already give `1 = 0`. -/
theorem collapse {S T : Type*} [Ring S] [CommRing T] {s t p q : S} (ps : p * s = 1) (qt : q * t = 1)
    (pt : p * t = 0) (φ : S →+* T) : (1 : T) = 0 := by
  calc (1 : T) = φ (p * s) * φ (q * t) := by rw [ps, qt, map_one, mul_one]
    _ = φ (p * t) * φ (q * s) := by simp only [map_mul]; ring
    _ = 0 := by rw [pt, map_zero, zero_mul]

/-- Two finite bases of a module over the `2 × 2` matrices: compare the dimensions `4n` and `4m` over the field. -/
theorem matrices {K M : Type*} [Field K] [AddCommGroup M] [Module (Matrix (Fin 2) (Fin 2) K) M] {m n : ℕ}
    (b : Basis (Fin n) (Matrix (Fin 2) (Fin 2) K) M) (c : Basis (Fin m) (Matrix (Fin 2) (Fin 2) K) M) : n = m := by
  have h := ((b.equivFun.symm.trans c.equivFun).restrictScalars K).finrank_eq
  simp only [finrank_pi_fintype, finrank_matrix, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_self, smul_eq_mul] at h
  omega

/-- The claim `m5`. The second part contains the loss in the ring of the hotel itself: `f ↦ fs` is linear for scalars
from the left, surjective, and sends `q`, which is not `0`, to `0`. The third part is about the `2 × 2` matrices. -/
theorem certificate :
    (∀ (S T : Type*) [Ring S] [CommRing T] (s t p q : S), p * s = 1 → q * t = 1 → p * t = 0 → q * s = 0 →
      ∀ _ : S →+* T, (1 : T) = 0) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (e : Basis ℕ K V) (s t p q : Module.End K V),
      Moves e s t p q → (Surjective p ∧ p (e 1) = 0 ∧ e 1 ≠ 0) ∧
        ∃ L : Module.End K V →ₗ[Module.End K V] Module.End K V, (∀ f, L f = f * s) ∧ Surjective L ∧ L q = 0 ∧
          q ≠ 0) ∧
    ∀ (K M : Type*) [Field K] [AddCommGroup M] [Module (Matrix (Fin 2) (Fin 2) K) M] (m n : ℕ),
      Basis (Fin n) (Matrix (Fin 2) (Fin 2) K) M → Basis (Fin m) (Matrix (Fin 2) (Fin 2) K) M → n = m := by
  refine ⟨fun S T _ _ s t p q ps qt pt _ φ => collapse ps qt pt φ, fun K V _ _ _ e s t p q h => ?_,
    fun K M _ _ _ m n b c => matrices b c⟩
  obtain ⟨ps, -, -, qs, -⟩ := relations h
  refine ⟨⟨fun x => ⟨s x, LinearMap.congr_fun ps x⟩, h.p_odd 0, e.ne_zero 1⟩,
    LinearMap.toSpanSingleton _ _ s, fun f => rfl, fun f => ⟨f * p, ?_⟩, qs, fun h0 => ?_⟩
  · change f * p * s = f
    rw [mul_assoc, ps, mul_one]
  · have := h.q_odd 0
    rw [h0] at this
    exact e.ne_zero 0 this.symm

end Arche.Developments.HowMany.Claim5
