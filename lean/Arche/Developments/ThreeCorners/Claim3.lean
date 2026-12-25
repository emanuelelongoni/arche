import Arche.Developments.ThreeCorners.Claim2
import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Prod

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim3
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.Signatures (moduleAlg moduleSig)
universe u v

/-!
Certificate for the claim `m3` of `dev.alg.structures.two-factors.three-corners`, the vector space in
the section "What stands at a given place?". `moduleAlg K V` is the vector space `V` over `K` with the
keys `+`, change of sign, `0`, and multiplication by each `r` in `K`.
-/

section
variable {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V]

/-- "The difference lies in `U`" is a congruence. -/
def diffIn (U : Submodule K V) : Cong (moduleAlg K V) where
  rel (a b : V) := b - a ∈ U
  equiv := ⟨fun (a : V) => by rw [sub_self]; exact U.zero_mem,
    fun {a b : V} h => by rw [← neg_sub]; exact U.neg_mem h,
    fun {a b c : V} h k => by rw [← sub_add_sub_cancel c b a]; exact U.add_mem k h⟩
  respects
    | .add, a, b, h => by
      change ((show V from b (0 : Fin 2)) + (show V from b (1 : Fin 2))) -
        ((show V from a (0 : Fin 2)) + (show V from a (1 : Fin 2))) ∈ U
      rw [add_sub_add_comm]
      exact U.add_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    | .neg, a, b, h => by
      change -(show V from b (0 : Fin 1)) - -(show V from a (0 : Fin 1)) ∈ U
      rw [← neg_sub']
      exact U.neg_mem (h (0 : Fin 1))
    | .zero, _, _, _ => by
      change (0 : V) - 0 ∈ U
      rw [sub_self]
      exact U.zero_mem
    | .smul r, a, b, h => by
      change r • (show V from b (0 : Fin 1)) - r • (show V from a (0 : Fin 1)) ∈ U
      rw [← smul_sub]
      exact U.smul_mem r (h (0 : Fin 1))

/-- The points between `a` and `c` are the points `a + u` with `c - a = u + w`. -/
theorem between_iff (U W : Submodule K V) (a b c : V) :
    (diffIn U).rel a b ∧ (diffIn W).rel b c ↔
      ∃ u ∈ U, ∃ w ∈ W, c - a = u + w ∧ b = a + u := by
  constructor
  · rintro ⟨h, k⟩
    exact ⟨b - a, h, c - b, k, by abel, by abel⟩
  · rintro ⟨u, hu, w, hw, e, rfl⟩
    refine ⟨?_, ?_⟩
    · change a + u - a ∈ U
      rwa [add_sub_cancel_left]
    · change c - (a + u) ∈ W
      rwa [← sub_sub, e, add_sub_cancel_left]

theorem onto_iff (U W : Submodule K V) :
    Function.Surjective (classes (diffIn U) (diffIn W)) ↔ ∀ v : V, ∃ u ∈ U, ∃ w ∈ W, v = u + w := by
  rw [classes_surjective]
  constructor
  · intro h v
    obtain ⟨b, hb⟩ := h (0 : V) v
    obtain ⟨u, hu, w, hw, e, -⟩ := (between_iff U W 0 b v).1 hb
    exact ⟨u, hu, w, hw, by rwa [sub_zero] at e⟩
  · intro h (a : V) (c : V)
    obtain ⟨u, hu, w, hw, e⟩ := h (c - a)
    exact ⟨(a + u : V), (between_iff U W a _ c).2 ⟨u, hu, w, hw, e, rfl⟩⟩

theorem one_iff (U W : Submodule K V) :
    Function.Bijective (classes (diffIn U) (diffIn W)) ↔ ∀ v : V, ∃! p : U × W, v = p.1 + p.2 := by
  rw [classes_bijective]
  constructor
  · intro h v
    obtain ⟨b, hb, one⟩ := h (0 : V) v
    obtain ⟨u, hu, w, hw, e, -⟩ := (between_iff U W 0 b v).1 hb
    rw [sub_zero] at e
    refine ⟨(⟨u, hu⟩, ⟨w, hw⟩), e, ?_⟩
    rintro ⟨⟨u', hu'⟩, ⟨w', hw'⟩⟩ (e' : v = u' + w')
    -- both `u` and `u'` lie between `0` and `v`
    have k (x y : V) (hx : x ∈ U) (hy : y ∈ W) (exy : v = x + y) : x = b :=
      one x ((between_iff U W 0 x v).2 ⟨x, hx, y, hy, by rwa [sub_zero], (zero_add x).symm⟩)
    obtain rfl : u' = u := (k u' w' hu' hw' e').trans (k u w hu hw e).symm
    obtain rfl : w' = w := add_left_cancel (e'.symm.trans e)
    rfl
  · intro h (a : V) (c : V)
    obtain ⟨⟨⟨u, hu⟩, ⟨w, hw⟩⟩, e, one⟩ := h (c - a)
    refine ⟨(a + u : V), (between_iff U W a _ c).2 ⟨u, hu, w, hw, e, rfl⟩, fun b hb => ?_⟩
    obtain ⟨u', hu', w', hw', e', rfl⟩ := (between_iff U W a b c).1 hb
    have := one (⟨u', hu'⟩, ⟨w', hw'⟩) e'
    rw [show u' = u from congrArg (fun p : U × W => (p.1 : V)) this]

end

/-- The claim `m3`. -/
theorem certificate :
    (∀ (K : Type v) (V : Type u) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V),
      -- "`b - a` lies in `U`" and "`b - a` lies in `W`" are congruences `α` and `β`
      ∃ α β : Cong (moduleAlg K V),
        (∀ a b : V, α.rel a b ↔ b - a ∈ U) ∧ (∀ a b : V, β.rel a b ↔ b - a ∈ W) ∧
        -- there is a `b` with `a α b β c` iff `c - a = u + w` with `u` in `U` and `w` in `W`
        (∀ a c : V, (∃ b : V, α.rel a b ∧ β.rel b c) ↔ ∃ u ∈ U, ∃ w ∈ W, c - a = u + w) ∧
        -- no place is empty iff every vector is such a sum, that is, iff `U + W = V`
        ((∀ (p : α.quotient) (q : β.quotient), ∃ b, α.proj b = p ∧ β.proj b = q) ↔
          ∀ v : V, ∃ u ∈ U, ∃ w ∈ W, v = u + w) ∧
        ((∀ v : V, ∃ u ∈ U, ∃ w ∈ W, v = u + w) ↔ U ⊔ W = ⊤) ∧
        -- every place holds exactly one vector iff every vector is a sum `u + w` in exactly one way
        ((∀ (p : α.quotient) (q : β.quotient), ∃! b, α.proj b = p ∧ β.proj b = q) ↔
          ∀ v : V, ∃! p : U × W, v = p.1 + p.2)) ∧
    -- the plane: "same height" and "one above the other, or equal" are relations of this kind,
    (∃ U W : Submodule ℝ (ℝ × ℝ), (∀ a b : ℝ × ℝ, b - a ∈ U ↔ a.2 = b.2) ∧
      (∀ a b : ℝ × ℝ, b - a ∈ W ↔ a.1 = b.1)) ∧
    -- and on each horizontal and each vertical line together there is exactly one point
    (∀ a c : ℝ × ℝ, ∃! b : ℝ × ℝ, a.2 = b.2 ∧ b.1 = c.1) ∧
    ∀ x y : ℝ, ∃! b : ℝ × ℝ, b.2 = y ∧ b.1 = x := by
  refine ⟨fun K V _ _ _ U W => ⟨diffIn U, diffIn W, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun a c => ?_, ?_, ?_, ?_⟩, ⟨LinearMap.ker (LinearMap.snd ℝ ℝ ℝ),
      LinearMap.ker (LinearMap.fst ℝ ℝ ℝ), fun a b => ?_, fun a b => ?_⟩, fun a c => ?_, fun x y => ?_⟩
  · constructor
    · rintro ⟨b, hb⟩
      obtain ⟨u, hu, w, hw, e, -⟩ := (between_iff U W a b c).1 hb
      exact ⟨u, hu, w, hw, e⟩
    · rintro ⟨u, hu, w, hw, e⟩
      exact ⟨a + u, (between_iff U W a _ c).2 ⟨u, hu, w, hw, e, rfl⟩⟩
  · rw [← onto_iff]
    exact ⟨fun k ⟨p, q⟩ => (k p q).imp fun a e => Prod.ext e.1 e.2,
      fun k p q => (k (p, q)).imp fun a e => Prod.ext_iff.1 e⟩
  · rw [Submodule.eq_top_iff']
    refine forall_congr' fun v => ?_
    rw [Submodule.mem_sup]
    simp only [eq_comm]
  · rw [← one_iff, Claim2.places_iff]
  · rw [LinearMap.mem_ker, LinearMap.snd_apply, Prod.snd_sub, sub_eq_zero, eq_comm]
  · rw [LinearMap.mem_ker, LinearMap.fst_apply, Prod.fst_sub, sub_eq_zero, eq_comm]
  · exact ⟨(c.1, a.2), ⟨rfl, rfl⟩, fun b hb => Prod.ext hb.2 hb.1.symm⟩
  · exact ⟨(x, y), ⟨rfl, rfl⟩, fun b hb => Prod.ext hb.2 hb.1⟩

end Arche.Developments.ThreeCorners.Claim3
