import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.BezoutInverse

/-- The part `a mod m ↦ a * ε mod m * n` of the inverse. It does not depend on the representative,
because `m * ε` is a multiple of `m * n`. -/
def scaled (m n : ℕ) (ε : ℤ) (h : (n : ℤ) ∣ ε) : ZMod m →+ ZMod (m * n) :=
  ZMod.lift m ⟨(Int.castAddHom (ZMod (m * n))).comp (AddMonoidHom.mulRight ε), by
    change (((m : ℤ) * ε : ℤ) : ZMod (m * n)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
    exact mul_dvd_mul_left _ h⟩

theorem scaled_coe (m n : ℕ) (ε : ℤ) (h : (n : ℤ) ∣ ε) (a : ℤ) :
    scaled m n ε h (a : ZMod m) = ((a * ε : ℤ) : ZMod (m * n)) :=
  ZMod.lift_coe _ _ a

/-- Certifies `grp.products.crt.proof-bezout-idempotents`: for coprime positive `m` and `n` there are
integers with `u * m + v * n = 1`, and for any such pair the reduction map is an isomorphism whose
inverse sends `(a mod m, b mod n)` to `a * v * n + b * u * m mod m * n`. -/
theorem inverse_from_bezout (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (co : m.gcd n = 1) :
    (∃ u v : ℤ, u * m + v * n = 1) ∧
    ∀ u v : ℤ, u * m + v * n = 1 →
      ∃ θ : ZMod (m * n) ≃+ ZMod m × ZMod n,
        (∀ x : ℤ, θ (x : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n))) ∧
        ∀ a b : ℤ, θ.symm ((a : ZMod m), (b : ZMod n)) =
          ((a * v * n + b * u * m : ℤ) : ZMod (m * n)) := by
  refine ⟨?_, fun u v huv => ?_⟩
  · exact Nat.isCoprime_iff_coprime.mpr co
  -- the reduction map
  let θ : ZMod (m * n) →+ ZMod m × ZMod n :=
    (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toAddMonoidHom.prod
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toAddMonoidHom
  have hθ (x : ℤ) : θ (x : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n)) :=
    Prod.ext (map_intCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)) x)
      (map_intCast (ZMod.castHom (dvd_mul_left n m) (ZMod n)) x)
  -- the four congruences for `ε₁ = v * n` and `ε₂ = u * m`
  have e1m : ((v * n : ℤ) : ZMod m) = 1 := by
    rw [show v * (n : ℤ) = 1 - u * m by linear_combination huv]; simp
  have e1n : ((v * n : ℤ) : ZMod n) = 0 := by simp
  have e2m : ((u * m : ℤ) : ZMod m) = 0 := by simp
  have e2n : ((u * m : ℤ) : ZMod n) = 1 := by
    rw [show u * (m : ℤ) = 1 - v * n by linear_combination huv]; simp
  -- the map `ψ`
  let flip : ZMod (n * m) →+ ZMod (m * n) :=
    (ZMod.ringEquivCongr (Nat.mul_comm n m)).toAddEquiv.toAddMonoidHom
  let ψ (x : ZMod m × ZMod n) : ZMod (m * n) :=
    scaled m n (v * n) (dvd_mul_left _ _) x.1 + flip (scaled n m (u * m) (dvd_mul_left _ _) x.2)
  have hψ (a b : ℤ) : ψ ((a : ZMod m), (b : ZMod n)) =
      ((a * (v * n) + b * (u * m) : ℤ) : ZMod (m * n)) := by
    change scaled m n _ _ (a : ZMod m) + flip (scaled n m _ _ (b : ZMod n)) = _
    rw [scaled_coe, scaled_coe, Int.cast_add]
    congr 1
    exact map_intCast (ZMod.ringEquivCongr (Nat.mul_comm n m)) _
  have left : Function.LeftInverse ψ θ := by
    intro x
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    rw [hθ, hψ, show x * (v * n) + x * (u * m) = x by linear_combination x * huv]
  have right : Function.RightInverse ψ θ := by
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    rw [hψ, hθ]
    refine Prod.ext ?_ ?_
    · change ((a * (v * n) + b * (u * m) : ℤ) : ZMod m) = a
      rw [Int.cast_add, Int.cast_mul a, Int.cast_mul b, e1m, e2m, mul_one, mul_zero, add_zero]
    · change ((a * (v * n) + b * (u * m) : ℤ) : ZMod n) = b
      rw [Int.cast_add, Int.cast_mul a, Int.cast_mul b, e1n, e2n, mul_one, mul_zero, zero_add]
  refine ⟨{ θ with invFun := ψ, left_inv := left, right_inv := right }, hθ, fun a b => ?_⟩
  change ψ ((a : ZMod m), (b : ZMod n)) = _
  rw [hψ, ← mul_assoc, ← mul_assoc]

end Arche.Lessons.GroupProofs.ProductsCrt1.BezoutInverse
