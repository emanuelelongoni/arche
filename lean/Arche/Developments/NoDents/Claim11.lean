import Arche.Lessons.First.W5Near.NormMetric

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.near.unit-ball.no-dents`, stated in the problem
"One demand was too many". The proof is that of the text.

The points are those of any space `X` moved by the vectors of a real vector space `V`. Mathlib
writes `v +ᵥ P` for the point `P + v`.
-/

open Arche.Lessons.First.W5Near.NormMetric

section
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] {d : X → X → ℝ}

/-- `d(P,R)` and `d(Q,R)` differ by at most `d(P,Q)`. -/
theorem differ (hd : IsDistance d) (P Q R : X) : |d P R - d Q R| ≤ d P Q := by
  have a := hd.triangle P Q R
  have b := hd.triangle Q P R
  rw [hd.symm Q P] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The estimate of the text, for `Q = P + u` and `t > 0`, multiplied by `t`. -/
theorem estimate (hd : IsDistance d)
    (hp : ∀ (P : X) (v : V) (t : ℝ), d P (t • v +ᵥ P) = |t| * d P (v +ᵥ P))
    (P : X) (u v : V) {t : ℝ} (ht : 0 < t) :
    t * |d P (v +ᵥ P) - d (u +ᵥ P) (v +ᵥ (u +ᵥ P))| ≤
      d P (u +ᵥ P) + d (v +ᵥ P) (u +ᵥ (v +ᵥ P)) := by
  -- `Q + tv = P + t(v + u/t)`
  have e : t • v +ᵥ (u +ᵥ P) = t • (v + t⁻¹ • u) +ᵥ P := by
    rw [vadd_vadd, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have h1 := differ hd P (u +ᵥ P) (t • v +ᵥ (u +ᵥ P))
  rw [hp (u +ᵥ P) v t, e, hp P _ t, abs_of_pos ht, ← mul_sub, abs_mul, abs_of_pos ht] at h1
  -- `d(P, P + v + u/t)` differs little from `d(P, P + v)`
  have h2 := differ hd (v +ᵥ P) ((v + t⁻¹ • u) +ᵥ P) P
  have e2 : (v + t⁻¹ • u) +ᵥ P = t⁻¹ • u +ᵥ (v +ᵥ P) := by rw [vadd_vadd, add_comm]
  have h3 : d (v +ᵥ P) ((v + t⁻¹ • u) +ᵥ P) = t⁻¹ * d (v +ᵥ P) (u +ᵥ (v +ᵥ P)) := by
    rw [e2, hp, abs_of_pos (inv_pos.2 ht)]
  rw [h3, hd.symm _ P, hd.symm _ P] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 ht.le
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left
    (abs_sub_le (d P (v +ᵥ P)) (d P ((v + t⁻¹ • u) +ᵥ P)) (d (u +ᵥ P) (v +ᵥ (u +ᵥ P)))) ht.le
  rw [mul_add] at h5
  linarith

/-- `v` moves all points equally far: let `t` grow. -/
theorem moved_equally (hd : IsDistance d)
    (hp : ∀ (P : X) (v : V) (t : ℝ), d P (t • v +ᵥ P) = |t| * d P (v +ᵥ P)) (P Q : X) (v : V) :
    d P (v +ᵥ P) = d Q (v +ᵥ Q) := by
  obtain ⟨u, rfl⟩ : ∃ u : V, Q = u +ᵥ P := ⟨Q -ᵥ P, (vsub_vadd Q P).symm⟩
  by_contra hne
  have pos := abs_pos.2 (sub_ne_zero.2 hne)
  have a := hd.nonneg P (u +ᵥ P)
  have b := hd.nonneg (v +ᵥ P) (u +ᵥ (v +ᵥ P))
  have := estimate hd hp P u v
    (t := (d P (u +ᵥ P) + d (v +ᵥ P) (u +ᵥ (v +ᵥ P)) + 1) /
      |d P (v +ᵥ P) - d (u +ᵥ P) (v +ᵥ (u +ᵥ P))|) (by positivity)
  rw [div_mul_cancel₀ _ pos.ne'] at this
  linarith

theorem shift_invariant (hd : IsDistance d)
    (hp : ∀ (P : X) (v : V) (t : ℝ), d P (t • v +ᵥ P) = |t| * d P (v +ᵥ P)) (P Q : X) (v : V) :
    d (v +ᵥ P) (v +ᵥ Q) = d P Q := by
  -- both are the distance by which `u = Q - P` moves a point
  have h := moved_equally hd hp (v +ᵥ P) P (Q -ᵥ P)
  rwa [vadd_comm, vsub_vadd] at h

end

/-- The claim `m11`, for every space of points moved by a real vector space, and again for the
points of a real vector space, such as `ℝⁿ`. -/
theorem certificate :
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (d : X → X → ℝ), IsDistance d →
      (∀ (P : X) (v : V) (t : ℝ), d P (t • v +ᵥ P) = |t| * d P (v +ᵥ P)) →
      ∀ (P Q : X) (v : V), d (v +ᵥ P) (v +ᵥ Q) = d P Q) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (d : V → V → ℝ), IsDistance d →
      (∀ (P v : V) (t : ℝ), d P (P + t • v) = |t| * d P (P + v)) →
      ∀ P Q v : V, d (P + v) (Q + v) = d P Q := by
  refine ⟨fun V X _ _ _ d hd hp => shift_invariant hd hp, fun V _ _ d hd hp P Q v => ?_⟩
  have := shift_invariant (V := V) hd
    (fun P v t => by simpa only [vadd_eq_add, add_comm _ P] using hp P v t) P Q v
  simpa only [vadd_eq_add, add_comm v] using this

end Arche.Developments.NoDents.Claim11
