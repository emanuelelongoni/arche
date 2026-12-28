import Arche.Drills.Items.ThreeWays

set_option autoImplicit false

namespace Arche.Developments.ThreeWays.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.circle.degree.three-ways`, stated in the section "What the
whole numbers have".
-/

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Drills.Items.ThreeWays

/-- If an irreducible `p` divides `a b`, where `a` and `b` are irreducible and neither is `p` times a
unit, then `p` divides neither factor, so it is not prime. -/
theorem not_prime {R : Type*} [CommRing R] [IsDomain R] {p a b : R} (hp : Irreducible p)
    (ha : Irreducible a) (hb : Irreducible b) (h : p ∣ a * b) (hpa : ¬ Associated p a)
    (hpb : ¬ Associated p b) : ¬ p ∣ a ∧ ¬ p ∣ b ∧ ¬ Prime p := by
  have h1 : ¬ p ∣ a := fun h => hpa (hp.associated_of_dvd ha h)
  have h2 : ¬ p ∣ b := fun h => hpb (hp.associated_of_dvd hb h)
  exact ⟨h1, h2, fun hq => (hq.dvd_or_dvd h).elim h1 h2⟩

/-- `sin t` has degree 1. It divides `(cos t + sin t - 1)(cos t + sin t + 1)` in `T` and neither factor: the first has
the value `-2` at `π`, the second the value `2` at `0`. Degree one gives irreducibility. The two values
rule out primality. None
of the six factors `sin t`, `cos t`, `cos t + sin t - 1`, `cos t + sin t + 1`, `1 + cos t - sin t`,
`1 - cos t + sin t` is prime in `T`: each of them divides a product of two others and neither of
these two. -/
theorem certificate :
    IsRing ∧
    deg (sin 1) = 1 ∧
    (sin 1 ∣ (cos 1 + sin 1 - 1) * (cos 1 + sin 1 + 1) ∧ ¬ sin 1 ∣ cos 1 + sin 1 - 1 ∧
      ¬ sin 1 ∣ cos 1 + sin 1 + 1 ∧ Irreducible (sin 1) ∧ ¬ Prime (sin 1)) ∧
    (fn (cos 1 + sin 1 - 1) Real.pi = -2 ∧ fn (cos 1 + sin 1 + 1) 0 = 2) ∧
    six = ![sin 1, cos 1, cos 1 + sin 1 - 1, cos 1 + sin 1 + 1, 1 + cos 1 - sin 1,
      1 - cos 1 + sin 1] ∧
    ∀ i, ¬ Prime (six i) ∧ ∃ j k, six i ∣ six j * six k ∧ ¬ six i ∣ six j ∧ ¬ six i ∣ six k := by
  obtain ⟨s0, s1, -, s2, s3, s4, s5⟩ := Degree.sine
  obtain ⟨-, -, h1, -, -, h3⟩ := double_angle
  obtain ⟨-, p2, p3⟩ := products
  refine ⟨isRing, s0, ⟨s2, s3, s4, s1, s5⟩, ⟨?_, ?_⟩, rfl, fun i => ?_⟩
  · simp [fn_cos_one, fn_sin_one]
    norm_num
  · simp [fn_cos_one, fn_sin_one]
    norm_num
  · have key (j k : Fin 6) (hj : i ≠ j) (hk : i ≠ k) (e : sin 2 = six j * six k) :
        ¬ Prime (six i) ∧ ∃ j k, six i ∣ six j * six k ∧ ¬ six i ∣ six j ∧ ¬ six i ∣ six k := by
      have d : six i ∣ six j * six k := e ▸ six_dvd i
      obtain ⟨n1, n2, n3⟩ :=
        not_prime (h1 i).2 (h1 j).2 (h1 k).2 d (h3 i j hj) (h3 i k hk)
      exact ⟨n3, j, k, d, n1, n2⟩
    by_cases h : i = 2 ∨ i = 3
    · exact key 4 5 (by omega) (by omega) p3
    · exact key 2 3 (by omega) (by omega) p2

end Arche.Developments.ThreeWays.Claim5
