import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim12

/-!
Certificate for the claim `m12` of `dev.ana.contract.picard.one-future`, stated in
the problem "Addition formulas for nothing".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The claim `m12`. The formula for `C(s + t)` comes with it, as the speed. -/
theorem certificate :
    (∀ S C : ℝ → ℝ, (∀ t, HasDerivAt S (C t) t) → (∀ t, HasDerivAt C (-S t) t) →
      S 0 = 0 → C 0 = 1 → ∀ s t, S (s + t) = S s * C t + C s * S t ∧
        C (s + t) = C s * C t - S s * S t) ∧
    ∀ E : ℝ → ℝ, (∀ t, HasDerivAt E (E t) t) → E 0 = 1 → ∀ s t, E (s + t) = E s * E t := by
  refine ⟨fun S C hS hC S0 C0 s t => ?_, fun E hE E0 s t => ?_⟩
  · -- both pairs (place, speed) are true films of the law `(x, v)' = (v, -x)`
    have f : TrueFilm spring fun t => pair (S (s + t)) (C (s + t)) := fun t => by
      rw [spring_pair]
      exact hasDerivAt_pair ((hS _).comp_const_add s t) ((hC _).comp_const_add s t)
    have g : TrueFilm spring fun t => pair (S s * C t + C s * S t) (C s * C t - S s * S t) :=
      fun t => by
        rw [spring_pair]
        convert hasDerivAt_pair (((hC t).const_mul (S s)).fun_add ((hS t).const_mul (C s)))
          (((hC t).const_mul (C s)).fun_sub ((hS t).const_mul (S s))) using 2 <;> ring
    -- and they begin alike
    exact pair_inj (congrFun (trueFilm_unique spring_tame f g (by simp [S0, C0])) t)
  · have tame : Tame 1 (fun p : ℝ => p) := fun p q => by rw [one_mul]
    have f : TrueFilm (fun p : ℝ => p) fun t => E (s + t) := fun t => (hE _).comp_const_add s t
    have g : TrueFilm (fun p : ℝ => p) fun t => E s * E t := fun t => (hE t).const_mul (E s)
    exact congrFun (trueFilm_unique tame f g (by simp [E0])) t

end Arche.Developments.OneFuture.Claim12
