import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.contract.picard.one-future`, stated in
the section "Time moves the states".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The claim `m11`. -/
theorem certificate {n : ℕ} (F : States n → States n) (L : ℝ)
    (hF : ∀ p q, ‖F p - F q‖ ≤ L * ‖p - q‖) :
    ∃ Φ : ℝ → States n → States n,
      -- `Φ_t(p)` is the value at `t` of the only true film from `p`
      (∀ p, (∀ t, HasDerivAt (fun t => Φ t p) (F (Φ t p)) t) ∧ Φ 0 p = p ∧
        ∀ x : ℝ → States n, (∀ t, HasDerivAt x (F (x t)) t) → x 0 = p → ∀ t, x t = Φ t p) ∧
      Φ 0 = id ∧ (∀ s t, Φ (s + t) = Φ t ∘ Φ s) ∧
      -- so the real numbers act
      (∃ act : AddAction ℝ (States n), ∀ t p, act.toVAdd.vadd t p = Φ t p) ∧
      -- and two orbits are equal or have no common point
      ∀ p q, range (fun t => Φ t p) = range (fun t => Φ t q) ∨
        Disjoint (range fun t => Φ t p) (range fun t => Φ t q) := by
  have hF' : Tame L F := hF
  choose x hx x0 using trueFilm_exists hF'
  -- begin to watch only at the time `s`: the film `t ↦ x(s + t)` obeys the same law
  have add (s t : ℝ) (p : States n) : x p (s + t) = x (x p s) t := by
    have h : TrueFilm F fun t => x p (s + t) := fun t => (hx p (s + t)).comp_const_add s t
    exact congrFun (trueFilm_unique hF' h (hx _) (by simp [x0])) t
  have sub (p : States n) (s : ℝ) :
      range (fun t => x (x p s) t) = range (fun t => x p t) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨s + t, add s t p⟩
    · rintro ⟨t, rfl⟩
      refine ⟨-s + t, ?_⟩
      change x (x p s) (-s + t) = x p t
      rw [← add, add_neg_cancel_left]
  let act : AddAction ℝ (States n) :=
    { vadd := fun t p => x p t
      zero_vadd := x0
      add_vadd := fun s t p => (congrArg (x p) (add_comm s t)).trans (add t s p) }
  refine ⟨fun t p => x p t, fun p => ⟨hx p, x0 p, fun y hy y0 t =>
    congrFun (trueFilm_unique hF' hy (hx p) (y0.trans (x0 p).symm)) t⟩, funext x0,
    fun s t => funext (add s t), ⟨act, fun _ _ => rfl⟩, fun p q => ?_⟩
  by_cases h : Disjoint (range fun t => x p t) (range fun t => x q t)
  · exact .inr h
  · obtain ⟨_, ⟨s, rfl⟩, t, ht⟩ := not_disjoint_iff.1 h
    refine .inl ((sub p s).symm.trans ?_)
    simp only at ht ⊢
    rw [← ht]; exact sub q t

end Arche.Developments.OneFuture.Claim11
