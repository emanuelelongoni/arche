import Arche.Lessons.Quaternions.RotationReflections

open Quaternion Arche.Lessons.Quaternions.RotationReflections

namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Turns

noncomputable section

abbrev Sphere := {x : ℍ // Axis x}

def direct (q : U) (x : Sphere) : Sphere :=
  ⟨act q.val x.val, mapsAxis q.property x.property⟩

def inverse (q : U) : U :=
  ⟨star q.val, (Quaternion.norm_star q.val).trans q.property⟩

def pull (q : U) (x : Sphere) : Sphere :=
  direct (inverse q) x

private theorem pull_direct (q : U) (x : Sphere) : pull q (direct q x) = x :=
  Subtype.ext (undo q.property x.val)

private theorem inverse_involution (q : U) : inverse (inverse q) = q :=
  Subtype.ext (star_star q.val)

private def pole : Sphere :=
  ⟨I, rfl, by rw [unitSq, normSq_def']; norm_num [I]⟩

private theorem reaches_pole (x : Sphere) : ∃ q : U, pull q x = pole ∧
    pull (inverse q) pole = x := by
  obtain ⟨q, hq, hx⟩ := moveI x.property
  let u : U := ⟨q, hq⟩
  have move : direct u pole = x := Subtype.ext hx
  refine ⟨u, ?_, ?_⟩
  · rw [← move, pull_direct]
  · unfold pull
    rwa [inverse_involution]

private theorem fixed_point (q : U) : ∃ x : Sphere, pull q x = x := by
  obtain ⟨n, θ, hn, hrot⟩ := (rotation.2.1 q.val q.property)
  let x : Sphere := ⟨n, hn⟩
  have hx : direct q x = x := Subtype.ext hrot.1
  exact ⟨x, by simpa only [hx] using pull_direct q x⟩

private theorem unitFactors (f : C(Sphere, ℂ)) (c : U → ℂ) (hne : ∃ x, f x ≠ 0)
    (h : ∀ q x, f (pull q x) = c q * f x) :
    (∀ q, c q = 1) ∧ ∃ a : ℂ, ∀ x, f x = a := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, _, from_pole⟩ := reaches_pole x
  have hp : f pole ≠ 0 := by
    intro hz
    have := h (inverse q) pole
    rw [from_pole, hz, mul_zero] at this
    exact hx this
  have nowhere_zero (y : Sphere) : f y ≠ 0 := by
    obtain ⟨r, to_pole, _⟩ := reaches_pole y
    intro hz
    have := h r y
    rw [to_pole, hz, mul_zero] at this
    exact hp this
  have hc (r : U) : c r = 1 := by
    obtain ⟨y, hy⟩ := fixed_point r
    have e := h r y
    rw [hy] at e
    exact mul_right_cancel₀ (nowhere_zero y) (by simpa only [one_mul] using e.symm)
  refine ⟨hc, f pole, fun y => ?_⟩
  obtain ⟨r, to_pole, _⟩ := reaches_pole y
  simpa only [to_pole, hc, one_mul] using (h r y).symm

def rotationEquiv (q : U) : Sphere ≃ Sphere where
  toFun := direct q
  invFun := pull q
  left_inv := pull_direct q
  right_inv x := by
    have e := pull_direct (inverse q) x
    unfold pull at *
    simpa only [inverse_involution] using e

def Turn := {g : Sphere ≃ Sphere // ∃ q, rotationEquiv q = g}

theorem certificate (f : C(Sphere, ℂ)) (c : Turn → ℂ) (hne : ∃ x, f x ≠ 0)
    (h : ∀ g x, f (g.val.symm x) = c g * f x) :
    (∀ g, c g = 1) ∧ ∃ a : ℂ, ∀ x, f x = a := by
  let turnOf (q : U) : Turn := ⟨rotationEquiv q, q, rfl⟩
  have hh (q : U) (x : Sphere) : f (pull q x) = c (turnOf q) * f x :=
    h (turnOf q) x
  obtain ⟨hfactor, hconst⟩ := unitFactors f (c ∘ turnOf) hne hh
  refine ⟨fun g => ?_, hconst⟩
  obtain ⟨q, hq⟩ := g.property
  have e : turnOf q = g := Subtype.ext hq
  simpa only [Function.comp_apply, e] using hfactor q

end

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Turns
