import Arche.Lessons.GeoCoordinates.Plane

set_option autoImplicit false

namespace Arche.Developments.NinePlayers.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"What is a number?" and in the exercise "A number is known from one value".

The group `T` of the shifts is `A.T`, a group of bijections of the points, so its sum is written as
a product and its `0` as `1`. Only shifts are assumed, no theorem of Desargues.
-/

open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane

variable {P : Type*} {A : AffinePlane P}

/-- From every point to every other there is a shift. -/
def EnoughShifts (A : AffinePlane P) : Prop := ∀ p q : P, p ≠ q → ∃ τ ∈ A.T, τ p = q

/-- The map `α : T → T` respects sums, and sends every shift to one in the same direction or to the
identity: the lines that join a point to its two images are parallel. -/
def IsNumber (A : AffinePlane P) (α : A.T → A.T) : Prop :=
  (∀ τ ρ, α (τ * ρ) = α τ * α ρ) ∧
  ∀ τ, τ ≠ 1 → α τ = 1 ∨ ∀ p, Par (A.ln p ((α τ).1 p)) (A.ln p (τ.1 p))

/-- With enough shifts there is, for every shift different from the identity, another one in a
different direction, since the points are not all on one line. -/
theorem exists_other (en : EnoughShifts A) (τ : A.T) (t : τ ≠ 1) (p : P) :
    ∃ ρ : A.T, ρ ≠ 1 ∧ ¬ Par (A.ln p (τ.1 p)) (A.ln p (ρ.1 p)) := by
  have f := (τ.2.2.resolve_left fun e => t (Subtype.ext e)) p
  obtain ⟨r, hr⟩ := off (A := A) (ln_line f.symm)
  have pr : p ≠ r := by rintro rfl; exact hr (ln_left f.symm)
  obtain ⟨ρ, h, e⟩ := en p r pr
  refine ⟨⟨ρ, h⟩, fun k => pr ?_, fun k => hr ?_⟩
  · rw [← e, show ρ = 1 from congrArg Subtype.val k]; rfl
  · change Par _ (A.ln p (ρ p)) at k
    rw [e] at k
    exact k.eq (ln_left f.symm) (ln_left pr) ▸ ln_right pr

/-- With enough shifts the group of shifts is commutative. -/
theorem commutative (en : EnoughShifts A) (τ ρ : A.T) : τ * ρ = ρ * τ := by
  by_cases t : τ = 1
  · rw [t, one_mul, mul_one]
  obtain ⟨p, -⟩ := A.triangle
  obtain ⟨κ, k, n⟩ := exists_other en τ t p
  have t' : τ.1 ≠ 1 := fun e => t (Subtype.ext e)
  have k' : κ.1 ≠ 1 := fun e => k (Subtype.ext e)
  have f := τ.2.2.resolve_left t' p
  have g := κ.2.2.resolve_left k' p
  exact Subtype.ext (comm_all (ln_line f.symm) (ln_line g.symm) n (dir_self τ.2 f) t'
    (dir_self κ.2 g) k' _ _ τ.2 ρ.2)

/-- A number maps the shifts of each direction, with the identity, into themselves. -/
theorem IsNumber.dir {α : A.T → A.T} (h : IsNumber A α) {l : Set P} (hl : l ∈ A.lines) {τ : A.T}
    (d : A.IsDir l τ.1) : A.IsDir l (α τ).1 := by
  have one : A.IsDir l (1 : A.T).1 := (A.Tdir ⟨l, hl⟩).one_mem
  by_cases t : τ = 1
  · have : α 1 = 1 := by simpa using h.1 1 1
    rw [t, this]; exact one
  rcases h.2 τ t with e | e
  · rw [e]; exact one
  · refine ⟨(α τ).2, fun p f => ?_⟩
    have g := τ.2.2.resolve_left (fun e => t (Subtype.ext e)) p
    exact par_trans (ln_line f.symm) (ln_line g.symm) hl (e p) (d.2 p g)

/-- The step of the page: if `γ` respects sums, keeps directions and sends `τ` to the identity, it
does the same to every shift `ρ` in another direction, since `γ(ρ) = γ(ρ + τ)`. -/
theorem kill_other {γ : A.T → A.T} (mul : ∀ τ ρ, γ (τ * ρ) = γ τ * γ ρ)
    (dir : ∀ l ∈ A.lines, ∀ τ : A.T, A.IsDir l τ.1 → A.IsDir l (γ τ).1) {τ ρ : A.T} {p : P}
    (z : γ τ = 1) (t : τ ≠ 1) (r : ρ ≠ 1) (n : ¬ Par (A.ln p (τ.1 p)) (A.ln p (ρ.1 p))) :
    γ ρ = 1 := by
  have f := τ.2.2.resolve_left (fun e => t (Subtype.ext e)) p
  have g := ρ.2.2.resolve_left (fun e => r (Subtype.ext e)) p
  have lf := ln_line (A := A) f.symm
  have lg := ln_line (A := A) g.symm
  have dρ := dir_self ρ.2 g
  -- the sum has not the direction of `ρ`, for otherwise `τ` would have it
  have no : ¬ A.IsDir (A.ln p (ρ.1 p)) (ρ * τ).1 := fun e => t (Subtype.ext
    (dir_unique lf lg n (dir_self τ.2 f) (by
      have := (A.Tdir ⟨_, lg⟩).mul_mem ((A.Tdir ⟨_, lg⟩).inv_mem dρ) e
      rwa [show ρ.1⁻¹ * (ρ * τ).1 = τ.1 from inv_mul_cancel_left ρ.1 τ.1] at this)))
  have s : (ρ * τ).1 ≠ 1 := fun e => no (e ▸ (A.Tdir ⟨_, lg⟩).one_mem)
  have k := (ρ * τ).2.2.resolve_left s p
  have ls := ln_line (A := A) k.symm
  have ds := dir_self (ρ * τ).2 k
  have e : γ (ρ * τ) = γ ρ := by rw [mul, z, mul_one]
  -- a shift with two directions is the identity
  refine Subtype.ext (dir_unique ls lg (fun c => no ⟨(ρ * τ).2, fun q h => ?_⟩)
    (e ▸ dir _ ls _ ds) (dir _ lg _ dρ))
  exact par_trans (ln_line h.symm) ls lg (ds.2 q h) c

/-- A map that respects sums, keeps directions and sends one shift different from the identity to the
identity sends all shifts there. -/
theorem kill (en : EnoughShifts A) {γ : A.T → A.T} (mul : ∀ τ ρ, γ (τ * ρ) = γ τ * γ ρ)
    (dir : ∀ l ∈ A.lines, ∀ τ : A.T, A.IsDir l τ.1 → A.IsDir l (γ τ).1) {τ : A.T}
    (z : γ τ = 1) (t : τ ≠ 1) (κ : A.T) : γ κ = 1 := by
  obtain ⟨p, -⟩ := A.triangle
  obtain ⟨ρ, r, n⟩ := exists_other en τ t p
  have zr := kill_other mul dir z t r n
  by_cases k : κ = 1
  · rw [k]; simpa using mul 1 1
  have line : ∀ {κ : A.T}, κ ≠ 1 → A.ln p (κ.1 p) ∈ A.lines := fun {κ} k =>
    ln_line (κ.2.2.resolve_left (fun e => k (Subtype.ext e)) p).symm
  by_cases c : Par (A.ln p (τ.1 p)) (A.ln p (κ.1 p))
  · -- `κ` has the direction of `τ`, so not that of `ρ`, and `ρ` takes the part of `τ`
    exact kill_other mul dir zr r k fun d => n (par_trans (line t) (line k) (line r) c d.symm)
  · exact kill_other mul dir z t k c

/-- The claim `m4`, for every affine plane `A` in which from every point to every other there is a
shift. -/
theorem certificate {P : Type*} (A : AffinePlane P)
    (en : ∀ p q : P, p ≠ q → ∃ τ ∈ A.T, τ p = q) :
    -- `T` consists of the shifts, and it is commutative
    ((∀ τ : Equiv.Perm P, τ ∈ A.T ↔ A.IsTrans τ) ∧ ∀ τ ρ : A.T, τ * ρ = ρ * τ) ∧
    -- two maps that respect sums, send every shift to one in the same direction or to the identity,
    -- and agree at one shift different from the identity, are equal
    ∀ α β : A.T → A.T,
      (∀ τ ρ, α (τ * ρ) = α τ * α ρ) →
      (∀ τ, τ ≠ 1 → α τ = 1 ∨ ∀ p, Par (A.ln p ((α τ).1 p)) (A.ln p (τ.1 p))) →
      (∀ τ ρ, β (τ * ρ) = β τ * β ρ) →
      (∀ τ, τ ≠ 1 → β τ = 1 ∨ ∀ p, Par (A.ln p ((β τ).1 p)) (A.ln p (τ.1 p))) →
      ∀ τ, τ ≠ 1 → α τ = β τ → α = β := by
  refine ⟨⟨fun _ => Iff.rfl, commutative en⟩, fun α β a a' b b' τ t e => funext fun κ => ?_⟩
  have ha : IsNumber A α := ⟨a, a'⟩
  have hb : IsNumber A β := ⟨b, b'⟩
  -- the difference `γ = α - β`
  refine mul_inv_eq_one.mp (kill en (γ := fun κ => α κ * (β κ)⁻¹) (fun κ μ => ?_)
    (fun l hl κ d => ?_) (mul_inv_eq_one.mpr e) t κ)
  · rw [a, b, mul_inv_rev, commutative en (β μ)⁻¹, mul_assoc, mul_assoc,
      ← mul_assoc (α μ), commutative en (α μ), mul_assoc]
  · exact (A.Tdir ⟨l, hl⟩).mul_mem (ha.dir hl d) ((A.Tdir ⟨l, hl⟩).inv_mem (hb.dir hl d))

end Arche.Developments.NinePlayers.Claim4
