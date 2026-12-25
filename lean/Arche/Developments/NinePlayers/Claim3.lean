import Arche.Lessons.GeoCoordinates.Plane

set_option autoImplicit false

namespace Arche.Developments.NinePlayers.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"A shift without vectors".

The rigidity of dilatations and shifts and the case of equal directions come from the certificate of
`geo.coordinates.rigid`. That shifts in different directions commute is proved here as on the page:
both orders lead to the fourth corner of a parallelogram.
-/

open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane

variable {P : Type*} {A : AffinePlane P} {τ ρ σ : Equiv.Perm P} {p : P}

/-- The definition of the page, "a bijection that sends every line to a parallel line", agrees with
the one of the lessons, which speaks of two points and their images. -/
theorem dil_iff : A.IsDil σ ↔ ∀ l ∈ A.lines, σ '' l ∈ A.lines ∧ Par (σ '' l) l := by
  refine ⟨fun h l hl => dil_image h hl, fun h p q pq => ?_⟩
  obtain ⟨a, b⟩ := h _ (ln_line pq)
  rwa [ln_eq a (ne_map pq) ⟨p, ln_left pq, rfl⟩ ⟨q, ln_right pq, rfl⟩]

/-- From `p` one comes to `τ p`, and then along the direction of `ρ` to `ρ (τ p)`. This point lies on
the parallel to `p (τ p)` through `ρ p` and on the parallel to `p (ρ p)` through `τ p`. -/
theorem corner (k : A.IsTrans ρ) (r : ρ ≠ 1) (t : τ p ≠ p) :
    Par (A.ln (ρ p) (ρ (τ p))) (A.ln p (τ p)) ∧ Par (A.ln (τ p) (ρ (τ p))) (A.ln p (ρ p)) :=
  ⟨k.1 _ _ t.symm, traces_par k r _ _⟩

/-- Shifts in different directions may be exchanged: both orders lead to the same corner. -/
theorem comm_different (h : A.IsTrans τ) (k : A.IsTrans ρ) (t : τ ≠ 1) (r : ρ ≠ 1)
    (n : ¬ Par (A.ln p (τ p)) (A.ln p (ρ p))) : τ * ρ = ρ * τ := by
  have ft := h.2.resolve_left t
  have fr := k.2.resolve_left r
  obtain ⟨a, b⟩ := corner (p := p) k r (ft p)
  obtain ⟨c, d⟩ := corner (p := p) h t (fr p)
  have l1 := ln_line (A := A) (ft p).symm
  have l2 := ln_line (A := A) (fr p).symm
  have a1 := ln_line (A := A) (ne_map (σ := ρ) (ft p).symm)
  have b1 := ln_line (A := A) (fr (τ p)).symm
  have c1 := ln_line (A := A) (ne_map (σ := τ) (fr p).symm)
  have d1 := ln_line (A := A) (ft (ρ p)).symm
  -- the two parallels through `ρ p` are one line, and so are the two through `τ p`
  have e1 := (par_trans a1 l1 d1 a d.symm).eq (ln_left (ne_map (ft p).symm))
    (ln_left (ft (ρ p)).symm)
  have e2 := (par_trans b1 l2 c1 b c.symm).eq (ln_left (fr (τ p)).symm)
    (ln_left (ne_map (fr p).symm))
  refine trans_ext (A := A) (p := p) (trans_mul h k) (trans_mul k h) ?_
  refine one a1 b1 (fun e => n ?_) (e1 ▸ ln_right (ft (ρ p)).symm)
    (e2 ▸ ln_right (ne_map (fr p).symm)) (ln_right (ne_map (ft p).symm)) (ln_right (fr (τ p)).symm)
  exact par_trans l1 a1 l2 a.symm (e ▸ b)

/-- The claim `m3`, for every affine plane `A`. Two shifts `τ`, `ρ` different from the identity have
different directions if the lines `p (τ p)` and `p (ρ p)` are not parallel. By the second part this
does not depend on the point `p`. -/
theorem certificate {P : Type*} (A : AffinePlane P) :
    -- a dilatation is a bijection that sends every line to a parallel line; a shift is a dilatation
    -- without fixed points, or the identity
    ((∀ σ : Equiv.Perm P, A.IsDil σ ↔ ∀ l ∈ A.lines, σ '' l ∈ A.lines ∧ Par (σ '' l) l) ∧
      ∀ σ : Equiv.Perm P, A.IsTrans σ ↔ A.IsDil σ ∧ (σ = 1 ∨ ∀ p, σ p ≠ p)) ∧
    -- a shift moves all points along parallel lines, and sends each of these lines to itself
    (∀ τ : Equiv.Perm P, A.IsTrans τ → τ ≠ 1 → ∀ p q, Par (A.ln p (τ p)) (A.ln q (τ q)) ∧
      τ '' A.ln p (τ p) = A.ln p (τ p)) ∧
    -- a dilatation is determined by its images of two different points
    (∀ (σ τ : Equiv.Perm P) (p q : P), A.IsDil σ → A.IsDil τ → p ≠ q → σ p = τ p → σ q = τ q →
      σ = τ) ∧
    -- a shift is determined by the image of one point
    (∀ (τ ρ : Equiv.Perm P) (p : P), A.IsTrans τ → A.IsTrans ρ → τ p = ρ p → τ = ρ) ∧
    -- two shifts in different directions commute
    (∀ (τ ρ : Equiv.Perm P) (p : P), A.IsTrans τ → A.IsTrans ρ → τ ≠ 1 → ρ ≠ 1 →
      ¬ Par (A.ln p (τ p)) (A.ln p (ρ p)) → τ * ρ = ρ * τ) ∧
    -- the composite of two shifts is a shift
    (∀ τ ρ : Equiv.Perm P, A.IsTrans τ → A.IsTrans ρ → A.IsTrans (τ * ρ)) ∧
    -- if there are shifts different from the identity in two directions, any two shifts commute
    ((∃ (τ ρ : Equiv.Perm P) (p : P), A.IsTrans τ ∧ A.IsTrans ρ ∧ τ ≠ 1 ∧ ρ ≠ 1 ∧
        ¬ Par (A.ln p (τ p)) (A.ln p (ρ p))) →
      ∀ κ κ' : Equiv.Perm P, A.IsTrans κ → A.IsTrans κ' → κ * κ' = κ' * κ) := by
  refine ⟨⟨fun _ => dil_iff, fun _ => Iff.rfl⟩,
    fun τ h t p q => ⟨traces_par h t p q, trace_image h.1 (h.2.resolve_left t p).symm⟩,
    fun _ _ _ _ => dil_ext, fun _ _ _ => trans_ext, fun _ _ _ => comm_different,
    fun _ _ => trans_mul, ?_⟩
  rintro ⟨τ, ρ, p, h, k, t, r, n⟩
  have ft := h.2.resolve_left t p
  have fr := k.2.resolve_left r p
  exact comm_all (ln_line ft.symm) (ln_line fr.symm) n (dir_self h ft) t (dir_self k fr) r

end Arche.Developments.NinePlayers.Claim3
