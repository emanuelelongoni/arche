import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.factoring.prime-digits.read-the-digits`: few values of a
factor leave finitely many candidates.
-/

open Polynomial

/-- Two integer polynomials of degree at most `d` with the same values at more than `d` integers are
equal. -/
theorem eq_of_values {g h : ℤ[X]} {d : ℕ} (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ d)
    (S : Finset ℤ) (hS : d < S.card) (e : ∀ i ∈ S, g.eval i = h.eval i) : g = h :=
  eq_of_natDegree_lt_card_of_eval_eq' g h S e (by omega)

/-- If `f` is not `0` at the places in `S`, and `S` has more than `d` elements, then only finitely
many integer polynomials of degree at most `d` have at each place of `S` a value that divides that
of `f`. -/
theorem finite_candidates (f : ℤ[X]) (d : ℕ) (S : Finset ℤ) (hS : d < S.card)
    (nz : ∀ i ∈ S, f.eval i ≠ 0) :
    {g : ℤ[X] | g.natDegree ≤ d ∧ ∀ i ∈ S, g.eval i ∣ f.eval i}.Finite := by
  have fin : (Set.univ.pi fun i : S => {v : ℤ | v ∣ f.eval (i : ℤ)}).Finite := by
    refine Set.Finite.pi fun i => ?_
    refine (Set.finite_Icc (-|f.eval (i : ℤ)|) |f.eval (i : ℤ)|).subset fun v hv => ?_
    exact abs_le.1 (Int.le_of_dvd (abs_pos.2 (nz i i.2)) (by simpa using hv))
  refine Set.Finite.of_finite_image (f := fun g : ℤ[X] => fun i : S => g.eval (i : ℤ))
    (fin.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩ i -
    exact hg.2 i i.2
  · intro g hg h hh e
    exact eq_of_values hg.1 hh.1 S hS fun i hi => congrFun e ⟨i, hi⟩

/-- The places `0, 1, …, d`. -/
def firstPlaces (d : ℕ) : Finset ℤ := (Finset.range (d + 1)).image fun i : ℕ => (i : ℤ)

/-- There are `d + 1` places `0, 1, …, d`. -/
theorem card_firstPlaces (d : ℕ) : (firstPlaces d).card = d + 1 := by
  rw [firstPlaces, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- A statement about all places `0, 1, …, d`. -/
theorem forall_firstPlaces (d : ℕ) (P : ℤ → Prop) :
    (∀ i ∈ firstPlaces d, P i) ↔ ∀ i : ℕ, i ≤ d → P i := by
  simp [firstPlaces]

/-- The claim `m5`, for integer polynomials. If `g` divides `f`, then `g(i)` divides `f(i)` for every
integer `i`. Two polynomials of degree at most `d` with the same values at `0, …, d`, or at any
`d + 1` different integers, are equal. If `f(0), …, f(d)` are not `0`, or if `f` is not `0` at any
`d + 1` chosen different integers, then only finitely many `g` of degree at most `d` divide `f`, and
there are only finitely many `g` of degree at most `d` whose values at these places divide those of
`f`. Last part: if `f(i) = 0`, then `X - i` divides `f`. -/
theorem certificate :
    (∀ f g : ℤ[X], g ∣ f → ∀ i : ℤ, g.eval i ∣ f.eval i) ∧
    (∀ (d : ℕ) (g h : ℤ[X]), g.natDegree ≤ d → h.natDegree ≤ d →
      (∀ i : ℕ, i ≤ d → g.eval (i : ℤ) = h.eval (i : ℤ)) → g = h) ∧
    (∀ (d : ℕ) (S : Finset ℤ), S.card = d + 1 → ∀ g h : ℤ[X], g.natDegree ≤ d →
      h.natDegree ≤ d → (∀ i ∈ S, g.eval i = h.eval i) → g = h) ∧
    (∀ (f : ℤ[X]) (d : ℕ), (∀ i : ℕ, i ≤ d → f.eval (i : ℤ) ≠ 0) →
      {g : ℤ[X] | g ∣ f ∧ g.natDegree ≤ d}.Finite ∧
      {g : ℤ[X] | g.natDegree ≤ d ∧ ∀ i : ℕ, i ≤ d → g.eval (i : ℤ) ∣ f.eval (i : ℤ)}.Finite) ∧
    (∀ (f : ℤ[X]) (d : ℕ) (S : Finset ℤ), S.card = d + 1 → (∀ i ∈ S, f.eval i ≠ 0) →
      {g : ℤ[X] | g ∣ f ∧ g.natDegree ≤ d}.Finite ∧
      {g : ℤ[X] | g.natDegree ≤ d ∧ ∀ i ∈ S, g.eval i ∣ f.eval i}.Finite) ∧
    (∀ (f : ℤ[X]) (i : ℤ), f.eval i = 0 → X - C i ∣ f) := by
  have val : ∀ f g : ℤ[X], g ∣ f → ∀ i : ℤ, g.eval i ∣ f.eval i := by
    rintro _ g ⟨h, rfl⟩ i
    exact ⟨h.eval i, eval_mul⟩
  have fin : ∀ (f : ℤ[X]) (d : ℕ) (S : Finset ℤ), S.card = d + 1 → (∀ i ∈ S, f.eval i ≠ 0) →
      {g : ℤ[X] | g ∣ f ∧ g.natDegree ≤ d}.Finite ∧
      {g : ℤ[X] | g.natDegree ≤ d ∧ ∀ i ∈ S, g.eval i ∣ f.eval i}.Finite := by
    intro f d S hS nz
    have := finite_candidates f d S (by omega) nz
    exact ⟨this.subset fun g hg => ⟨hg.2, fun i _ => val f g hg.1 i⟩, this⟩
  refine ⟨val, ?_, ?_, ?_, fin, fun f i h => dvd_iff_isRoot.2 h⟩
  · intro d g h hg hh e
    exact eq_of_values hg hh (firstPlaces d) (by rw [card_firstPlaces]; omega)
      ((forall_firstPlaces d fun i => g.eval i = h.eval i).2 e)
  · intro d S hS g h hg hh e
    exact eq_of_values hg hh S (by omega) e
  · intro f d nz
    have := fin f d (firstPlaces d) (card_firstPlaces d)
      ((forall_firstPlaces d fun i => f.eval i ≠ 0).2 nz)
    simpa only [forall_firstPlaces d fun i => _ ∣ f.eval i, forall_firstPlaces] using this

end Arche.Developments.ReadTheDigits.Claim5
