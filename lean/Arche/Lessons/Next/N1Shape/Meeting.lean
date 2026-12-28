import Arche.Lessons.Next.N1Shape.CurvesMeet
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-! # Three pairs of curves over the integers -/

namespace Arche.Lessons.Next.N1Shape.Meeting
open Polynomial CurvesMeet

/-- The quotient by `(p, X - a)` has `p` elements: it is `ℤ/p`, by `h ↦ h(a)`. -/
theorem card_line (a : ℤ) (p : ℕ) :
    Nat.card (ℤ[X] ⧸ Ideal.span {C (p : ℤ), X - C a}) = p := by
  let φ : ℤ[X] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (evalRingHom a)
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨C n, by simp [φ]⟩
  have hker : RingHom.ker φ = Ideal.span {C (p : ℤ), X - C a} := by
    ext h
    rw [mem_line, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  rw [← hker, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hφ).toEquiv, Nat.card_zmod]

/-- An ideal `(p, X - a)` is maximal, since the quotient is the field `ℤ/p`. -/
theorem line_maximal (a : ℤ) {p : ℕ} (hp : p.Prime) :
    (Ideal.span {C (p : ℤ), X - C a}).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  have := line_prime a hp
  have : Finite (ℤ[X] ⧸ Ideal.span {C (p : ℤ), X - C a}) :=
    Nat.finite_of_card_ne_zero (by rw [card_line]; exact hp.ne_zero)
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Step 1. -/
theorem square_and_cube (P : Ideal ℤ[X]) :
    (P.IsPrime ∧ X ^ 2 + 1 ∈ P ∧ X ^ 3 - 2 ∈ P) ↔ P = Ideal.span {C 5, X - C 3} := by
  constructor
  · rintro ⟨hP, h1, h2⟩
    -- modulo `P`: `2 = X³ = -X`
    have h3 : X + 2 ∈ P := by
      have := P.sub_mem (P.mul_mem_left X h1) h2
      rwa [show X * (X ^ 2 + 1) - (X ^ 3 - 2) = (X + 2 : ℤ[X]) by ring] at this
    have h5 : (5 : ℤ[X]) ∈ P := by
      have := P.sub_mem h1 (P.mul_mem_left (X - 2) h3)
      rwa [show X ^ 2 + 1 - (X - 2) * (X + 2) = (5 : ℤ[X]) by ring] at this
    have h6 : X - C 3 ∈ P := by
      have := P.sub_mem h3 h5
      rwa [show X + 2 - 5 = (X - C 3 : ℤ[X]) by
        rw [show (C 3 : ℤ[X]) = 3 from rfl]; ring] at this
    refine ((line_maximal 3 Nat.prime_five).eq_of_le hP.ne_top ?_).symm
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact h5
    · exact h6
  · rintro rfl
    exact ⟨line_prime 3 Nat.prime_five, (mem_line 3 5 _).mpr (by simp),
      (mem_line 3 5 _).mpr (by simp)⟩

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `X² + 1` over the field with three elements. -/
noncomputable abbrev s : (ZMod 3)[X] := X ^ 2 + 1

theorem s_degree : s.natDegree = 2 := by
  rw [show s = X ^ 2 + C 1 by simp [s]]; exact natDegree_X_pow_add_C

/-- It is irreducible, because `-1` is not a square modulo `3`. -/
theorem s_irreducible : Irreducible s := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [s_degree]; decide) fun x hx => ?_
  have : x ^ 2 + 1 = 0 := by simpa [s, IsRoot.def] using hx
  clear hx
  revert x; decide

instance : Fact (Irreducible s) := ⟨s_irreducible⟩

/-- Reduction modulo `3` and then modulo `X² + 1`. -/
noncomputable def ψ : ℤ[X] →+* AdjoinRoot s :=
  (AdjoinRoot.mk s).comp (mapRingHom (Int.castRingHom (ZMod 3)))

theorem ψ_surjective : Function.Surjective ψ :=
  AdjoinRoot.mk_surjective.comp (map_surjective _ (ZMod.ringHom_surjective _))

theorem ker_ψ : RingHom.ker ψ = Ideal.span {C 3, X ^ 2 + 1} := by
  have hs : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = s := by simp [s]
  have h3 : (C (3 : ℤ)).map (Int.castRingHom (ZMod 3)) = 0 := by
    rw [map_C, show Int.castRingHom (ZMod 3) 3 = 0 from by decide, C_0]
  apply le_antisymm
  · intro h hh
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk s
      (h.map (Int.castRingHom (ZMod 3))) = 0 from hh)
    obtain ⟨Q, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod 3))) q
    have hk : h - (X ^ 2 + 1) * Q ∈ Ideal.span {C (3 : ℤ), X ^ 2 + 1} := by
      refine ker_reduction 3 _ (Ideal.subset_span (by simp)) ?_
      rw [RingHom.mem_ker, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul, hs, hq, sub_self]
    have := Ideal.add_mem _ hk (Ideal.mul_mem_right Q _
      (Ideal.subset_span (show X ^ 2 + 1 ∈ ({C (3 : ℤ), X ^ 2 + 1} : Set ℤ[X]) by simp)))
    rwa [sub_add_cancel] at this
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · change AdjoinRoot.mk s ((C (3 : ℤ)).map (Int.castRingHom (ZMod 3))) = 0
      rw [h3, map_zero]
    · change AdjoinRoot.mk s ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))) = 0
      rw [hs, AdjoinRoot.mk_self]

theorem nine_maximal : (Ideal.span {C (3 : ℤ), X ^ 2 + 1}).IsMaximal :=
  ker_ψ ▸ RingHom.ker_isMaximal_of_surjective ψ ψ_surjective

theorem card_nine : Nat.card (ℤ[X] ⧸ Ideal.span {C (3 : ℤ), X ^ 2 + 1}) = 9 := by
  let B := AdjoinRoot.powerBasis s_irreducible.ne_zero
  have := B.finite
  rw [← ker_ψ, Nat.card_congr (RingHom.quotientKerEquivOfSurjective ψ_surjective).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod 3), B.finrank, AdjoinRoot.powerBasis_dim, s_degree,
    Nat.card_zmod]
  norm_num

/-- Step 2. -/
theorem two_squares (P : Ideal ℤ[X]) :
    (P.IsPrime ∧ X ^ 2 + 1 ∈ P ∧ X ^ 2 - 2 ∈ P) ↔ P = Ideal.span {C 3, X ^ 2 + 1} := by
  constructor
  · rintro ⟨hP, h1, h2⟩
    have h3 : (3 : ℤ[X]) ∈ P := by
      have := P.sub_mem h1 h2
      rwa [show X ^ 2 + 1 - (X ^ 2 - 2) = (3 : ℤ[X]) by ring] at this
    refine (nine_maximal.eq_of_le hP.ne_top ?_).symm
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact h3
    · exact h1
  · rintro rfl
    have h1 : X ^ 2 + 1 ∈ Ideal.span {C (3 : ℤ), X ^ 2 + 1} := Ideal.subset_span (by simp)
    have h3 : (3 : ℤ[X]) ∈ Ideal.span {C (3 : ℤ), X ^ 2 + 1} :=
      Ideal.subset_span (Set.mem_insert _ _)
    refine ⟨nine_maximal.isPrime, h1, ?_⟩
    have := Ideal.sub_mem _ h1 h3
    rwa [show X ^ 2 + 1 - 3 = (X ^ 2 - 2 : ℤ[X]) by ring] at this

/-- The point of Step 2 is not of the form `(3, X - a)`. -/
theorem not_line (a : ℤ) : Ideal.span {C (3 : ℤ), X ^ 2 + 1} ≠ Ideal.span {C 3, X - C a} := by
  intro h
  have h1 : X ^ 2 + 1 ∈ Ideal.span {C (3 : ℤ), X ^ 2 + 1} := Ideal.subset_span (by simp)
  rw [h, mem_line] at h1
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h1
  have h3 : ((a : ZMod 3)) ^ 2 + 1 = 0 := by simpa using h2
  generalize (a : ZMod 3) = y at h3
  revert y; decide

/-- Step 3. The theorem on curves and lines with `f = X - b`. -/
theorem two_lines (a b : ℤ) (hab : a ≠ b) (P : Ideal ℤ[X]) :
    (P.IsPrime ∧ X - C a ∈ P ∧ X - C b ∈ P) ↔
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a - b ∧ P = Ideal.span {C (p : ℤ), X - C a} := by
  have h := on_line (X - C b) a (by simpa [sub_eq_zero] using hab) P
  rw [eval_sub, eval_X, eval_C] at h
  rw [← h, and_comm (a := X - C a ∈ P)]

theorem never (a b : ℤ) (hab : a ≠ b) :
    (¬ ∃ P : Ideal ℤ[X], P.IsPrime ∧ X - C a ∈ P ∧ X - C b ∈ P) ↔ a - b = 1 ∨ a - b = -1 := by
  simp only [two_lines a b hab]
  have e : (a - b = 1 ∨ a - b = -1) ↔ (a - b).natAbs = 1 := by omega
  rw [e, ← not_iff_not, not_not, ← ne_eq, Nat.ne_one_iff_exists_prime_dvd]
  constructor
  · rintro ⟨_, p, hp, hd, -⟩
    exact ⟨p, hp, Int.natCast_dvd.mp hd⟩
  · rintro ⟨p, hp, hd⟩
    exact ⟨_, p, hp, Int.natCast_dvd.mpr hd, rfl⟩

/-- `x.ring.spec.meeting.solution`: all three parts, with the numbers of elements. -/
theorem meeting :
    ((∀ P : Ideal ℤ[X], (P.IsPrime ∧ X ^ 2 + 1 ∈ P ∧ X ^ 3 - 2 ∈ P) ↔
        P = Ideal.span {C 5, X - C 3}) ∧
      Nat.card (ℤ[X] ⧸ Ideal.span {C (5 : ℤ), X - C 3}) = 5) ∧
    ((∀ P : Ideal ℤ[X], (P.IsPrime ∧ X ^ 2 + 1 ∈ P ∧ X ^ 2 - 2 ∈ P) ↔
        P = Ideal.span {C 3, X ^ 2 + 1}) ∧
      Nat.card (ℤ[X] ⧸ Ideal.span {C (3 : ℤ), X ^ 2 + 1}) = 9 ∧
      ∀ a : ℤ, Ideal.span {C (3 : ℤ), X ^ 2 + 1} ≠ Ideal.span {C 3, X - C a}) ∧
    ∀ a b : ℤ, a ≠ b →
      (∀ P : Ideal ℤ[X], (P.IsPrime ∧ X - C a ∈ P ∧ X - C b ∈ P) ↔
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a - b ∧ P = Ideal.span {C (p : ℤ), X - C a}) ∧
      (∀ p : ℕ, p.Prime → Nat.card (ℤ[X] ⧸ Ideal.span {C (p : ℤ), X - C a}) = p) ∧
      ((¬ ∃ P : Ideal ℤ[X], P.IsPrime ∧ X - C a ∈ P ∧ X - C b ∈ P) ↔
        a - b = 1 ∨ a - b = -1) :=
  ⟨⟨square_and_cube, card_line 3 5⟩, ⟨two_squares, card_nine, not_line⟩,
    fun a b hab => ⟨two_lines a b hab, fun p _ => card_line a p, never a b hab⟩⟩

end Arche.Lessons.Next.N1Shape.Meeting
