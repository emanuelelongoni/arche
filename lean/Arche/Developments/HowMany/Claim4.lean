import Arche.Lessons.First.W6Modules.NoRank
import Arche.Lessons.First.W6Modules.Rank

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.free.rank.how-many`, stated in "The ring of the hotel".
`Module.End K V` is the ring of all linear maps from `V` to `V`. In it `f * g` means first `g`, then `f`, and it acts
on itself from the left by this product.
-/

open Module Submodule Function
open Arche.Lessons.First.W6Modules

/-- The linear maps `s, t, p, q` have the values on the basis `e_0, e_1, …` that the page prescribes. -/
structure Moves {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis ℕ K V)
    (s t p q : Module.End K V) : Prop where
  s_apply : ∀ i, s (e i) = e (2 * i)
  t_apply : ∀ i, t (e i) = e (2 * i + 1)
  p_even : ∀ i, p (e (2 * i)) = e i
  p_odd : ∀ i, p (e (2 * i + 1)) = 0
  q_even : ∀ i, q (e (2 * i)) = 0
  q_odd : ∀ i, q (e (2 * i + 1)) = e i

section Ring

variable {R : Type*} [Ring R] {s t p q : R}

/-- The basis `p, q`, with the coefficients. -/
theorem two (ps : p * s = 1) (qt : q * t = 1) (pt : p * t = 0) (qs : q * s = 0) (sum : s * p + t * q = 1) :
    ∃ B : Basis (Fin 2) R R, ⇑B = ![p, q] ∧ ∀ f, B.repr f 0 = f * s ∧ B.repr f 1 = f * t := by
  obtain ⟨B, h0, h1⟩ := NoRank.pair_basis ps qt pt qs sum
  refine ⟨B, funext fun i => by fin_cases i <;> simp [h0, h1], fun f => ?_⟩
  have h := B.sum_repr f
  rw [Fin.sum_univ_two, h0, h1, smul_eq_mul, smul_eq_mul] at h
  constructor
  · conv_rhs => rw [← h]
    simp [add_mul, mul_assoc, ps, qs]
  · conv_rhs => rw [← h]
    simp [add_mul, mul_assoc, pt, qt]

/-- The basis `p, pq, qq`. -/
theorem three (ps : p * s = 1) (qt : q * t = 1) (pt : p * t = 0) (qs : q * s = 0) (sum : s * p + t * q = 1) :
    ∃ B : Basis (Fin 3) R R, ⇑B = ![p, p * q, q * q] := by
  have r1 : ∀ x : R, p * (s * x) = x := fun x => by rw [← mul_assoc, ps, one_mul]
  have r2 : ∀ x : R, q * (t * x) = x := fun x => by rw [← mul_assoc, qt, one_mul]
  have r3 : ∀ x : R, p * (t * x) = 0 := fun x => by rw [← mul_assoc, pt, zero_mul]
  have li : LinearIndependent R ![p, p * q, q * q] := by
    rw [Fintype.linearIndependent_iff]
    intro g rel
    simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val] at rel
    have h0 := congrArg (· * s) rel
    have h1 := congrArg (· * (t * s)) rel
    have h2 := congrArg (· * (t * t)) rel
    simp only [add_mul, mul_assoc, ps, qs, qt, pt, r2, r3, mul_one, mul_zero, zero_mul, add_zero,
      zero_add] at h0 h1 h2
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  have gen : ⊤ ≤ span R (Set.range ![p, p * q, q * q]) := by
    intro f _
    rw [mem_span_range_iff_exists_fun]
    refine ⟨![f * s, f * t * s, f * t * t], ?_⟩
    simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val]
    calc f * s * p + f * t * s * (p * q) + f * t * t * (q * q)
        = f * (s * p) + f * t * (s * p + t * q) * q := by noncomm_ring
      _ = f * (s * p) + f * t * 1 * q := by rw [sum]
      _ = f * (s * p + t * q) := by noncomm_ring
      _ = f := by rw [sum, mul_one]
  exact ⟨Basis.mk li gen, Basis.coe_mk li gen⟩

end Ring

section Space

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {e : Basis ℕ K V} {s t p q : Module.End K V}

/-- There are such maps. -/
theorem exists_moves (e : Basis ℕ K V) : ∃ s t p q : Module.End K V, Moves e s t p q := by
  obtain ⟨s, t, p, q, ⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := NoRank.noRank e
  exact ⟨s, t, p, q, h1, h2, h3, h4, h5, h6⟩

/-- The five relations. -/
theorem relations (h : Moves e s t p q) :
    p * s = 1 ∧ q * t = 1 ∧ p * t = 0 ∧ q * s = 0 ∧ s * p + t * q = 1 := by
  refine ⟨e.ext fun i => by simp [h.s_apply, h.p_even], e.ext fun i => by simp [h.t_apply, h.q_odd],
    e.ext fun i => by simp [h.t_apply, h.p_odd], e.ext fun i => by simp [h.s_apply, h.q_even], e.ext fun j => ?_⟩
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · simp [h.p_even, h.q_even, h.s_apply]
  · simp [h.p_odd, h.q_odd, h.t_apply]

end Space

/-- Over a commutative ring with `1 ≠ 0` a matrix with an inverse on both sides is square. -/
theorem square {R : Type*} [CommRing R] (one : (1 : R) ≠ 0) {m n : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (h : A * B = 1) (h' : B * A = 1) : n = m := by
  have key : ∀ {k l : ℕ} (C : Matrix (Fin k) (Fin l) R) (D : Matrix (Fin l) (Fin k) R), C * D = 1 → k ≤ l :=
    fun C D e => Rank.surjection_by_field one C.mulVecLin fun x =>
      ⟨D.mulVec x, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]⟩
  exact le_antisymm (key A B h) (key B A h')

/-- The claim `m4`. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (e : Basis ℕ K V),
      (∃ s t p q : Module.End K V, Moves e s t p q) ∧
      ∀ s t p q : Module.End K V, Moves e s t p q →
        (p * s = 1 ∧ q * t = 1 ∧ p * t = 0 ∧ q * s = 0 ∧ s * p + t * q = 1) ∧
        (∃ B : Basis (Fin 1) (Module.End K V) (Module.End K V), ⇑B = ![1]) ∧
        (∃ B : Basis (Fin 2) (Module.End K V) (Module.End K V), ⇑B = ![p, q] ∧
          ∀ f, B.repr f 0 = f * s ∧ B.repr f 1 = f * t) ∧
        (∃ B : Basis (Fin 3) (Module.End K V) (Module.End K V), ⇑B = ![p, p * q, q * q]) ∧
        !![s, t] * !![p; q] = 1 ∧ !![p; q] * !![s, t] = 1) ∧
    ∀ (R : Type*) [CommRing R], (1 : R) ≠ 0 → ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) R)
      (B : Matrix (Fin m) (Fin n) R), A * B = 1 → B * A = 1 → n = m := by
  refine ⟨fun K V _ _ _ e => ⟨exists_moves e, fun s t p q h => ?_⟩,
    fun R _ one m n A B h h' => square one A B h h'⟩
  obtain ⟨ps, qt, pt, qs, sum⟩ := relations h
  refine ⟨⟨ps, qt, pt, qs, sum⟩, ⟨Basis.singleton (Fin 1) _, funext fun i => ?_⟩, two ps qt pt qs sum,
    three ps qt pt qs sum, ?_, ?_⟩
  · fin_cases i
    simp
  · ext1 i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, sum]
  · ext1 i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ps, qt, pt, qs]

end Arche.Developments.HowMany.Claim4
