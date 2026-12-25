import Mathlib
import Arche.Lessons.Characters.Integers
import Arche.Lessons.First.W7Extensions.MinimalPolynomial

/-!
# One polynomial decides whether a number is whole

Certifies `nt.whole.minimal.proof`. An algebraic integer is a complex number that is integral over
`ℤ`. The minimal polynomial is the monic polynomial of `fld.extensions.one-element`, whose multiples
are the polynomials that vanish at the number.
-/

namespace Arche.Lessons.First.W8Whole.Minimal

open Polynomial Arche.Lessons.First.W7Extensions.OneElement
open Arche.Lessons.Characters.Integers (integers)

/-- All coefficients of the rational polynomial `m` are integers. -/
def Whole (m : ℚ[X]) : Prop := ∀ i, ∃ c : ℤ, (c : ℚ) = m.coeff i

/-- `grp.chars.integers` (b). -/
theorem add_whole {a b : ℂ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) : IsIntegral ℤ (a + b) :=
  (integers.2.1 a b ha hb).2

theorem mul_whole {a b : ℂ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) : IsIntegral ℤ (a * b) :=
  (integers.2.1 a b ha hb).1

/-- An integer is an algebraic integer: it is a root of `X - c`. -/
theorem int_whole (c : ℤ) : IsIntegral ℤ (c : ℂ) :=
  ⟨X - C c, monic_X_sub_C c, by simp⟩

/-- A monic polynomial with whole coefficients is a monic polynomial over `ℤ`. -/
theorem lift {m : ℚ[X]} (hm : m.Monic) (h : Whole m) :
    ∃ p : ℤ[X], p.Monic ∧ p.map (Int.castRingHom ℚ) = m := by
  obtain ⟨p, rfl⟩ := (mem_lifts (f := Int.castRingHom ℚ) m).1
    ((lifts_iff_coeff_lifts m).2 fun i => by
      obtain ⟨c, hc⟩ := h i
      exact ⟨c, hc⟩)
  exact ⟨p, monic_of_injective (Int.castRingHom ℚ).injective_int hm, rfl⟩

/-- Step 1. If the coefficients of `m` are integers, all complex roots are algebraic integers. -/
theorem step1 {m : ℚ[X]} (hm : m.Monic) (h : Whole m) {z : ℂ} (hz : aeval z m = 0) :
    IsIntegral ℤ z := by
  obtain ⟨p, hp, rfl⟩ := lift hm h
  refine ⟨p, hp, ?_⟩
  rw [aeval_def, eval₂_map] at hz
  rwa [show algebraMap ℤ ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) from RingHom.ext_int _ _]

/-- Step 2. `m` divides the integer polynomial `f` of `α`, so every root of `m` is a root of `f`. -/
theorem step2 {α : ℂ} {m : ℚ[X]} (hm : Generates α m) (ha : IsIntegral ℤ α) {z : ℂ}
    (hz : aeval z m = 0) : IsIntegral ℤ z := by
  obtain ⟨f, hf, h0⟩ := ha
  have key (w : ℂ) : aeval w (f.map (Int.castRingHom ℚ)) = eval₂ (algebraMap ℤ ℂ) w f := by
    rw [aeval_def, eval₂_map]
    congr 1
  have hdvd : m ∣ f.map (Int.castRingHom ℚ) := (hm.2 _).1 ((key α).trans h0)
  obtain ⟨g, hg⟩ := hdvd
  exact ⟨f, hf, by rw [← key, hg, map_mul, hz, zero_mul]⟩

/-- Step 3, multiplying out. The coefficients of `(X - a₁)⋯(X - a_d)` are sums of products of the
numbers `-aᵢ`, so they are algebraic integers if the `aᵢ` are. -/
theorem multiply_out (s : Multiset ℂ) (hs : ∀ a ∈ s, IsIntegral ℤ a) :
    ∀ i, IsIntegral ℤ ((s.map fun a => X - C a).prod.coeff i) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split
    · exact_mod_cast int_whole 1
    · exact_mod_cast int_whole 0
  | cons a s ih =>
    have ih := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha : IsIntegral ℤ (-a) := by
      simpa using mul_whole (int_whole (-1)) (hs a (Multiset.mem_cons_self a s))
    intro i
    rw [Multiset.map_cons, Multiset.prod_cons, sub_eq_add_neg, ← C_neg, add_mul, coeff_add,
      coeff_C_mul]
    refine add_whole ?_ (mul_whole ha (ih i))
    cases i with
    | zero => simpa using int_whole 0
    | succ i => rw [coeff_X_mul]; exact ih i

/-- Step 3. The coefficients of `m` are algebraic integers and rational, so they are integers. -/
theorem step3 {α : ℂ} {m : ℚ[X]} (hm : Generates α m) (ha : IsIntegral ℤ α) : Whole m := by
  have hmon : (m.map (algebraMap ℚ ℂ)).Monic := hm.1.map _
  have hprod : m.map (algebraMap ℚ ℂ)
      = ((m.map (algebraMap ℚ ℂ)).roots.map fun a => X - C a).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hmon
  intro i
  have hi : IsIntegral ℤ ((m.map (algebraMap ℚ ℂ)).coeff i) := by
    rw [hprod]
    refine multiply_out _ (fun a h => step2 hm ha ?_) i
    have := (mem_roots hmon.ne_zero).1 h
    rwa [IsRoot.def, eval_map_algebraMap] at this
  rw [coeff_map] at hi
  exact integers.2.2 _ hi

/-- `nt.whole.minimal.proof`. Let `α` be algebraic. It has exactly one minimal polynomial, and for
this polynomial `m`: `α` is an algebraic integer exactly if all coefficients of `m` are integers, and
then all complex roots of `m` are algebraic integers. -/
theorem minimal (α : ℂ) (ha : IsAlgebraic ℚ α) :
    (∃! m : ℚ[X], Generates α m) ∧
    ∀ m : ℚ[X], Generates α m →
      (IsIntegral ℤ α ↔ Whole m) ∧
      (IsIntegral ℤ α → ∀ z : ℂ, aeval z m = 0 → IsIntegral ℤ z) :=
  ⟨exists_unique_generator ha, fun _ hm =>
    ⟨⟨step3 hm, fun h => step1 hm.1 h (root hm)⟩, fun h _ hz => step2 hm h hz⟩⟩

/-- A monic irreducible polynomial that vanishes at `a` is the minimal polynomial of `a`. -/
theorem generates_of_irreducible {L : Type*} [Field L] [Algebra ℚ L] {a : L} {p : ℚ[X]}
    (hp : p.Monic) (hi : Irreducible p) (h0 : aeval a p = 0) : Generates a p := by
  have h := ((W7Extensions.MinimalPolynomial.minimal_polynomial a p hp h0).1.out 3 2).1 hi
  refine ⟨hp, fun f => ⟨h f, ?_⟩⟩
  rintro ⟨g, rfl⟩
  rw [map_mul, h0, zero_mul]

/-- A monic polynomial of degree 2 with a root `a` that is not rational is the minimal polynomial of
`a`: a minimal polynomial `X + c` would give `a = -c`. -/
theorem generates_quadratic {L : Type*} [Field L] [Algebra ℚ L] {a : L} {p : ℚ[X]}
    (hp : p.Monic) (h2 : p.natDegree = 2) (h0 : aeval a p = 0)
    (hirr : ∀ q : ℚ, algebraMap ℚ L q ≠ a) : Generates a p := by
  obtain ⟨m, hm, -⟩ := exists_unique_generator (K := ℚ) (a := a) ⟨p, hp.ne_zero, h0⟩
  have hdeg : 2 ≤ m.natDegree := by
    by_contra! hlt
    have h1 : m.natDegree ≠ 0 := fun h => not_unit hm (by
      rw [hm.1.natDegree_eq_zero.1 h]; exact isUnit_one)
    have hX := hm.1.eq_X_add_C (by omega)
    have hr := root hm
    rw [hX, map_add, aeval_X, aeval_C] at hr
    exact hirr (-m.coeff 0) (by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hr).symm)
  have := eq_of_monic_of_dvd_of_natDegree_le hm.1 hp ((hm.2 p).1 h0) (by omega)
  exact this ▸ hm

end Arche.Lessons.First.W8Whole.Minimal
