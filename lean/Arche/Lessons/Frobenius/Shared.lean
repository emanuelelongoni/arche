import Arche.Lessons.Frobenius.Element
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-! Auxiliary lemmas for the certificates of this folder. -/

namespace Arche.Lessons.Frobenius.Shared

open Polynomial

/-- Different roots of a polynomial stay different under a homomorphism to a field in which the
polynomial has no double root. -/
theorem roots_stay_different {S T : Type*} [CommRing S] [IsDomain S] [Field T] (φ : S →+* T)
    {P : S[X]} (sep : (P.map φ).Separable) {a b : S} (ha : P.eval a = 0) (hb : P.eval b = 0)
    (h : φ a = φ b) : a = b := by
  by_contra ne
  obtain ⟨u, rfl⟩ := dvd_iff_isRoot.mpr ha
  have hu : u.eval b = 0 := by
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hb
    exact hb.resolve_left (sub_ne_zero.mpr (Ne.symm ne))
  obtain ⟨v, rfl⟩ := dvd_iff_isRoot.mpr hu
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X,
    map_C, map_C, ← h, ← mul_assoc] at sep
  exact not_isUnit_X_sub_C (φ a) (sep.squarefree _ (Dvd.intro _ rfl))

section
open NumberField Ideal
variable {L : Type*} [Field L] {p : ℕ} [hp : Fact p.Prime]

/-- `Q ∩ ℤ = pℤ`. -/
theorem int_mem (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) (a : ℤ) :
    (a : 𝓞 L) ∈ Q ↔ (p : ℤ) ∣ a := by
  have h := (Element.liesOver Q hQ).over
  rw [← mem_span_singleton, h, under_def, Ideal.mem_comap, algebraMap_int_eq, eq_intCast]

/-- A Frobenius element acts on a square root of the integer `d` by the Legendre symbol: modulo `Q`
it is `x ^ p = d ^ ((p - 1) / 2) x`, and `x` and `-x` are different modulo `Q`. -/
theorem frob_sqrt [NumberField L] (h2 : p ≠ 2) {x : 𝓞 L} {d : ℤ} (hx : x ^ 2 = d)
    (hd : ¬ (p : ℤ) ∣ d) (Q : Ideal (𝓞 L)) [hQp : Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) {σ : Gal(L/ℚ)}
    (h : IsArithFrobAt ℤ σ Q) : σ • x = (legendreSym p d : 𝓞 L) * x := by
  have odd := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2)
  have h := (Element.frob_iff Q hQ σ).mp h x
  have hpow : x ^ p = (d : 𝓞 L) ^ (p / 2) * x := by
    rw [← hx, ← pow_mul, ← pow_succ]
    congr 1; omega
  -- Euler's criterion
  have euler : ((d ^ (p / 2) - legendreSym p d : ℤ) : 𝓞 L) ∈ Q := by
    rw [int_mem Q hQ, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [legendreSym.eq_pow, sub_self]
  have cong : σ • x - (legendreSym p d : 𝓞 L) * x ∈ Q := by
    have := Q.add_mem h (Q.mul_mem_right x euler)
    rw [hpow] at this
    push_cast at this
    convert this using 1
    ring
  -- both sides are `x` or `-x`
  have sq : (σ • x) ^ 2 = x ^ 2 := by
    rw [← smul_pow', hx]
    exact map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) σ) d
  have hdz : ((d : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have distinct : (2 : 𝓞 L) * x ∉ Q := by
    intro hm
    rcases hQp.mem_or_mem hm with h' | h'
    · have : (p : ℤ) ∣ 2 := (int_mem Q hQ 2).mp (by simpa using h')
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast this))
    · exact hd ((int_mem Q hQ d).mp (by rw [← hx]; exact Q.pow_mem_of_mem h' 2 (by norm_num)))
  rcases legendreSym.eq_one_or_neg_one p hdz with s | s <;> rw [s] at cong ⊢ <;> push_cast at cong ⊢ <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e <;> rw [e] at cong ⊢
  · ring
  · exact absurd (by convert Q.neg_mem cong using 1; ring) distinct
  · exact absurd (by convert cong using 1; ring) distinct
  · ring

end

open scoped NumberField in
/-- The finite ring `𝓞 K / p`. -/
abbrev Red (K : Type*) [Field K] [NumberField K] (p : ℕ) : Type _ :=
  𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}

section Red

open NumberField

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]

omit [NumberField K] in
lemma charP_quotient (I : Ideal (𝓞 K)) (h1 : I ≠ ⊤) (hI : (p : 𝓞 K) ∈ I) : CharP (𝓞 K ⧸ I) p := by
  have : Nontrivial (𝓞 K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h1
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  rw [← map_natCast (Ideal.Quotient.mk I)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hI

lemma span_ne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
  obtain ⟨Q, hQ, h⟩ := Element.exists_prime K p
  intro e
  refine hQ.ne_top (top_le_iff.mp (e ▸ ?_))
  rwa [Ideal.span_singleton_le_iff_mem]

lemma span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.out.ne_zero

instance : CharP (Red K p) p :=
  charP_quotient K p _ (span_ne_top K p) (Ideal.mem_span_singleton_self _)

noncomputable instance : Algebra (ZMod p) (Red K p) := ZMod.algebra _ p

instance : Finite (Red K p) := Ring.HasFiniteQuotients.finiteQuotient (span_ne_bot K p)

end Red

end Arche.Lessons.Frobenius.Shared
