import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Polynomials and their functions on a finite field

Certificates for `ring.free.values.proof`, `ring.free.vanishing.proof` and
`ring.free.false-finite.witness`.  "Zero or of degree less than `q`" is `p.degree < q`, where the
degree of the zero polynomial is `⊥`.  Mathlib's results on `X ^ q - X` over finite fields are
not used.
-/

namespace Arche.Lessons.First.W6Polynomials.Values

open Polynomial

/-- The root bound for distinct roots, as the proofs cite it. -/
theorem root_bound {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0) (s : Finset R)
    (hs : ∀ a ∈ s, p.eval a = 0) : s.card ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun a ha => (mem_roots hp).2 (hs a ha)

section AllFunctions

/-- Step 1. On a finite field the formula of Lagrange, with all elements as points, gives every
function. -/
theorem of_finite_field {F : Type*} [Field F] [Finite F] (h : F → F) :
    ∃ p : F[X], ∀ a, p.eval a = h a := by
  classical
  have := Fintype.ofFinite F
  exact ⟨Lagrange.interpolate Finset.univ id h, fun a =>
    Lagrange.eval_interpolate_at_node (v := id) h (Function.injective_id.injOn)
      (Finset.mem_univ a)⟩

variable {R : Type*} [CommRing R]

/-- Step 2. If the function that is `1` at `0` and `0` elsewhere is given by `p`, then every nonzero
element is invertible. -/
theorem inverse {p : R[X]} (h0 : p.eval 0 = 1) (h : ∀ a, a ≠ 0 → p.eval a = 0) {a : R}
    (ha : a ≠ 0) : ∃ b, a * b = 1 := by
  have c0 : p.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, h0]
  have e : p.eval a = 1 + a * p.divX.eval a := by
    conv_lhs => rw [← divX_mul_X_add p]
    rw [eval_add, eval_mul, eval_X, eval_C, c0]
    ring
  rw [h a ha] at e
  exact ⟨-p.divX.eval a, by linear_combination e⟩

/-- Step 3. In a domain the same polynomial has at most `deg p` nonzero roots, so the ring is
finite. -/
theorem finite [IsDomain R] {p : R[X]} (h0 : p.eval 0 = 1) (h : ∀ a, a ≠ 0 → p.eval a = 0) :
    Finite R := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h0
  by_contra hf
  have : Infinite R := not_finite_iff_infinite.1 hf
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq R (p.natDegree + 2)
  have h1 := root_bound hp (s.erase 0) fun a ha => h a (Finset.ne_of_mem_erase ha)
  have h2 := Finset.pred_card_le_card_erase (s := s) (a := 0)
  omega

/-- `ring.free.values.proof`. Every function `R → R` is given by a polynomial exactly if `R` is a
field with finitely many elements. -/
theorem values [Nontrivial R] :
    (∀ h : R → R, ∃ p : R[X], ∀ a, p.eval a = h a) ↔ IsField R ∧ Finite R := by
  classical
  constructor
  · intro H
    obtain ⟨p, hp⟩ := H fun a => if a = 0 then 1 else 0
    have h0 : p.eval 0 = 1 := by simp [hp]
    have h1 : ∀ a, a ≠ 0 → p.eval a = 0 := fun a ha => by simp [hp, ha]
    have hF : IsField R := ⟨exists_pair_ne R, mul_comm, fun ha => inverse h0 h1 ha⟩
    have := hF.isDomain
    exact ⟨hF, finite h0 h1⟩
  · rintro ⟨hF, _⟩ h
    let := hF.toField
    exact of_finite_field h

end AllFunctions

section Vanishing

variable {F : Type*} [Field F] [Fintype F]

/-- The form of the root bound used three times: a polynomial that is zero or of degree less than
`q` and vanishes at all `q` elements is zero. -/
theorem eq_zero_of_vanish {r : F[X]} (hd : r.degree < Fintype.card F) (h : ∀ a, r.eval a = 0) :
    r = 0 := by
  by_contra hr
  have h1 := root_bound hr Finset.univ fun a _ => h a
  rw [Finset.card_univ] at h1
  exact absurd ((natDegree_lt_iff_degree_lt hr).2 hd) (not_lt.2 h1)

/-- Step 1, first half. The `q - 1` nonzero elements form a group. -/
theorem pow_q (a : F) : a ^ Fintype.card F = a := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_pow Fintype.card_ne_zero
  · have h1 : (Units.mk0 a ha) ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    have h2 : a ^ (Fintype.card F - 1) = 1 := by
      rw [← Fintype.card_units]
      have h3 := congrArg Units.val h1
      rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h3
    calc a ^ Fintype.card F = a ^ (Fintype.card F - 1 + 1) := by
          rw [Nat.sub_add_cancel Fintype.card_pos]
      _ = a := by rw [pow_succ, h2, one_mul]

theorem monic_q : (X ^ Fintype.card F - X : F[X]).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)

theorem degree_q : (X ^ Fintype.card F - X : F[X]).degree = Fintype.card F := by
  have h : (X : F[X]).degree < (X ^ Fintype.card F : F[X]).degree := by
    rw [degree_X, degree_X_pow]; exact_mod_cast Fintype.one_lt_card
  rw [degree_sub_eq_left_of_degree_lt h, degree_X_pow]

/-- Step 1, second half. The difference of the two monic polynomials of degree `q` has smaller
degree and `q` roots. -/
theorem product : (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a) := by
  classical
  have hm : (∏ a : F, (X - C a)).Monic := monic_prod_X_sub_C _ _
  have hd : (∏ a : F, (X - C a)).degree = ((Fintype.card F : ℕ) : WithBot ℕ) := by
    rw [degree_prod]; simp
  rw [← sub_eq_zero]
  apply eq_zero_of_vanish
  · have := degree_sub_lt_left (degree_q.trans hd.symm) (monic_q (F := F)).ne_zero
      (by rw [monic_q.leadingCoeff, hm.leadingCoeff])
    rwa [degree_q] at this
  · intro a
    rw [eval_sub, eval_prod, Finset.prod_eq_zero (Finset.mem_univ a) (by simp)]
    simp [pow_q]

/-- Step 2. Divide by `X ^ q - X`; the remainder vanishes everywhere too. -/
theorem vanish_iff (f : F[X]) :
    (∀ a, f.eval a = 0) ↔ (X ^ Fintype.card F - X : F[X]) ∣ f := by
  constructor
  · intro h
    have e := modByMonic_add_div f (X ^ Fintype.card F - X : F[X])
    have hr : f %ₘ (X ^ Fintype.card F - X) = 0 := by
      apply eq_zero_of_vanish
      · simpa only [degree_q] using degree_modByMonic_lt f (monic_q (F := F))
      · intro a
        have := congrArg (eval a) e
        simpa [pow_q, h a] using this
    rw [hr, zero_add] at e
    exact ⟨_, e.symm⟩
  · rintro ⟨u, rfl⟩ a
    simp [pow_q]

/-- Step 3, first half. Exactly one polynomial that is zero or of degree less than `q` gives a
prescribed function. -/
theorem unique_poly (h : F → F) :
    ∃! p : F[X], p.degree < Fintype.card F ∧ ∀ a, p.eval a = h a := by
  obtain ⟨f, hf⟩ := of_finite_field h
  refine ⟨f %ₘ (X ^ Fintype.card F - X), ⟨?_, fun a => ?_⟩, ?_⟩
  · simpa only [degree_q] using degree_modByMonic_lt f (monic_q (F := F))
  · have := congrArg (eval a) (modByMonic_add_div f (X ^ Fintype.card F - X : F[X]))
    simpa [pow_q, hf a] using this
  · rintro p ⟨hp, hv⟩
    have hr : (f %ₘ (X ^ Fintype.card F - X)).degree < Fintype.card F := by
      simpa only [degree_q] using degree_modByMonic_lt f (monic_q (F := F))
    have hdvd : (X ^ Fintype.card F - X : F[X]) ∣ p - f %ₘ (X ^ Fintype.card F - X) := by
      rw [← vanish_iff]
      intro a
      have := congrArg (eval a) (modByMonic_add_div f (X ^ Fintype.card F - X : F[X]))
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, pow_q, sub_self, zero_mul,
        add_zero] at this
      rw [eval_sub, this, hv, hf, sub_self]
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt hdvd ?_
    rw [degree_q]
    exact (degree_sub_le _ _).trans_lt (max_lt hp hr)

/-- A polynomial goes to its function; the ring `F → F` has the operations value by value. -/
noncomputable def toFunction (F : Type*) [Field F] : F[X] →+* (F → F) := RingHom.pi fun a => evalRingHom a

omit [Fintype F] in
@[simp] theorem toFunction_apply (f : F[X]) (a : F) : toFunction F f a = f.eval a := rfl

/-- Step 3, second half. The map from polynomials to functions gives a bijective ring map from the
classes modulo `X ^ q - X`. -/
theorem quotient :
    ∃ e : (F[X] ⧸ Ideal.span {(X ^ Fintype.card F - X : F[X])}) ≃+* (F → F),
      ∀ (f : F[X]) (a : F), e (Ideal.Quotient.mk _ f) a = f.eval a := by
  have hk : ∀ f ∈ Ideal.span {(X ^ Fintype.card F - X : F[X])}, toFunction F f = 0 := by
    intro f hf
    funext a
    exact (vanish_iff f).2 (Ideal.mem_span_singleton.1 hf) a
  let φ := Ideal.Quotient.lift _ (toFunction F) hk
  have hφ : ∀ f, φ (Ideal.Quotient.mk _ f) = toFunction F f := fun f => Ideal.Quotient.lift_mk _ _ _
  have inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hφ, hφ] at hxy
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← vanish_iff]
    intro a
    rw [eval_sub, sub_eq_zero]
    exact congrFun hxy a
  have surj : Function.Surjective φ := by
    intro h
    obtain ⟨f, hf⟩ := of_finite_field h
    exact ⟨Ideal.Quotient.mk _ f, by rw [hφ]; exact funext hf⟩
  exact ⟨RingEquiv.ofBijective φ ⟨inj, surj⟩, fun f a => congrFun (hφ f) a⟩

/-- `ring.free.vanishing.proof`. Parts (a), (b) and (c) for a field with `q` elements. -/
theorem vanishing :
    ((∀ a : F, a ^ Fintype.card F = a) ∧
      (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a)) ∧
    (∀ f : F[X], (∀ a, f.eval a = 0) ↔ (X ^ Fintype.card F - X : F[X]) ∣ f) ∧
    (∀ h : F → F, ∃! p : F[X], p.degree < Fintype.card F ∧ ∀ a, p.eval a = h a) ∧
    ∃ e : (F[X] ⧸ Ideal.span {(X ^ Fintype.card F - X : F[X])}) ≃+* (F → F),
      ∀ (f : F[X]) (a : F), e (Ideal.Quotient.mk _ f) a = f.eval a :=
  ⟨⟨pow_q, product⟩, vanish_iff, unique_poly, quotient⟩

end Vanishing

section FalseFinite

/-- The polynomial `2X² + 2X` over the residues modulo `4`. -/
noncomputable def twice : (ZMod 4)[X] := C 2 * X ^ 2 + C 2 * X

theorem twice_eq : twice = C 2 * X * (X + 1) := by rw [twice]; ring

theorem twice_natDegree : twice.natDegree = 2 := by
  have h : (2 : ZMod 4) ≠ 0 := by decide
  rw [twice]
  compute_degree!

theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have := twice_natDegree
  simp [h] at this

theorem twice_eval (a : ZMod 4) : twice.eval a = 0 := by
  have h : ∀ a : ZMod 4, 2 * a ^ 2 + 2 * a = 0 := by decide
  simpa [twice] using h a

/-- The refuted claim, for all finite commutative rings with at least two elements. -/
def Claim : Prop :=
  ∀ (R : Type) [CommRing R] [Fintype R], 2 ≤ Fintype.card R →
    ∀ p q : R[X], p.degree < Fintype.card R → q.degree < Fintype.card R →
      (∀ a, p.eval a = q.eval a) → p = q

theorem not_claim : ¬ Claim := by
  intro H
  refine twice_ne_zero (H (ZMod 4) (by simp [ZMod.card]) twice 0 ?_ ?_ fun a => ?_)
  · rw [degree_eq_natDegree twice_ne_zero, twice_natDegree, ZMod.card]
    norm_num
  · rw [degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [twice_eval, eval_zero]

/-- `ring.free.false-finite.witness`. The polynomial `2X² + 2X = 2X(X + 1)` over `ℤ/4` and the
failure of the claim; the root count in a field and what fails modulo `4`; the claim for a finite
field, and for a domain with infinitely many elements without a bound for the degree. -/
theorem false_finite :
    (twice = C 2 * X * (X + 1) ∧ twice.natDegree = 2 ∧ twice ≠ 0 ∧
      (∀ a : ZMod 4, twice.eval a = (0 : (ZMod 4)[X]).eval a) ∧ ¬ Claim) ∧
    ((∀ (F : Type*) [Field F] (p : F[X]), p ≠ 0 → ∀ s : Finset F, (∀ a ∈ s, p.eval a = 0) →
        s.card ≤ p.natDegree) ∧
      (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0 ∧
      ∃ s : Finset (ZMod 4), s.card = 4 ∧ ∀ a ∈ s, twice.eval a = 0) ∧
    (∀ (F : Type*) [Field F] [Fintype F] (p q : F[X]), p.degree < Fintype.card F →
      q.degree < Fintype.card F → (∀ a, p.eval a = q.eval a) → p = q) ∧
    ∀ (R : Type*) [CommRing R] [IsDomain R] [Infinite R] (p q : R[X]), p ≠ q →
      ∃ a, p.eval a ≠ q.eval a := by
  refine ⟨⟨twice_eq, twice_natDegree, twice_ne_zero, fun a => by rw [twice_eval, eval_zero],
    not_claim⟩, ⟨fun F _ p hp s hs => root_bound hp s hs, by decide, by decide,
    Finset.univ, by simp [ZMod.card], fun a _ => twice_eval a⟩, ?_, ?_⟩
  · intro F _ _ p q hp hq h
    exact (unique_poly fun a => q.eval a).unique ⟨hp, h⟩ ⟨hq, fun _ => rfl⟩
  · intro R _ _ _ p q hpq
    by_contra! h
    exact hpq (Polynomial.funext h)

end FalseFinite

end Arche.Lessons.First.W6Polynomials.Values
