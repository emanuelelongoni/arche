import Arche.Lessons.Next.N1Circle.CircleRings

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Quotient

open Arche.Lessons.Next.N1Circle.CircleRings
open MvPolynomial (X)

abbrev Two := MvPolynomial (Fin 2) ℂ
abbrev R := Circ ℂ
def x : R := mk (X 0)
def y : R := mk (X 1)
def i : R := const Complex.I
def u : R := x + i * y

abbrev Q := R ⧸ Ideal.span {x}
def q : R →+* Q := Ideal.Quotient.mk _
def rel : Polynomial ℂ := Polynomial.X ^ 2 - 1
abbrev A := Polynomial ℂ ⧸ Ideal.span {rel}
def put : Two →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![0, Polynomial.X]
def back : Polynomial ℂ →ₐ[ℂ] Two := Polynomial.aeval (X 1)

/-- Set x to zero and keep y as the polynomial variable. -/
def reduce : R →+* A :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {rel})).comp put.toRingHom) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk _ (put _) = 0
    have e : put (X 0 ^ 2 + X 1 ^ 2 - 1) = rel := by simp [put, rel]
    rw [map_mul, e, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul])

theorem onMk (F : Two) : reduce (mk F) = Ideal.Quotient.mk _ (put F) := rfl

theorem onto : Function.Surjective reduce := by
  have e : put.comp back = AlgHom.id ℂ (Polynomial ℂ) := by
    ext : 1
    simp [put, back]
  intro z
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨mk (back F), ?_⟩
  rw [onMk, ← AlgHom.comp_apply, e]; rfl

theorem kernel : Ideal.span {x} = RingHom.ker reduce := by
  ext z
  rw [Ideal.mem_span_singleton, RingHom.mem_ker]
  constructor
  · rintro ⟨g, rfl⟩
    simp [x, onMk, put]
  intro hz
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective z
  change reduce (mk F) = 0 at hz
  change x ∣ mk F
  rw [onMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  have e : q.comp mk = (q.comp mk).comp (back.comp put).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · change q (mk (MvPolynomial.C c)) = q (mk (back (put (algebraMap ℂ _ c))))
      rw [AlgHom.commutes, AlgHom.commutes]; rfl
    · change q (mk (X j)) = q (mk (back (put (X j))))
      have qx : q (mk (X 0)) = 0 := Ideal.Quotient.mk_singleton_self x
      fin_cases j <;> simp [put, back, qx]
  have d : x ∣ mk F - mk (back (put F)) := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (DFunLike.congr_fun e F))
  have p : x ∣ mk (back rel) := by
    refine ⟨-x, ?_⟩
    simp [x, back, rel]
    linear_combination circle_eq (K := ℂ)
  obtain ⟨G, hG⟩ := hz
  rw [hG, map_mul, map_mul] at d
  simpa using dvd_add d (p.mul_right (mk (back G)))

def iso : Q ≃+* A :=
  (Ideal.quotEquivOfEq kernel).trans (RingHom.quotientKerEquivOfSurjective onto)

/-- Evaluation at (0,t) for t = ±1. -/
def point (t : ℂ) (ht : t ^ 2 = 1) : R →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval ![0, t]) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [ht])

theorem values (t : ℂ) (ht : t ^ 2 = 1) :
    point t ht x = 0 ∧ point t ht y = t ∧ point t ht i = Complex.I := by
  change (MvPolynomial.eval ![0,t] (X 0) : ℂ) = 0 ∧
    (MvPolynomial.eval ![0,t] (X 1) : ℂ) = t ∧
    (MvPolynomial.eval ![0,t] (MvPolynomial.C Complex.I) : ℂ) = Complex.I
  simp

/-- The remaining relation and both nonzero zero divisors, with the factorization
of x up to the unit 2u and the two points where the factors vanish. -/
theorem which_ring_remains :
    Nonempty (Q ≃+* (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℂ)})) ∧
    iso (q y) = Ideal.Quotient.mk (Ideal.span {rel}) Polynomial.X ∧
    q y ^ 2 = 1 ∧ q y ^ 2 ≠ 0 ∧ q y - 1 ≠ 0 ∧ q y + 1 ≠ 0 ∧
    (q y - 1) * (q y + 1) = 0 ∧ ¬ Prime x ∧
    IsUnit (2 * u) ∧ x * (2 * u) = (u - i) * (u + i) ∧
    ¬ IsUnit (u - i) ∧ ¬ IsUnit (u + i) ∧
    point 1 (by simp) (u - i) = 0 ∧ point (-1) (by simp) (u + i) = 0 := by
  obtain ⟨px, py, pi⟩ := values 1 (by simp)
  obtain ⟨mx, my, mi⟩ := values (-1) (by simp)
  have dn : ¬ x ∣ y - 1 := by
    rintro ⟨g, hg⟩
    have e := congrArg (point (-1) (by simp)) hg
    rw [map_sub, map_one, my, map_mul, mx, zero_mul] at e
    norm_num at e
  have dp : ¬ x ∣ y + 1 := by
    rintro ⟨g, hg⟩
    have e := congrArg (point 1 (by simp)) hg
    rw [map_add, map_one, py, map_mul, px, zero_mul] at e
    norm_num at e
  have n : q y - 1 ≠ 0 := by
    rw [← map_one q, ← map_sub, q, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dn
  have p : q y + 1 ≠ 0 := by
    rw [← map_one q, ← map_add, q, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dp
  have eq : x ^ 2 + y ^ 2 = 1 := circle_eq
  have sq : q y ^ 2 = 1 := by
    rw [← map_pow, ← map_one q, q, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    exact ⟨-x, by linear_combination eq⟩
  have d : x ∣ (y - 1) * (y + 1) := ⟨-x, by linear_combination eq⟩
  have pu : point 1 (by simp) (u - i) = 0 := by simp [u, px, py]
  have mu : point (-1) (by simp) (u + i) = 0 := by simp [u, mx, my]
  refine ⟨⟨iso⟩, ?_, sq, ?_, n, p, by linear_combination sq,
    fun h => (h.dvd_or_dvd d).elim dn dp, ?_, ?_, ?_, ?_, pu, mu⟩
  · change reduce (mk (X 1)) = _
    rw [onMk]; simp [put]
  · rw [sq]
    intro h
    exact n (by linear_combination (q y - 1) * h)
  · have two : IsUnit (2 : R) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map const
    exact two.mul uUnit.isUnit
  · have e : i * i = -1 := const_I
    unfold u
    linear_combination eq + (1 - y ^ 2) * e
  · intro hu
    exact not_isUnit_zero (pu ▸ hu.map (point 1 (by simp)))
  · intro hu
    exact not_isUnit_zero (mu ▸ hu.map (point (-1) (by simp)))

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Quotient
