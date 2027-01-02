import Arche.Lessons.Next.N1Circle.Sphere

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.SpherePrimes

open Arche.Lessons.Next.N1Circle SphereDegree
open MvPolynomial (X)

abbrev Three := MvPolynomial (Fin 3) ℝ
abbrev Two := MvPolynomial (Fin 2) ℝ

/-- Eliminate a coordinate. The substitutions are inverse after imposing the two relations. -/
private theorem section_iso (p : S ℝ) (r : Two) (put : Three →ₐ[ℝ] Two) (lift : Two →ₐ[ℝ] Three)
    (rel : put (h ℝ - 1) = r) (zero : ∀ T : S ℝ →+* (Two ⧸ Ideal.span {r}),
      (∀ F : Three, T (mk F) = Ideal.Quotient.mk _ (put F)) → T p = 0)
    (back : p ∣ mk (lift r)) (left : ∀ i : Fin 3, p ∣ mk (X i) - mk (lift (put (X i))))
    (right : ∀ i : Fin 2, put (lift (X i)) = X i) :
    Nonempty ((S ℝ ⧸ Ideal.span {p}) ≃+* (Two ⧸ Ideal.span {r})) := by
  let T : S ℝ →+* (Two ⧸ Ideal.span {r}) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {r})).comp put.toRingHom) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk _ (put _) = 0
      rw [map_mul, rel, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul])
  have onMk (F : Three) : T (mk F) = Ideal.Quotient.mk _ (put F) := rfl
  have surj : Function.Surjective T := by
    have e : put.comp lift = AlgHom.id ℝ Two := by ext i : 1; exact right i
    intro x
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨mk (lift F), ?_⟩
    rw [onMk, ← AlgHom.comp_apply, e]; rfl
  have ker : Ideal.span {p} = RingHom.ker T := by
    ext x
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul, zero T onMk, zero_mul]
    intro hx
    obtain ⟨F, rfl⟩ := mk_surj x
    rw [onMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    let q := Ideal.Quotient.mk (Ideal.span {p})
    have e : q.comp mk = (q.comp mk).comp (lift.comp put).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · change q (mk (MvPolynomial.C c)) = q (mk (lift (put (algebraMap ℝ _ c))))
        rw [AlgHom.commutes, AlgHom.commutes]; rfl
      · exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
          (Ideal.mem_span_singleton.mpr (left i))
    have d : p ∣ mk F - mk (lift (put F)) := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (DFunLike.congr_fun e F))
    obtain ⟨G, hG⟩ := hx
    rw [hG, map_mul, map_mul] at d
    simpa using dvd_add d (back.mul_right (mk (lift G)))
  exact ⟨(Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective surj)⟩

def x : S ℝ := mk (X 0)
def z : S ℝ := mk (X 2)

private theorem south :
    Nonempty ((S ℝ ⧸ Ideal.span {1 + z}) ≃+* Sphere.Cone) := by
  refine section_iso (1 + z) Sphere.cone (MvPolynomial.aeval ![X 0, X 1, -1])
    (MvPolynomial.aeval ![X 0, X 1]) ?_ ?_ ?_ ?_ ?_
  · simp [h, Sphere.cone]
  · intro T hT
    simp [z, hT]
  · refine ⟨1 - z, ?_⟩
    simp [Sphere.cone, z]
    linear_combination sphere_eq (K := ℝ)
  · intro i
    fin_cases i <;> simp [z, add_comm]
  · intro i
    fin_cases i <;> simp

private theorem equator :
    Nonempty ((S ℝ ⧸ Ideal.span {x}) ≃+* CircleRings.Circ ℝ) := by
  refine section_iso x (X 0 ^ 2 + X 1 ^ 2 - 1) (MvPolynomial.aeval ![0, X 0, X 1])
    (MvPolynomial.aeval ![X 1, X 2]) ?_ ?_ ?_ ?_ ?_
  · simp [h]
  · intro T hT
    simp [x, hT]
  · refine ⟨-x, ?_⟩
    simp [x]
    linear_combination sphere_eq (K := ℝ)
  · intro i
    fin_cases i <;> simp [x]
  · intro i
    fin_cases i <;> simp

private theorem by_section {p : S ℝ} (hp : p ≠ 0) {A : Type} [CommRing A] [IsDomain A]
    (e : Nonempty ((S ℝ ⧸ Ideal.span {p}) ≃+* A)) : Prime p := by
  obtain ⟨e⟩ := e
  have hd : IsDomain (S ℝ ⧸ Ideal.span {p}) := e.toMulEquiv.isDomain _
  exact (Ideal.span_singleton_prime hp).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hd)

/-- The three prime sections and the two products of nonunits, in the order of the drill. -/
theorem prime_by_quotient :
    Prime (1 - z) ∧ Prime (1 + z) ∧ ¬ Prime (x ^ 2) ∧ ¬ Prime (1 - z ^ 2) ∧ Prime x ∧
    1 - z ^ 2 = (1 - z) * (1 + z) ∧
    Nonempty ((S ℝ ⧸ Ideal.span {1 - z}) ≃+* Sphere.Cone) ∧
    Nonempty ((S ℝ ⧸ Ideal.span {1 + z}) ≃+* Sphere.Cone) ∧
    Nonempty ((S ℝ ⧸ Ideal.span {x}) ≃+* CircleRings.Circ ℝ) ∧
    Irreducible (X 0 ^ 2 + X 1 ^ 2 : Two) ∧ Irreducible (X 0 ^ 2 + X 1 ^ 2 - 1 : Two) := by
  have circle : IsDomain (CircleRings.Circ ℝ) := Sphere.sphere.2.2.1.1
  have hp : Prime (1 + z) := by
    refine by_section ?_ south
    simpa [linear, z] using linear_ne (K := ℝ) (d := 1) (a := 0) (b := 0) (c := 1) (by simp)
  have hx : Prime x := by
    refine by_section ?_ equator
    simpa [linear, x] using linear_ne (K := ℝ) (d := 0) (a := 1) (b := 0) (c := 0) (by simp)
  have eq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  refine ⟨Sphere.w_prime, hp, ?_, ?_, hx, eq, ⟨Sphere.coneIso⟩, south, equator,
    Sphere.cone_prime.irreducible, ?_⟩
  · intro h
    exact (h.irreducible.isUnit_or_isUnit (sq x)).elim hx.not_isUnit hx.not_isUnit
  · intro h
    exact (h.irreducible.isUnit_or_isUnit eq).elim Sphere.w_prime.not_isUnit hp.not_isUnit
  · have ne : (X 0 ^ 2 + X 1 ^ 2 - 1 : Two) ≠ 0 := by
      intro e
      have := congrArg (MvPolynomial.eval fun _ => (0 : ℝ)) e
      simp at this
    exact ((Ideal.span_singleton_prime ne).mp
      ((Ideal.Quotient.isDomain_iff_prime _).mp circle)).irreducible

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.SpherePrimes
