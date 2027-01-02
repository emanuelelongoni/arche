import Arche.Lessons.Next.N1Circle.Sphere
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Section

open Arche.Lessons.Next.N1Circle SphereDegree
open MvPolynomial (X C)
noncomputable section
variable {K : Type} [Field K]

-- Generalize the elimination argument of OneMinusHeight2.SpherePrimes to any height.
abbrev Three (K : Type) [Field K] := MvPolynomial (Fin 3) K
abbrev Two (K : Type) [Field K] := MvPolynomial (Fin 2) K

/-- Eliminate a coordinate. The substitutions are inverse after imposing the two relations. -/
private theorem section_iso (p : S K) (r : (Two K)) (put : (Three K) →ₐ[K] (Two K)) (lift : (Two K) →ₐ[K] (Three K))
    (rel : put (h K - 1) = r) (zero : ∀ T : S K →+* ((Two K) ⧸ Ideal.span {r}),
      (∀ F : (Three K), T (mk F) = Ideal.Quotient.mk _ (put F)) → T p = 0)
    (back : p ∣ mk (lift r)) (left : ∀ i : Fin 3, p ∣ mk (X i) - mk (lift (put (X i))))
    (right : ∀ i : Fin 2, put (lift (X i)) = X i) :
    Nonempty ((S K ⧸ Ideal.span {p}) ≃+* ((Two K) ⧸ Ideal.span {r})) := by
  let T : S K →+* ((Two K) ⧸ Ideal.span {r}) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {r})).comp put.toRingHom) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk _ (put _) = 0
      rw [map_mul, rel, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul])
  have onMk (F : (Three K)) : T (mk F) = Ideal.Quotient.mk _ (put F) := rfl
  have surj : Function.Surjective T := by
    have e : put.comp lift = AlgHom.id K (Two K) := by ext i : 1; exact right i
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
      · change q (mk (MvPolynomial.C c)) = q (mk (lift (put (algebraMap K _ c))))
        rw [AlgHom.commutes, AlgHom.commutes]; rfl
      · exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
          (Ideal.mem_span_singleton.mpr (left i))
    have d : p ∣ mk F - mk (lift (put F)) := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (DFunLike.congr_fun e F))
    obtain ⟨G, hG⟩ := hx
    rw [hG, map_mul, map_mul] at d
    simpa using dvd_add d (back.mul_right (mk (lift G)))
  exact ⟨(Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective surj)⟩


lemma at_height [CharZero K] (c : K) (p : Prime (X 0 ^ 2 + X 1 ^ 2 - C (1-c^2) : Two K)) :
    Prime (mk (C c - X 2)) := by
  let u := mk (C c - X 2)
  let v : Two K := X 0 ^ 2 + X 1 ^ 2 - C (1-c^2)
  have ne : u ≠ 0 := by
    simpa [u,linear,sub_eq_add_neg] using
      linear_ne (K := K) (d := c) (a := 0) (b := 0) (c := -1) (by simp)
  have eq : Nonempty ((S K ⧸ Ideal.span {u}) ≃+* (Two K ⧸ Ideal.span {v})) := by
    refine section_iso u v (MvPolynomial.aeval ![X 0,X 1,C c])
      (MvPolynomial.aeval ![X 0,X 1]) ?_ ?_ ?_ ?_ ?_
    · simp [h,v]
      ring
    · intro T hT
      simp [u,hT]
    · refine ⟨mk (C c + X 2),?_⟩
      simp [v,u]
      linear_combination sphere_eq (K := K)
    · intro i
      fin_cases i <;> simp [u]
      exact ⟨-1, by ring⟩
    · intro i
      fin_cases i <;> simp
  have dom : IsDomain (Two K ⧸ Ideal.span {v}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime p.ne_zero).mpr p)
  exact (Ideal.span_singleton_prime ne).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (eq.some.toMulEquiv.isDomain _))

end

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Section
