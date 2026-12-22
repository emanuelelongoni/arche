import Arche.Lessons.Rings.Reciprocal
import Arche.Lessons.Rings.Eisenstein

namespace Arche.Reciprocal
open Polynomial Arche.EisensteinDivisibility

theorem backward {f : ℤ[X]} {p : ℕ} (hp : p.Prime) (hd : 0 < f.natDegree)
    (low : ∀ i : ℕ, 0 < i → (p:ℤ) ∣ f.coeff i)
    (top : ¬ (p:ℤ)^2 ∣ f.leadingCoeff) (hc : ¬(p:ℤ) ∣ f.coeff 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ (f.IsPrimitive → Irreducible f) := by
  have nz : f.coeff 0 ≠ 0 := fun h => hc (by rw [h]; exact dvd_zero _)
  have hz := Nat.prime_iff_prime_int.mp hp
  have ns := eisenstein ℤ (Ideal.span {(p:ℤ)}) ((Ideal.span_singleton_prime hz.ne_zero).mpr hz)
    f.natDegree f.reverse (keep nz).le
    (by rw [Ideal.mem_span_singleton,coeff_reverse,revAt_le le_rfl,tsub_self]; exact hc)
    (fun i hi => by rw [Ideal.mem_span_singleton,coeff_reverse,revAt_le hi.le]; exact low _ (by omega))
    (by rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_zero_reverse]; exact top)
  have bound {g : ℤ[X]} (d : g.natDegree < f.natDegree) : g.reverse.degree < f.natDegree :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (((show g.reverse.natDegree ≤ g.natDegree by rw [reverse_natDegree]; exact Nat.sub_le _ _)).trans_lt d))
  have prim := isPrimitive_primPart f
  have irr : Irreducible f.primPart := by
    refine ⟨not_isUnit_of_natDegree_pos _ (by rwa [natDegree_primPart]),?_⟩
    intro g h e
    by_cases dg : g.natDegree ≤ 0
    · left
      rw [eq_C_of_natDegree_le_zero dg] at e ⊢
      exact isUnit_C.mpr (prim _ ⟨h,e⟩)
    by_cases dh : h.natDegree ≤ 0
    · right
      rw [eq_C_of_natDegree_le_zero dh] at e ⊢
      exact isUnit_C.mpr (prim _ ⟨g,e.trans (mul_comm _ _)⟩)
    have sum : f.natDegree = g.natDegree + h.natDegree := by
      rw [← natDegree_primPart f,e,natDegree_mul (ne_zero_of_natDegree_gt (Nat.lt_of_not_ge dg))
        (ne_zero_of_natDegree_gt (Nat.lt_of_not_ge dh))]
    have t : f = (C f.content*g)*h := by
      calc f = C f.content*f.primPart := eq_C_content_mul_primPart f
           _ = _ := by rw [e,mul_assoc]
    have b : (C f.content*g).natDegree < f.natDegree :=
      natDegree_mul_le.trans_lt (by rw [natDegree_C]; omega)
    exact (ns ⟨_,_,bound b,bound (g:=h) (by omega),
      (congrArg reverse t).trans (laws _ _).1⟩).elim
  refine ⟨?_,fun h => by rwa [h.primPart_eq] at irr⟩
  have q := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp irr
  have e := congrArg (fun r : ℤ[X] => r.map (Int.castRingHom ℚ)) (eq_C_content_mul_primPart f)
  rw [Polynomial.map_mul,map_C] at e
  have n : f.content ≠ 0 := mt content_eq_zero_iff.mp (ne_zero_of_natDegree_gt hd)
  have u : IsUnit (C ((Int.castRingHom ℚ) f.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using n))
  rw [e]
  exact (associated_unit_mul_left _ _ u).symm.irreducible q

theorem counterZ :
    let f : ℤ[X] := C 3 + C 6*X
    f.natDegree = 1 ∧ (∀ i : ℕ, 0 < i → (2:ℤ) ∣ f.coeff i) ∧
    ¬ (2:ℤ)^2 ∣ f.leadingCoeff ∧ ¬ (2:ℤ) ∣ f.coeff 0 ∧
    f = C 3*(1+C 2*X) ∧ ¬ Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) := by
  let f : ℤ[X] := C 3 + C 6*X
  have d : f.natDegree = 1 := by unfold f; compute_degree!
  have low : ∀ i : ℕ, 0 < i → (2:ℤ) ∣ f.coeff i := by
    intro i hi
    by_cases t : i = 1
    · subst i; norm_num [f]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  have top : ¬ (2:ℤ)^2 ∣ f.leadingCoeff := by
    rw [leadingCoeff,d]; norm_num [f]
  have hc : ¬ (2:ℤ) ∣ f.coeff 0 := by norm_num [f]
  have e : f = C 3*(1+C 2*X) := by unfold f; rw [mul_add,mul_one,← mul_assoc,← map_mul]; norm_num
  refine ⟨d,low,top,hc,e,?_,(backward Nat.prime_two (by omega : 0 < f.natDegree) low top hc).1⟩
  intro irr
  rcases irr.isUnit_or_isUnit e with u|u
  · have v : IsUnit (3:ℤ) := isUnit_C.mp u
    norm_num [Int.isUnit_iff] at v
  · exact not_isUnit_of_natDegree_pos _ (show 0 < (1+C 2*X : ℤ[X]).natDegree by rw [show (1+C 2*X : ℤ[X]).natDegree = 1 by compute_degree!]; decide) u

end Arche.Reciprocal
