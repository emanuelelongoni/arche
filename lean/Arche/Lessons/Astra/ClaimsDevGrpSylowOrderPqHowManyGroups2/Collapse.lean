import Arche.Lessons.Catalogue.Sylow.OrderPQPresentation

namespace Arche.Lessons.Astra.ClaimsDevGrpSylowOrderPqHowManyGroups2.Collapse

open Arche.Lessons.Catalogue.Sylow
open OrderPQPresentation

/-- After p conjugations, the first generator is both a and a^(s^p).
Its order divides q, so an inadmissible exponent forces it to be trivial. -/
lemma first (p q : ℕ) (hq : q.Prime) (s : ℤ) (bad : ¬ s^p ≡ 1 [ZMOD q]) :
    ga p q s = 1 := by
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one (ga_pow (p := p) s)) with e | e
  · exact orderOf_eq_one_iff.mp e
  · have eq := OrderPQ.conjugate_powers (conj_rel (p := p) (q := q) s) 1 p
    rw [gb_pow, inv_one, one_mul, mul_one, one_mul, zpow_eq_zpow_iff_modEq, e] at eq
    exact (bad eq.symm).elim

/-- The presentation still maps onto the cyclic group of order p, in which
the first p powers of the second generator are distinct. -/
theorem certificate (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (_lt : p < q)
    (s : ℤ) (_unit : ¬ (q : ℤ) ∣ s) (bad : ¬ s^p ≡ 1 [ZMOD q]) :
    Nat.card (Gt p q s) = p ∧ ga p q s = 1 := by
  have ha := first p q hq s bad
  let c := Multiplicative.ofAdd (1 : ZMod p)
  have hc : orderOf c = p := by
    unfold c
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  obtain ⟨f,_,fb⟩ := von_dyck (t := s) (one_pow (M := Multiplicative (ZMod p)) q)
    (show c^p = 1 by simpa only [hc] using pow_orderOf_eq_one c) (by simp)
  have bij : Function.Bijective (fun i : Fin p => gb p q s ^ i.val) := by
    constructor
    · intro i j e
      have eq : f (gb p q s ^ i.val) = f (gb p q s ^ j.val) := congrArg f e
      rw [map_pow, map_pow, fb] at eq
      exact Fin.ext (pow_injOn_Iio_orderOf (x := c)
        (show i.val < orderOf c by rw [hc]; exact i.isLt)
        (show j.val < orderOf c by rw [hc]; exact j.isLt) eq)
    · intro g
      obtain ⟨i,j,_,hj,e⟩ := normal_form hp hq s g
      rw [ha, one_pow, one_mul] at e
      exact ⟨⟨j,hj⟩,e.symm⟩
  exact ⟨(Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans (Nat.card_fin p), ha⟩

end Arche.Lessons.Astra.ClaimsDevGrpSylowOrderPqHowManyGroups2.Collapse
