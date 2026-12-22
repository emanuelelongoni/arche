import Arche.Lessons.Rings.EisensteinElements

namespace Arche.EisensteinElements
open Polynomial Arche.EisensteinDivisibility
noncomputable section

def trinomial (p : ℤ) (n : ℕ) : ℤ[X] := X^n + C p * X + C (p^2)

theorem oneCase (p : ℤ) (hp : 0 < p) : Irreducible (trinomial p 1) := by
  have e : trinomial p 1 = C (1+p) * X + C (p^2) := by simp [trinomial,add_mul]
  have pc : 1+p ≠ 0 := by omega
  rw [e]
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · rw [degree_add_eq_left_of_degree_lt]
    · rw [degree_C_mul_X pc]
    · rw [degree_C_mul_X pc]
      exact lt_of_le_of_lt degree_C_le (by decide)
  · intro d u v
    simp only [coeff_add,coeff_C_mul_X,coeff_C] at u v
    simp at u v
    apply isUnit_of_dvd_one
    rw [show (1:ℤ) = p^2 - (1+p)*(p-1) by ring]
    exact dvd_sub u (dvd_mul_of_dvd_left v _)

private theorem surviving {g : ℤ[X]} (m : g.Monic) (P : Ideal ℤ) [P.IsPrime]
    {i : ℕ} {a : ℤ ⧸ P} (ha : a ≠ 0) (e : red P g = C a * X^i) :
    g.natDegree = i := by
  rw [← m.natDegree_map (Ideal.Quotient.mk P)]
  change (red P g).natDegree = i
  rw [e,natDegree_C_mul ha,natDegree_X_pow]

private theorem avoidLine {f g : ℤ[X]} {p : ℤ}
    (eg : g ∣ f) (gm : g.Monic) (pos : 0 < g.natDegree)
    (sg : g.coeff 0 = p ∨ g.coeff 0 = -p)
    (a : eval p f ≠ 0) (b : eval (-p) f ≠ 0) : 1 < g.natDegree := by
  by_contra! h
  rw [gm.eq_X_add_C (by omega)] at eg
  rcases sg with s|s
  · apply b
    rw [s,← sub_neg_eq_add,← C_neg] at eg
    exact dvd_iff_isRoot.mp eg
  · apply a
    rw [s,C_neg,← sub_eq_add_neg] at eg
    exact dvd_iff_isRoot.mp eg

private theorem multiples {P : Ideal ℤ} {g : ℤ[X]} {a : ℤ ⧸ P}
    (e : red P g = C a * X^g.natDegree) {k : ℕ} (h : k < g.natDegree) :
    g.coeff k ∈ P := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,← coeff_map]
  change (red P g).coeff k = 0
  rw [e,coeff_C_mul_X_pow,ite_eq_right h.ne]

theorem manyCase {p : ℤ} (hp : Prime p) (pos : 0 < p) {n : ℕ} (hn : 1 < n) :
    Irreducible (trinomial p n) := by
  let f := trinomial p n
  have co (i : ℕ) : f.coeff i = (if i = n then 1 else 0) +
      (if i = 1 then p else 0) + (if i = 0 then p^2 else 0) := by
    simp only [f,trinomial,coeff_add,coeff_C_mul_X,coeff_X_pow,coeff_C]
  have c : f.coeff 0 = p^2 := by simp [co,show 0 ≠ n by omega]
  have l : f.coeff 1 = p := by simp [co,hn.ne]
  have t : f.coeff n = 1 := by
    simp [co,hn.ne',show n ≠ 0 by omega]
  have d : f.natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (show f.coeff n ≠ 0 by rw [t]; decide))
    intro k hk
    simp [co,hk.ne',show k ≠ 0 by omega,
      show k ≠ 1 by omega]
  have m : f.Monic := by rw [Monic,leadingCoeff,d,t]
  have a : eval p f ≠ 0 := by simp only [f,trinomial,eval_add,eval_mul,eval_C,eval_pow,eval_X]; positivity
  have b : eval (-p) f ≠ 0 := by
    simp only [f,trinomial,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    rw [show (-p)^n + p * -p + p^2 = (-p)^n by ring]
    exact pow_ne_zero _ (neg_ne_zero.mpr hp.ne_zero)
  change Irreducible f
  rw [m.irreducible_iff_lt_natDegree_lt (by intro h; rw [h,natDegree_one] at d; omega)]
  intro g gm gd
  rw [Finset.mem_Ioc,d] at gd
  rintro ⟨h,e⟩
  have hm := gm.of_mul_monic_left (show (g*h).Monic from e ▸ m)
  have sum : n = g.natDegree + h.natDegree := by
    rw [← d,e,natDegree_mul gm.ne_zero hm.ne_zero]
  let P := Ideal.span {p}
  let _ : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have low : ∀ i, i < n → f.coeff i ∈ P := by
    intro i hi
    apply Ideal.mem_span_singleton.mpr
    by_cases hz : i = 0
    · rw [hz,c,sq]; exact dvd_mul_right _ _
    by_cases hu : i = 1
    · rw [hu,l]
    simp [co,hi.ne,hz,hu]
  have nz : Ideal.Quotient.mk P (f.coeff n) ≠ 0 := by rw [t,map_one]; exact one_ne_zero
  obtain ⟨i,j,x,y,hx,hy,rg,rh,_⟩ := monomialProduct _ _ _ _ nz (reduce P n f g h d.le low e)
  rw [← surviving gm P hx rg] at rg
  rw [← surviving hm P hy rh] at rh
  obtain ⟨u,eu⟩ := Ideal.mem_span_singleton.mp (multiples rg gd.1)
  have hd : 0 < h.natDegree := by omega
  obtain ⟨v,ev⟩ := Ideal.mem_span_singleton.mp (multiples rh hd)
  rw [e,mul_coeff_zero,eu,ev,mul_mul_mul_comm,← sq] at c
  have uv : u*v = 1 := mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (c.trans (mul_one _).symm)
  have signs : ∀ z : ℤ, IsUnit z → p*z = p ∨ p*z = -p := by
    intro z hz
    rcases Int.isUnit_iff.mp hz with rfl|rfl <;> simp
  have sg := avoidLine (show g ∣ f from ⟨h,e⟩) gm gd.1
    (by rw [eu]; exact signs u (IsUnit.of_mul_eq_one _ uv)) a b
  have sh := avoidLine (show h ∣ f from ⟨g,e.trans (mul_comm _ _)⟩) hm hd
    (by rw [ev]; exact signs v (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans uv))) a b
  have dg := Ideal.mem_span_singleton.mp (multiples rg sg)
  have dh := Ideal.mem_span_singleton.mp (multiples rh sh)
  apply noSquare hp
  rw [e,mul_coeff_one,eu,ev] at l
  nth_rw 1 [sq]
  nth_rw 3 [← l]
  exact dvd_add (mul_dvd_mul (dvd_mul_right _ _) dh) (mul_dvd_mul dg (dvd_mul_right _ _))

theorem primeSquare {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    Irreducible (trinomial p n) := by
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h|h
  · subst n; exact oneCase _ pos
  exact manyCase (Nat.prime_iff_prime_int.mp hp) pos h

end
end Arche.EisensteinElements
