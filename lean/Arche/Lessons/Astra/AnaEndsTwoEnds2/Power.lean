import Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerSolutions

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Power
open PowerFormal PowerRadius PowerSeries PowerEval PowerSolutions Set Filter
noncomputable section

variable {a b c d : S} {r t : ℂ} {R : ℝ}

theorem full (hR : 0 < R) (hb : Conv R b) (hc : Conv R c) (h : Roots b c r t) :
    ∃ a : S, constantCoeff a = 1 ∧ Conv R a ∧ Solves b c R (sol r a) ∧
      ((¬ ∃ m : ℤ, r-t = m) → ∃ d : S, constantCoeff d = 1 ∧ Conv R d ∧
        Solves b c R (sol t d) ∧ Independent R (sol r a) (sol t d)) ∧
      ((∃ m : ℤ, r-t = m) → ∃ (K : ℂ) (d : S), Conv R d ∧
        Solves b c R (second K r t a d) ∧ Independent R (sol r a) (second K r t a d) ∧
        (r = t → K ≠ 0)) := by
  have gb := hb.good
  have gc := hc.good
  obtain ⟨a,⟨a0,la⟩,_⟩ := h.first
  have ga : Good R a := radius h.factors gb gc (zeroGood R)
    (.of_forall fun n => by rw [la])
  have rev : ∀ z, ind b c z = (z-t)*(z-r) := fun z => (h.factors z).trans (mul_comm ..)
  refine ⟨a,a0,ga.conv,solves ga gb gc la,?_,?_⟩
  · intro nonint
    have ne : r ≠ t := fun eq => nonint ⟨0,by simp [eq]⟩
    obtain ⟨d,⟨d0,ld⟩,_⟩ := h.second (by
      rintro ⟨m,hm⟩
      exact nonint ⟨m,by simpa using hm⟩)
    have gd : Good R d := radius rev gb gc (zeroGood R) (.of_forall fun n => by rw [ld])
    exact ⟨d,d0,gd.conv,solves gd gb gc ld,plain_independent hR ga gd a0 d0 ne⟩
  · rintro ⟨q,hq⟩
    have pos : 0 ≤ q := by
      have z := congrArg Complex.re hq
      rw [Complex.sub_re,Complex.intCast_re] at z
      exact_mod_cast (show 0 ≤ (q:ℝ) from z ▸ sub_nonneg.mpr h.ordered)
    let m := q.toNat
    have hm : r - t = m := by rw [hq]; exact_mod_cast (Int.toNat_of_nonneg pos).symm
    obtain ⟨K,d,ld,w,rep,_⟩ := reduction b c a r t m a0 la hm h.sum
    have gk := monoGood R K m
    have gd : Good R d := radius rev gb gc (gk.mul (ga.extra gb r)).neg
      (.of_forall fun n => by rw [eq_neg_of_add_eq_zero_left ld])
    have rel : ∀ x ∈ Ioo 0 R, K * power r x = power t x * ev (C K * X^m) x := by
      intro x hx
      rw [evCM,powerShift hm hx.1]; ring
    refine ⟨K,d,gd.conv,second_solves ga gd gb gc gk la ld rel,
      independent hR ga gd gk (by rw [w]; exact one_ne_zero) rel,?_⟩
    intro eq
    rw [eq,sub_self] at hm
    rw [rep (by exact_mod_cast hm.symm)]
    exact one_ne_zero

/-- The even Taylor coefficients of sin(x)/x (j = 1) and cos(x) (j = 0). -/
def trig (j : ℕ) : S := PowerSeries.mk fun n =>
  if n % 2 = 0 then (-1:ℂ)^(n/2) / ((n+j).factorial:ℂ) else 0

lemma even_term (j n : ℕ) (z : ℂ) : term (trig j) z (2*n) =
    (-1:ℂ)^n*z^(2*n) / ((2*n+j).factorial:ℂ) := by
  simp [term,trig,div_mul_eq_mul_div]

lemma trig_sum (j : ℕ) (z y : ℂ)
    (h : HasSum (fun n : ℕ => (-1:ℂ)^n*z^(2*n) / ((2*n+j).factorial:ℂ)) y) :
    HasSum (term (trig j) z) y := by
  have e : HasSum (fun n => term (trig j) z (2*n)) y := by simpa only [even_term] using h
  have o : HasSum (fun n => term (trig j) z (2*n+1)) 0 := by
    simp [term,trig,Nat.add_mod]
  simpa using (HasSum.even_add_odd (f := term (trig j) z) e o)

lemma sumCos (z : ℂ) : HasSum (term (trig 0) z) (Complex.cos z) :=
  trig_sum 0 _ _ (Complex.hasSum_cos z)

lemma sumSin (z : ℂ) (hz : z ≠ 0) : HasSum (term (trig 1) z) (Complex.sin z / z) := by
  apply trig_sum
  refine ((Complex.hasSum_sin z).div_const z).congr_fun ?_
  intro n
  rw [pow_succ]; field_simp

lemma trig_L (j : ℕ) (hj : j = 0 ∨ j = 1) :
    L (C 2) (X^2) (j-1) (trig j) = 0 := by
  ext n
  rw [L,map_add,map_add,coeff_mul_C,coeffE,coeffE,map_zero]
  match n with
  | 0 | 1 => rcases hj with rfl|rfl <;> norm_num [trig,coeff_mul_X_pow']
  | n + 2 =>
    rw [coeff_mul_X_pow,trig,coeff_mk,coeff_mk,
      show (n+2)%2 = n%2 by omega,show (n+2)/2 = n/2+1 by omega,
      show n+2+j = n+j+2 by omega]
    split
    · rw [pow_succ,Nat.factorial_succ,Nat.factorial_succ (n+j)]
      have p : (n:ℂ)+j+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+j)
      have q : (n:ℂ)+j+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+j+1)
      push_cast
      field_simp
      rcases hj with rfl|rfl <;> norm_num <;> ring
    · ring


def WithoutLog (R : ℝ) : Prop :=
  Conv R (C 2) ∧ Conv R (X^2) ∧ Roots (C 2) (X^2) 0 (-1) ∧
  constantCoeff (trig 1) = 1 ∧ constantCoeff (trig 0) = 1 ∧
  Conv R (trig 1) ∧ Conv R (trig 0) ∧
  Solves (C 2) (X^2) R (sol 0 (trig 1)) ∧ Solves (C 2) (X^2) R (sol (-1) (trig 0)) ∧
  Independent R (sol 0 (trig 1)) (sol (-1) (trig 0)) ∧
  ∀ x ∈ Ioo 0 R, ev (C 2) x = 2 ∧ ev (X^2) x = (x:ℂ)^2 ∧
    sol 0 (trig 1) x = Complex.sin x / x ∧ sol (-1) (trig 0) x = Complex.cos x / x

lemma example_pair (hR : 0 < R) : WithoutLog R := by
  have root : Roots (C 2) (X^2) 0 (-1) := by
    constructor
    · norm_num
    · intro z; simp [ind]; ring
  have gb := constGood R 2
  have gc : Good R (X^2) := by simpa using monoGood R 1 2
  have la : L (C 2) (X^2) 0 (trig 1) = 0 := by simpa using trig_L 1 (.inr rfl)
  have ld : L (C 2) (X^2) (-1) (trig 0) = 0 := by simpa using trig_L 0 (.inl rfl)
  have ga := radius (a := trig 1) root.factors gb gc (zeroGood R) (.of_forall fun n => by rw [la])
  have gd := radius (a := trig 0) (r := -1) (t := 0)
    (fun z => (root.factors z).trans (mul_comm ..)) gb gc (zeroGood R)
    (.of_forall fun n => by rw [ld])
  have a0 : constantCoeff (trig 1) = 1 := by norm_num [trig]
  have d0 : constantCoeff (trig 0) = 1 := by norm_num [trig]
  refine ⟨gb.conv,gc.conv,root,a0,d0,ga.conv,gd.conv,solves ga gb gc la,solves gd gb gc ld,
    plain_independent hR ga gd a0 d0 (by norm_num),?_⟩
  intro x hx
  have px : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have ep : power (-1) x = (x:ℂ)⁻¹ := by
    rw [power,neg_one_mul,Complex.exp_neg,←Complex.ofReal_exp,Real.exp_log hx.1]
  refine ⟨evC 2 x,by simpa using evCM 1 2 x,?_,?_⟩
  · rw [sol,ev,(sumSin x px).tsum_eq]; simp [power]
  · rw [sol,ep,ev,(sumCos x).tsum_eq]; ring

theorem certificate (hR : 0 < R) :
    WithoutLog R ∧
    ∀ {b c : S} {r t : ℂ}, Conv R b → Conv R c → Roots b c r t →
    ∃ a : S, constantCoeff a = 1 ∧ Conv R a ∧ Solves b c R (sol r a) ∧
      ((¬ ∃ m : ℤ, r-t = m) → ∃ d : S, constantCoeff d = 1 ∧ Conv R d ∧
        Solves b c R (sol t d) ∧ Independent R (sol r a) (sol t d)) ∧
      ((∃ m : ℤ, r-t = m) → ∃ (K : ℂ) (d : S), Conv R d ∧
        Solves b c R (second K r t a d) ∧ Independent R (sol r a) (second K r t a d) ∧
        (r = t → K ≠ 0)) :=
  ⟨example_pair hR,fun hb hc h => full hR hb hc h⟩

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Power
