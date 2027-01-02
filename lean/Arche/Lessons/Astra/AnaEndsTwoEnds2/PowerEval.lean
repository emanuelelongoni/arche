import Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerRadius

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerEval
open PowerFormal PowerRadius PowerSeries Set Filter
noncomputable section

variable {a b c d : S} {r t : ℂ} {R x : ℝ}

def ev (a : S) (x : ℝ) : ℂ := ∑' n, term a x n

lemma inside (hx : x ∈ Ioo 0 R) : ‖(x:ℂ)‖ < R := by
  simpa [Real.norm_of_nonneg hx.1.le] using hx.2

lemma evAdd (ha : Good R a) (hb : Good R b) (hx : x ∈ Ioo 0 R) :
    ev (a+b) x = ev a x + ev b x := by
  unfold ev
  rw [← (ha.abs (inside hx)).of_norm.tsum_add (hb.abs (inside hx)).of_norm]
  exact tsum_congr fun n => by simp [term,add_mul]

lemma evSub (ha : Good R a) (hb : Good R b) (hx : x ∈ Ioo 0 R) :
    ev (a-b) x = ev a x - ev b x := by
  unfold ev
  rw [← (ha.abs (inside hx)).of_norm.tsum_sub (hb.abs (inside hx)).of_norm]
  exact tsum_congr fun n => by simp [term,sub_mul]

lemma evMul (ha : Good R a) (hb : Good R b) (hx : x ∈ Ioo 0 R) :
    ev (a*b) x = ev a x * ev b x := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (ha.abs (inside hx)) (hb.abs (inside hx))]
  exact tsum_congr (convolution a b x)

lemma evCM (k : ℂ) (m : ℕ) (x : ℝ) : ev (C k*X^m) x = k*(x:ℂ)^m := by
  rw [ev,tsum_eq_single m]
  · simp [term]
  · intro n hn; simp [term,hn]

lemma evC (k : ℂ) (x : ℝ) : ev (C k) x = k := by simpa using evCM k 0 x

@[simp] lemma evZero (x : ℝ) : ev 0 x = 0 := by simp [ev,term]

@[simp] lemma ev0 (a : S) : ev a 0 = constantCoeff a := by
  rw [ev,tsum_eq_single 0]
  · simp [term]
  · intro n hn; simp [term,zero_pow hn]

lemma cont (ha : Good R a) (hR : 0 < R) : ContinuousAt (ev a) 0 := by
  obtain ⟨ρ,hρ,lt⟩ := exists_between hR
  have u : ContinuousOn (ev a) (Ioo (-ρ) ρ) := by
    refine continuousOn_tsum (f := fun n y => term a (y:ℝ) n)
      (fun i => by unfold term; fun_prop) (ha _ hρ.le lt) ?_
    intro n y hy
    simp only [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,wt]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y)
      (abs_lt.mpr hy).le n) (norm_nonneg _)
  exact u.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hρ,hρ⟩)

lemma evD (ha : Good R a) (hx : x ∈ Ioo 0 R) :
    HasDerivAt (ev a) (ev (D a) x / x) x := by
  obtain ⟨ρ,lt,hρ⟩ := exists_between hx.2
  have lo := half_pos hx.1
  have mem : x ∈ Ioo (x/2) ρ := ⟨half_lt_self hx.1,lt⟩
  rw [ev, ←tsum_div_const]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => term a (y:ℝ) n)
    (g' := fun n y => term (D a) (y:ℝ) n / y)
    ((ha.euler ρ (hx.1.trans lt).le hρ).div_const (x/2))
    isOpen_Ioo isPreconnected_Ioo ?_ ?_ mem (ha.abs (inside hx)).of_norm mem
  · intro n y hy
    have yn : (y:ℂ) ≠ 0 := by exact_mod_cast (lo.trans hy.1).ne'
    convert (((hasDerivAt_id' y).ofReal_comp.pow n).const_mul (coeff n a)) using 1
    · rfl
    simp only [term,coeffD,Complex.ofReal_one]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ]; simp; field_simp
  · intro n y hy
    simp only [norm_div,term,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (lo.trans hy.1).le,wt]
    have := lo.trans hy.1
    have := hx.1.trans lt
    gcongr
    · exact hy.2.le
    · exact hy.1.le

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerEval
