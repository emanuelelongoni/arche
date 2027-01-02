import Mathlib

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerFormal

open PowerSeries Finset
noncomputable section
abbrev S := PowerSeries ℂ

def D (a : S) : S := X * derivative a
def E (r : ℂ) (a : S) := D a + C r * a
def L (b c : S) (r : ℂ) (a : S) := E (r-1) (E r a) + E r a * b + a * c
def extra (b : S) (r : ℂ) (a : S) := 2 * E r a + (b-1)*a
def ind (b c : S) (r : ℂ) := r*(r-1) + constantCoeff b*r + constantCoeff c

lemma coeffD (n : ℕ) (a : S) : coeff n (D a) = n * coeff n a := by
  cases n with
  | zero => rw [D, coeff_zero_X_mul]; simp
  | succ n => rw [D, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma coeffE (n : ℕ) (r : ℂ) (a : S) : coeff n (E r a) = (r+n) * coeff n a := by
  rw [E, map_add, coeffD, coeff_C_mul]; ring

def entry (b c : S) (r : ℂ) (n k : ℕ) :=
  (r+k) * coeff (n-k) b + coeff (n-k) c

lemma coeffL (b c : S) (r : ℂ) (a : S) (n : ℕ) :
    coeff n (L b c r a) = ind b c (r+n) * coeff n a +
      ∑ k ∈ range n, entry b c r n k * coeff k a := by
  simp only [L,map_add,coeffE,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,ind]
  have h : (∑ k ∈ range n, entry b c r n k * coeff k a) =
      (∑ k ∈ range n, (r+k)*coeff k a * coeff (n-k) b) +
      ∑ k ∈ range n, coeff k a * coeff (n-k) c := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intros; unfold entry; ring
  rw [h]; ring

def recCoeff (b c : S) (r : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else
    -(∑ k ∈ (range n).attach, entry b c r n k * recCoeff b c r k.val) / ind b c (r+n)
termination_by n
decreasing_by exact mem_range.mp k.property

lemma regular (b c : S) (r : ℂ) (root : ind b c r = 0)
    (safe : ∀ n : ℕ, n ≠ 0 → ind b c (r+n) ≠ 0) :
    ∃! a : S, constantCoeff a = 1 ∧ L b c r a = 0 := by
  let a := PowerSeries.mk (recCoeff b c r)
  have a0 : constantCoeff a = 1 := by rw [show a = _ from rfl, constantCoeff_mk, recCoeff, ite_eq_left rfl]
  have eq : L b c r a = 0 := by
    ext n
    rw [coeffL,map_zero]
    by_cases hn : n = 0
    · simp [hn,root]
    have step := recCoeff.eq_1 b c r n
    rw [ite_eq_right hn, sum_attach (range n) (fun k => entry b c r n k * recCoeff b c r k)] at step
    simp only [a, coeff_mk]
    rw [step, mul_div_cancel₀ _ (safe n hn), neg_add_cancel]
  refine ⟨a,⟨a0,eq⟩,?_⟩
  rintro t ⟨t0,te⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,t0,a0]
    have e := congrArg (coeff n) (te.trans eq.symm)
    rw [coeffL,coeffL] at e
    have ss := sum_congr (s₁ := range n) rfl
      (fun k hk => congrArg (entry b c r n k * ·) (ih k (mem_range.mp hk)))
    rw [ss] at e
    exact mul_left_cancel₀ (safe n hn) (add_right_cancel e)

lemma Dmul (a b : S) : D (a*b) = D a * b + a * D b := by
  simp only [D,Derivation.leibniz,smul_eq_mul]; ring
lemma Dadd (a b : S) : D (a+b) = D a + D b := by simp [D,mul_add]
lemma Dsub (a b : S) : D (a-b) = D a - D b := by simp [D,mul_sub]
lemma DC (k : ℂ) : D (C k) = 0 := by simp [D]

/-- Formal integration after removing the logarithmic term. At n=m, division
by zero in the field sets the coefficient to zero. -/
def primitive (m : ℕ) (b : S) := PowerSeries.mk fun n => coeff n b / ((n:ℂ)-m)

lemma integrate (m : ℕ) (b : S) :
    D (primitive m b) - C (m:ℂ)*primitive m b = b - C (coeff m b)*X^m := by
  ext n
  rw [map_sub,map_sub,coeffD,coeff_C_mul,coeff_C_mul_X_pow,← sub_mul,primitive,coeff_mk]
  by_cases h : n = m
  · simp [h]
  rw [ite_eq_right h,sub_zero,mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast h))]

lemma integratingFactor (b : S) : ∃ e : S, constantCoeff e = 1 ∧
    D e = (C (constantCoeff b) - b) * e := by
  let g := -primitive 0 b
  have g0 : constantCoeff g = 0 := by simp [g,primitive]
  have dg : D g = C (constantCoeff b) - b := by
    have e := integrate 0 b
    simp only [Nat.cast_zero,map_zero,zero_mul,sub_zero,pow_zero,mul_one,
      coeff_zero_eq_constantCoeff_apply] at e
    rw [show D g = -D (primitive 0 b) by simp [g,D],e,neg_sub]
  refine ⟨(PowerSeries.exp ℂ).subst g,?_,?_⟩
  · have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (a := g) g0 (PowerSeries.exp ℂ)
    rw [constantCoeff_eq]; simpa [constantCoeff_exp] using h
  · rw [D,derivative_subst (HasSubst.of_constantCoeff_zero' g0),derivative_exp,← dg,D]
    ring

def wr (r t : ℂ) (a d k : S) := a * (E t d + k*a) - E r a * d

lemma reduction (b c a : S) (r t : ℂ) (m : ℕ)
    (ha : constantCoeff a = 1) (la : L b c r a = 0)
    (diff : r - t = m) (sum : r + t = 1 - constantCoeff b) :
    ∃ (K : ℂ) (d : S), L b c t d + C K * X^m * extra b r a = 0 ∧
      constantCoeff (wr r t a d (C K * X^m)) = 1 ∧ (m = 0 → K = 1) ∧
      (m ≠ 0 → constantCoeff d = -1/(m:ℂ)) := by
  obtain ⟨e,e0,de⟩ := integratingFactor b
  let h := (a*a)⁻¹ * e
  have a_ne : a ≠ 0 := fun h => by simp [h] at ha
  have he : a*a*h = e := by
    rw [show h = _ from rfl,← mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [ha]),one_mul]
  have h0 : constantCoeff h = 1 := by simpa [← he,ha] using e0
  have a1 : C (constantCoeff b) = (1:S) - C r - C t := by
    rw [show constantCoeff b = 1 - r - t by linear_combination sum,map_sub,map_sub,map_one]
  have cm : C (m : ℂ) = (C r:S) - C t := by rw [← diff,map_sub]
  have dh : a * (D h - C (m:ℂ)*h) + extra b r a * h = 0 := by
    rw [← he,Dmul,Dmul,a1] at de
    apply mul_left_cancel₀ a_ne
    rw [mul_zero,cm,extra,E]
    linear_combination de
  let v := primitive m h
  let k := C (coeff m h) * (X:S)^m
  have dv : D v = h - k + C (m:ℂ)*v := sub_eq_iff_eq_add.mp (integrate m h)
  have dk : D k = C (m:ℂ)*k := by
    ext n
    rw [coeffD,coeff_C_mul n k,show k = _ from rfl,coeff_C_mul_X_pow]
    split <;> rename_i e <;> simp [e]
  refine ⟨coeff m h,a*v,?_,?_,?_,?_⟩
  · change L b c t (a*v) + k * extra b r a = 0
    simp only [L,E,extra,Dadd,Dmul,DC,dv,Dsub,dk,cm,map_sub,map_one] at la dh ⊢
    linear_combination v * la + dh
  · change constantCoeff (wr r t a (a*v) k) = 1
    have w : wr r t a (a*v) k = e := by
      rw [wr,E,E,Dmul,dv,cm,← he]; ring
    rw [w,e0]
  · rintro rfl; rwa [coeff_zero_eq_constantCoeff_apply]
  · intro hn
    simp [v,primitive,ha,coeff_zero_eq_constantCoeff_apply,h0,neg_div]

structure Roots (b c : S) (r t : ℂ) : Prop where
  ordered : t.re ≤ r.re
  factors : ∀ z, ind b c z = (z-r)*(z-t)

lemma Roots.sum {b c : S} {r t : ℂ} (u : Roots b c r t) :
    r+t = 1-constantCoeff b := by
  have a := u.factors 0
  have e := u.factors 1
  unfold ind at a e
  linear_combination e - a

lemma Roots.first {b c : S} {r t : ℂ} (u : Roots b c r t) :
    ∃! a : S, constantCoeff a = 1 ∧ L b c r a = 0 := by
  apply regular b c r (by simp [u.factors])
  intro n hn
  rw [u.factors]
  apply mul_ne_zero
  · simp [hn]
  intro e
  have p := congrArg Complex.re e
  have h : (0:ℝ) < n := by positivity
  simp at p
  linarith [u.ordered]

lemma Roots.second {b c : S} {r t : ℂ} (u : Roots b c r t)
    (ne : ¬ ∃ m : ℕ, r - t = m) :
    ∃! a : S, constantCoeff a = 1 ∧ L b c t a = 0 := by
  apply regular b c t (by simp [u.factors])
  intro n hn
  rw [u.factors]
  exact mul_ne_zero (fun e => ne ⟨n,by linear_combination -e⟩) (by simp [hn])

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerFormal
