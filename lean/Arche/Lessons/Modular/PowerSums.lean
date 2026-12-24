import Mathlib

namespace Arche.Lessons.Modular.PowerSums
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

lemma positiveExponent (K : Type*) [Field K] [Fintype K] : 0 < Fintype.card K - 1 :=
  Nat.sub_pos_of_lt Fintype.one_lt_card

/-- nt.modular.power-sum.proof -/
theorem powerSum (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    ∑ x : K, x ^ k = if 0 < k ∧ Fintype.card K - 1 ∣ k then -1 else 0 := by
  have hq : (Fintype.card K : K) = 0 := by rw [← nsmul_one, card_nsmul_eq_zero]
  by_cases hk : k = 0
  · simp [hk, hq]
  by_cases hd : Fintype.card K - 1 ∣ k
  · rw [ite_eq_left ⟨Nat.pos_of_ne_zero hk, hd⟩]
    have h : ∀ x : K, x ^ k = if x = 0 then 0 else 1 := by
      intro x
      split
      · subst x; exact zero_pow hk
      · rename_i hx
        obtain ⟨m, hm⟩ := hd
        rw [hm, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow]
    simp_rw [h, show ∀ x : K, (if x = 0 then (0 : K) else 1) = if x ≠ 0 then 1 else 0 by intro x; simp, ← sum_filter]
    rw [show univ.filter (fun x : K => x ≠ 0) = univ.erase 0 by ext; simp, sum_const, nsmul_one, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (show 1 ≤ Fintype.card K from Fintype.card_pos), hq]; simp
  rw [ite_eq_right (fun h => hd h.2)]
  let r := k % (Fintype.card K - 1)
  have hr : r ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have hc : ∃ c : K, c ≠ 0 ∧ c ^ k ≠ 1 := by
    by_contra! h
    let P := (Polynomial.X : Polynomial K) ^ r - Polynomial.C 1
    have hz : P = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
        (Units.val_injective (α := K))
      · intro x
        have hx := h x x.ne_zero
        rw [← Nat.mod_add_div k (Fintype.card K - 1), pow_add, pow_mul,
          FiniteField.pow_card_sub_one_eq_one _ x.ne_zero, one_pow, mul_one] at hx
        simp [P, r, hx]
      · rw [Fintype.card_units, show P.natDegree = r from Polynomial.natDegree_X_pow_sub_C _]
        exact Nat.mod_lt _ (positiveExponent K)
    exact hr (by rw [← show P.natDegree = r from Polynomial.natDegree_X_pow_sub_C _, hz]; simp)
  obtain ⟨c, hc, hne⟩ := hc
  have hs := Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun x => x ^ k)
  simp only [Equiv.mulLeft₀_apply, mul_pow, ← mul_sum] at hs
  exact (mul_eq_zero.mp (show (c ^ k - 1) * (∑ x : K, x ^ k) = 0 by
    rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr hne)

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]

def detector (f : ι → MvPolynomial σ F) :=
  ∏ i, (1 - f i ^ (Fintype.card F - 1))

omit [Fintype σ] [DecidableEq σ] in
lemma detect (f : ι → MvPolynomial σ F) (x : σ → F) :
    eval x (detector f) = if ∀ i, eval x (f i) = 0 then 1 else 0 := by
  simp only [detector, map_prod, map_sub, map_pow, map_one]
  split
  · rename_i h; simp [h, zero_pow (positiveExponent F).ne']
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by rw [FiniteField.pow_card_sub_one_eq_one _ hi, sub_self])

omit [DecidableEq σ] in
lemma bound (f : ι → MvPolynomial σ F)
    (h : ∑ i, (f i).totalDegree < Fintype.card σ) :
    (detector f).totalDegree < Fintype.card σ * (Fintype.card F - 1) := by
  apply lt_of_le_of_lt (totalDegree_finsetProd _ _)
  rw [mul_comm]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h (positiveExponent F))
  rw [mul_sum]
  exact sum_le_sum fun i _ => (totalDegree_sub _ _).trans (max_le
    (by simp) (totalDegree_pow _ _))

lemma smallMonomial (d : σ →₀ ℕ)
    (h : d.sum (fun _ n => n) < Fintype.card σ * (Fintype.card F - 1)) :
    ∑ x : σ → F, ∏ i ∈ d.support, x i ^ d i = 0 := by
  have hex : ∃ i, d i < Fintype.card F - 1 := by
    by_contra! hn
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact h.not_ge (by simpa using sum_le_sum (s := univ) (fun i _ => hn i))
  obtain ⟨i, hi⟩ := hex
  have e (x : σ → F) : ∏ j ∈ d.support, x j ^ d j = ∏ j, x j ^ d j :=
    Finsupp.prod_fintype d (fun j n => x j ^ n) (by simp)
  simp_rw [e]
  rw [← Fintype.prod_sum (κ := fun _ : σ => F) (fun j y => y ^ d j)]
  apply prod_eq_zero (mem_univ i)
  rw [powerSum, ite_eq_right (fun hh => hi.not_ge (Nat.le_of_dvd hh.1 hh.2))]

/-- nt.modular.warning-count.proof -/
theorem warningCount (p : ℕ) [CharP F p] (f : ι → MvPolynomial σ F)
    (h : ∑ i, (f i).totalDegree < Fintype.card σ) :
    p ∣ #{x : σ → F | ∀ i, eval x (f i) = 0} := by
  rw [← CharP.cast_eq_zero_iff F p]
  have hs : ∑ x : σ → F, eval x (detector f) = 0 := by
    simp_rw [eval_eq]
    rw [sum_comm]
    apply sum_eq_zero
    intro d hd
    rw [← mul_sum, smallMonomial d ((le_totalDegree hd).trans_lt (bound f h)), mul_zero]
  simpa only [detect, ← sum_filter, sum_const, nsmul_one] using hs

/-- nt.modular.chevalley-warning.proof-count-the-zeros -/
theorem chevalley (f : ι → MvPolynomial σ F)
    (h : ∑ i, (f i).totalDegree < Fintype.card σ)
    (hz : ∀ i, eval 0 (f i) = 0) : ∃ x : σ → F, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  have hd := warningCount (ringChar F) f h
  by_contra! hn
  have he : univ.filter (fun x : σ → F => ∀ i, eval x (f i) = 0) = ({0} : Finset (σ → F)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hx => Classical.byContradiction fun ne => let ⟨i, hi⟩ := hn x ne; hi (hx i),
      fun hx => by subst x; exact hz⟩
  rw [he, card_singleton] at hd
  exact CharP.ringChar_ne_one (Nat.dvd_one.mp hd)

lemma ternaryDegree {K : Type*} [Field K] (c : K) :
    (X 0 ^ 2 + X 1 ^ 2 - C c * X 2 ^ 2 : MvPolynomial (Fin 3) K).totalDegree = 2 := by
  apply le_antisymm
  · exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_add _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow])))
  apply le_trans _ (degreeOf_le_totalDegree _ 0)
  rw [sub_eq_add_neg, add_assoc, degreeOf_add_eq_of_degreeOf_lt, degreeOf_X_self_pow]
  rw [degreeOf_X_self_pow]
  apply lt_of_le_of_lt (degreeOf_add_le _ _ _)
  rw [degreeOf_neg, degreeOf_X_pow_of_ne _ (by decide)]
  apply max_lt (by decide)
  apply lt_of_le_of_lt (degreeOf_mul_le _ _ _)
  rw [degreeOf_C, degreeOf_X_pow_of_ne _ (by decide)]
  decide

/-- nt.modular.false-chevalley-equal-degrees.witness -/
theorem equalDegrees :
    let f : MvPolynomial Bool (ZMod 3) := X false ^ 2 + X true ^ 2
    f.totalDegree = Fintype.card Bool ∧ eval 0 f = 0 ∧
    (∀ x, eval x f = 0 → x = 0) ∧
    let g : MvPolynomial (Fin 3) (ZMod 3) := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
    g.totalDegree = 2 ∧ eval 0 g = 0 ∧
    ∃ x : Fin 3 → ZMod 3, x ≠ 0 ∧ eval x g = 0 ∧ ∀ i, x i = 1 := by
  intro f
  refine ⟨le_antisymm ((totalDegree_add _ _).trans (by simp))
    (le_trans ?_ (degreeOf_le_totalDegree f false)), by simp [f], ?_, ?_⟩
  · unfold f
    rw [degreeOf_add_eq_of_degreeOf_lt (i := false) (by
      rw [degreeOf_X_pow_of_ne _ (by decide), degreeOf_X_self_pow]; decide)]
    simp
  · intro x hx
    simp only [f, map_add, map_pow, eval_X] at hx
    have hh : ∀ a b : ZMod 3, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
    funext i
    cases i
    · exact (hh _ _ hx).1
    · exact (hh _ _ hx).2
  · intro g
    refine ⟨by simpa [g] using ternaryDegree (-1 : ZMod 3), by simp [g],
      fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_, fun _ => rfl⟩
    simp only [g, map_add, map_pow, eval_X]
    decide

/-- x.nt.modular.two-squares-mod-p.solution -/
theorem twoSquares (p : ℕ) [hp : Fact p.Prime] (c : ℤ) :
    ∃ x y : ℤ, x^2 + y^2 ≡ c [ZMOD (p : ℤ)] := by
  let f : MvPolynomial (Fin 3) (ZMod p) := X 0 ^ 2 + X 1 ^ 2 - C (c : ZMod p) * X 2 ^ 2
  have hd : f.totalDegree = 2 := ternaryDegree _
  obtain ⟨a, ha, he⟩ := chevalley (fun _ : Unit => f) (by simpa using Nat.lt_succ_of_le hd.le)
    (by simp [f])
  have eq := he ()
  simp only [f, map_sub, map_add, map_pow, map_mul, eval_X, eval_C, sub_eq_zero] at eq
  have sol : ∃ x y : ZMod p, x^2 + y^2 = c := by
    by_cases hw : a 2 ≠ 0
    · refine ⟨a 0/a 2, a 1/a 2, ?_⟩
      rw [div_pow, div_pow, ← add_div, eq, mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
    replace hw := not_ne_iff.mp hw
    · by_cases hp2 : p = 2
      · subst p
        exact ⟨c, 0, by simp⟩
      simp only [hw, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
      have hv : a 1 ≠ 0 := by
        intro h
        have hu : a 0 = 0 := by simpa [h] using eq
        apply ha
        funext i
        fin_cases i <;> assumption
      have ht : (a 0 / a 1)^2 = -1 := by
        rw [div_pow, div_eq_iff (pow_ne_zero _ hv), neg_one_mul]
        exact eq_neg_of_add_eq_zero_left eq
      have h2 : (2 : ZMod p) ≠ 0 := by
        have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
        simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 from fun e =>
          hlt.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp e)))
      refine ⟨(c+1)/2, (a 0/a 1)*((c-1)/2), ?_⟩
      rw [mul_pow, ht]
      field_simp
      ring
  obtain ⟨x,y,hxy⟩ := sol
  exact ⟨x.val, y.val, (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; simpa using hxy)⟩

end
end Arche.Lessons.Modular.PowerSums
