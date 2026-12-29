import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Shared

open Set MeasureTheory Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Shared

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Moments

private def mon (i : ℕ) (x : ℝ) := (2*x-1)^i

private lemma moment (i : ℕ) :
    (∫ x in Icc (0:ℝ) 1, mon i x) = (mm i : ℝ) := by
  unfold mon
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_sub (fun x => x^i) (by norm_num : (2:ℝ) ≠ 0) 1,
    integral_pow,mm]
  split
  next h =>
    have he : Even i := Nat.even_iff.mpr h
    norm_num [pow_succ,he.neg_one_pow]
    ring
  next h =>
    have ho : Odd i := Nat.odd_iff.mpr (by omega)
    norm_num [pow_succ,ho.neg_one_pow]

private def Calc (f : ℝ × ℝ → ℝ) (c : ℚ) :=
  Integrable f μ ∧ (∫ z, f z ∂μ) = (c : ℝ)

private lemma Calc.plus {f g : ℝ × ℝ → ℝ} {a b : ℚ} (h : Calc f a) (k : Calc g b) :
    Calc (fun z => f z + g z) (a+b) := by
  exact ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2,Rat.cast_add]⟩

private lemma zero : Calc (fun _ => 0) 0 := by simp [Calc]

private def term (t : Term) (z : ℝ × ℝ) : ℝ :=
  (t.1:ℝ)*(2*z.1-1)^t.2.1*(2*z.2-1)^t.2.2

private def value (t u : Term) : ℚ :=
  t.1*u.1*mm (t.2.1+u.2.1)*mm (t.2.2+u.2.2)

private lemma pair (t u : Term) : Calc (fun z => term t z * term u z) (value t u) := by
  let i := t.2.1+u.2.1
  let j := t.2.2+u.2.2
  have im (k) : Integrable (mon k) (volume.restrict (Icc (0:ℝ) 1)) :=
    (show Continuous (mon k) by unfold mon; fun_prop).integrableOn_Icc
  have eq : (fun z => term t z * term u z) =
      fun z : ℝ × ℝ => ((t.1:ℝ)*u.1) * (mon i z.1 * mon j z.2) := by
    funext z
    unfold term mon i j
    rw [pow_add,pow_add]
    ring
  rw [eq]
  refine ⟨((im i).mul_prod (im j)).const_mul _,?_⟩
  rw [integral_const_mul,μ,integral_prod_mul (mon i) (mon j),moment,moment]
  unfold value i j
  push_cast
  ring

private lemma row (t : Term) (q : Poly) :
    Calc (fun z => term t z * ev q z) (q.map (value t)).sum := by
  induction q with
  | nil => simpa [ev] using zero
  | cons u q ih =>
    simpa only [ev,term,List.map_cons,List.sum_cons,mul_add] using (pair t u).plus ih

private lemma compute (p q : Poly) :
    Calc (fun z => ev p z * ev q z) (dot p q) := by
  induction p with
  | nil => simpa [ev,dot] using zero
  | cons t p ih =>
    simpa only [ev,term,dot,List.map_cons,List.sum_cons,add_mul] using! (row t q).plus ih

lemma integral (p q : Poly) : (∫ z, ev p z * ev q z ∂μ) = (dot p q : ℝ) :=
  (compute p q).2

lemma integrable (p q : Poly) : Integrable (fun z => ev p z * ev q z) μ :=
  (compute p q).1

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Moments
