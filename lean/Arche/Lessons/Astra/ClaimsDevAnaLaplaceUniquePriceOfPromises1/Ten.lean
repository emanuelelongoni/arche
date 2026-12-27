import Mathlib

open Real MeasureTheory Set Matrix
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Ten

def stream (c : Fin 11 → ℝ) (t : ℝ) := ∑ j, c j * exp (-(j.val : ℝ) * t)

private lemma nonzero {c : Fin 11 → ℝ} (hc : c ≠ 0) : ∃ t > 0, stream c t ≠ 0 := by
  by_contra! h
  let a := fun j : Fin 11 => exp (-(j.val + 1 : ℝ))
  have ha : Function.Injective a := by
    intro i j e
    have eq := Real.exp_injective e
    have : (i.val : ℝ) = j.val := by linarith
    exact Fin.ext (by exact_mod_cast this)
  apply hc
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ha
  intro j
  rw [← h (j.val + 1 : ℝ) (by positivity)]
  unfold stream
  apply Finset.sum_congr rfl
  intro i _
  unfold a
  rw [← Real.exp_natCast_mul, mul_comm (c i)]
  ring_nf

private lemma price (c : Fin 11 → ℝ) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t => exp (-p*t) * stream c t) (Ioi 0) ∧
    (∫ t in Ioi 0, exp (-p*t) * stream c t) = ∑ j, (1 / (p + j.val)) * c j := by
  let g := fun (j : Fin 11) (t : ℝ) => c j * exp (-(p + j.val) * t)
  have hg (j : Fin 11) : IntegrableOn (g j) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < p + j.val)) 0).const_mul _
  have eq : (fun t => exp (-p*t) * stream c t) = fun t => ∑ j, g j t := by
    funext t
    unfold stream
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_comm]

theorem certificate (p : Fin 10 → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ c : Fin 11 → ℝ, c ≠ 0 ∧ (∃ t > 0, stream c t ≠ 0) ∧
    ∀ i, IntegrableOn (fun t => exp (-p i*t) * stream c t) (Ioi 0) ∧
      (∫ t in Ioi 0, exp (-p i*t) * stream c t) = 0 := by
  let A : Matrix (Fin 10) (Fin 11) ℝ := Matrix.of fun i j => 1 / (p i + j.val)
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hn⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hn, nonzero hn, fun i => ⟨(price c (hp i)).1, (price c (hp i)).2.trans ?_⟩⟩
  exact congrFun (LinearMap.mem_ker.mp hc) i

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Ten
