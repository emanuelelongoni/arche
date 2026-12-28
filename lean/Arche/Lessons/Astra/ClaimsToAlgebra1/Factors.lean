import Mathlib

namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Factors
open PowerSeries
noncomputable section

def good (a : PowerSeries ℂ) := Summable fun n => ‖coeff n a‖
def echo (c : ℂ) := 1 - C c * X
def undo (c : ℂ) := PowerSeries.mk (fun n => c^n)

lemma cancel (c : ℂ) : undo c * echo c = 1 := by
  unfold echo
  rw [mul_sub,mul_one,← mul_assoc]
  ext n
  cases n with
  | zero => simp [undo]
  | succ n => simp [coeff_succ_mul_X,coeff_mul_C,undo,pow_succ,coeff_one]

lemma mult {a b : PowerSeries ℂ} (ha : good a) (hb : good b) : good (a*b) := by
  unfold good at *
  simp_rw [coeff_mul]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => coeff n a) (g := fun n => coeff n b) ha hb

lemma prod {d : ℕ} (a : Fin d → PowerSeries ℂ) (s : Finset (Fin d))
    (h : ∀ i ∈ s, good (a i)) : good (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact summable_of_ne_finset_zero (s := {0}) fun i hi => by simp_all [coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mult (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma finiteEcho (c : ℂ) : good (echo c) := by
  refine summable_of_ne_finset_zero (s := {0,1}) fun i hi => ?_
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp [echo,coeff_one,coeff_C_mul,coeff_X,hi.1,hi.2]

theorem certificate {d : ℕ} (c : Fin d → ℂ) (h : PowerSeries ℂ)
    (hh : h * (∏ i, (1 - C (c i) * X)) = 1) :
    (Summable fun n => ‖coeff n h‖) ↔ ∀ i, ‖c i‖ < 1 := by
  change good h ↔ _
  change h * (∏ i, echo (c i)) = 1 at hh
  constructor
  · intro hg i
    let a := ∏ j ∈ Finset.univ.erase i, echo (c j)
    have he : h * a = undo (c i) := by
      have hp : h * a * echo (c i) = 1 := by
        rw [mul_assoc,show a * echo (c i) = ∏ j, echo (c j) from
          Finset.prod_erase_mul _ _ (Finset.mem_univ i),hh]
      calc
        _ = h * a * (undo (c i) * echo (c i)) := by rw [cancel,mul_one]
        _ = undo (c i) * (h*a*echo (c i)) := by ring
        _ = _ := by rw [hp,mul_one]
    have hu := mult hg (show good a from prod _ _ fun j _ => finiteEcho (c j))
    rw [he] at hu
    simp only [good,undo,coeff_mk,norm_pow] at hu
    by_contra! hn
    obtain ⟨n,hne⟩ := (hu.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
    exact hne.not_ge (one_le_pow₀ hn)
  · intro hc
    have ht : (∏ i, undo (c i)) * (∏ i, echo (c i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp [cancel]
    have he : h = ∏ i, undo (c i) := by
      calc
        h = h * ((∏ i, undo (c i)) * (∏ i, echo (c i))) := by rw [ht,mul_one]
        _ = (∏ i, undo (c i)) * (h * (∏ i, echo (c i))) := by ring
        _ = _ := by rw [hh,mul_one]
    rw [he]
    apply prod
    intro i _
    simp only [good,undo,coeff_mk,norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) (hc i)

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Factors
