import Arche.Lessons.Astra.AnaStepsComputation1.Forcing
import Arche.Lessons.Astra.AnaStepsComputation1.Growth
import Arche.Lessons.Astra.AnaStepsComputation1.Defect
import Arche.Lessons.Astra.AnaStepsComputation1.Necessity
namespace Arche.Lessons.Astra.AnaStepsComputation1.Dahlquist
open Shared Forcing Recursion Finset Filter
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma propagate {m N : ℕ} (hm : 0 < m) (a : ℕ → ℝ) (ha : a m = 1)
    {K h T D δ : ℝ} (hK : 0 < K) (ctrl : Control m a K)
    (hh : 0 < h) (ht : 0 < T) (mesh : N*h = T) (hd : 0 ≤ D) (he : 0 < δ)
    (x : ℕ → V) (init : ∀ j < m, ‖x j‖ ≤ δ)
    (recurr : ∀ i : ℕ, i + m ≤ N → ∀ R : ℝ, (∀ j < m, ‖x (i+j)‖ ≤ R) →
        ‖lhs m a x i‖ ≤ h*δ + h*D*R)
    (k : ℕ) (hk : k ≤ N) :
    ‖x k‖ ≤ K * (δ + T*δ) * Real.exp (K * D * T) := by
  let c := K*h*D
  let A := K*(δ + T*δ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 ≤ A := by unfold A; positivity
  have step (r : ℕ) (hr : r ≤ N) : ‖x r‖ ≤ A*(c+1)^r := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      let n := r+1-m
      have nr : n ≤ r := by unfold n;omega
      have small (i : ℕ) (hi : i ∈ range n) : i + m ≤ r := by
        have := mem_range.mp hi
        unfold n at this
        omega
      have sum : (∑ i ∈ range n, ‖lhs m a x i‖) ≤
          ∑ i ∈ range r, (h*δ + h*D*(A*(c+1)^i)) := by
        apply sum_le_sum_of_injOn (fun i : ℕ => i+(m-1))
        · intro i _ j _ eq
          exact Nat.add_right_cancel eq
        · intro j hj
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
          have := small i hi
          exact mem_range.mpr (by omega)
        · intro i hi
          have si := small i hi
          apply recurr i (si.trans hr)
          intro j hj
          exact (ih (i+j) (by omega) (by omega)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ c+1)
              (by omega : i+j ≤ i+(m-1))) hp)
        · intro i _ _
          positivity
      have timeBound : (r:ℝ)*(h*δ) ≤ T*δ := by
        rw [← mul_assoc,←mesh]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hh.le) he.le
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum] at sum
      refine (forced hm ha hK.le ctrl x δ he.le init n r (by unfold n;omega)).trans ?_
      calc
        _ ≤ K*(δ+(T*δ + h*D*(A* ∑ i ∈ range r, (c+1)^i))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum.trans (add_le_add timeBound le_rfl))) hK.le
        _ = A * ((∑ i ∈ range r, (c+1)^i)*c + 1) := by unfold A c; ring
        _ = _ := by rw [geom_sum_mul_add]
  refine (step k hk).trans (mul_le_mul_of_nonneg_left ?_ hp)
  calc
    (c+1)^k ≤ (Real.exp c)^k := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp (k*c) := (Real.exp_natCast_mul k c).symm
    _ ≤ Real.exp (K*D*T) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (N:ℝ)*c := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hc
        _ = _ := by rw [← mesh]; unfold c;ring

theorem certificate {m : ℕ} (hm : 0 < m) (a b : ℕ → ℝ) (ha : a m = 1) :
    converges m a b ↔ consistent m a b ∧ Root (rho m (fun j => (a j : ℂ))) := by
  constructor
  · intro hc
    obtain ⟨hs,h⟩ := Necessity.necessary hm a b ha hc
    exact ⟨h,(real_iff hm a ha).mp hs⟩
  rintro ⟨hc,root⟩
  obtain ⟨K,hK,ctrl⟩ := real_bound hm a ha root
  have kp : 0 < K := by linarith
  intro E _ _ _ T ht f y z hf lip hy calcZ start ε he
  obtain ⟨L,hl,lip⟩ := lip
  let D := L * ∑ j ∈ range m, |b j|
  have hd : 0 ≤ D := by unfold D;positivity
  let δ := ε / (K*(1+T)*Real.exp (K*D*T))
  have pos : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0, start δ pos, Defect.defect hm a b hc ht f y hf hy δ pos]
    with N hn initial localErr
  intro k hk
  let x (i : ℕ) := y (time T N i) - z N i
  have mesh : (N:ℝ)*(T/N) = T := by field_simp
  have recu (i : ℕ) (hi : i + m ≤ N) (R : ℝ) (close : ∀ j < m, ‖x (i+j)‖ ≤ R) :
      ‖lhs m a x i‖ ≤ T/N*δ + T/N*D*R := by
    unfold D
    rw [← mul_assoc (T/N) L]
    exact Growth.rhs_bound b ht hn hl hi f lip (fun i => y (time T N i)) (z N)
      close a δ (localErr i hi) (calcZ N i hi)
  refine (propagate hm a ha kp ctrl (by positivity : 0 < T/N) ht mesh hd pos x initial recu k hk).trans ?_
  apply le_of_eq
  unfold δ
  field_simp

end
end Arche.Lessons.Astra.AnaStepsComputation1.Dahlquist
