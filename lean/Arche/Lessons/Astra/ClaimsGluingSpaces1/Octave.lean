import Mathlib
namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Octave
open Real Set Filter Topology
noncomputable section
abbrev Pos := Ioi (0:ℝ)
abbrev Nonneg := Ici (0:ℝ)
def double {s : Set ℝ} (x y : s) := y.val = 2*x.val

def up (x : ℝ) : Quot (double (s := Ioi (0:ℝ))) := Quot.mk _ ⟨exp x, exp_pos _⟩

lemma per : Function.Periodic up (log 2) := by
  intro x
  symm
  apply Quot.sound
  change exp (x + log 2) = 2 * exp x
  rw [exp_add,exp_log (by norm_num),mul_comm]

def homeo : Quot (double (s := Ioi (0:ℝ))) ≃ₜ AddCircle (log 2) where
  toFun := Quot.lift (fun x : Pos => (log x.val : AddCircle (log 2))) (by
    intro x y e
    change y.val = 2*x.val at e
    rw [e,log_mul (by norm_num) x.property.ne',AddCircle.coe_add,AddCircle.coe_period,zero_add])
  invFun := per.lift
  left_inv := by
    intro q
    induction q using Quot.inductionOn with
    | _ x =>
      change up (log x.val) = Quot.mk _ x
      unfold up
      congr 1
      exact Subtype.ext (exp_log x.property)
  right_inv := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | _ x =>
      change ((log (exp x) : ℝ) : AddCircle (log 2)) = ↑x
      rw [log_exp]
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    exact AddCircle.continuous_mk' _ |>.comp (continuous_subtypeVal.log (fun x => x.property.ne'))
  continuous_invFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact isQuotientMap_quot_mk.continuous.comp (continuous_exp.subtype_mk _)

theorem certificate {Y : Type*} [TopologicalSpace Y] [T2Space Y] :
    Nonempty (Quot (double (s := Ioi (0:ℝ))) ≃ₜ AddCircle (log 2)) ∧
    ∀ f : Quot (double (s := Ici (0:ℝ))) → Y, Continuous f → ∀ x, f x = f (Quot.mk _ ⟨0,mem_Ici.mpr le_rfl⟩) := by
  refine ⟨⟨homeo⟩,?_⟩
  intro f hf x
  induction x using Quot.inductionOn with
  | _ x =>
    let a (n : ℕ) : Nonneg := ⟨x.val*(1/2:ℝ)^n, mem_Ici.mpr (mul_nonneg (mem_Ici.mp x.property) (by positivity))⟩
    have he (n : ℕ) : Quot.mk (double (s := Ici (0:ℝ))) (a n) = Quot.mk (double (s := Ici (0:ℝ))) x := by
      induction n with
      | zero => congr 1; exact Subtype.ext (by simp [a])
      | succ n ih =>
        refine Eq.trans (Quot.sound ?_) ih
        change x.val*(1/2:ℝ)^n = 2*(x.val*(1/2:ℝ)^(n+1))
        rw [pow_succ]; ring
    have lim : Tendsto a atTop (𝓝 (⟨0,mem_Ici.mpr le_rfl⟩ : Nonneg)) := by
      apply tendsto_subtype_rng.mpr
      simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul x.val
    have h := (hf.comp isQuotientMap_quot_mk.continuous).continuousAt.tendsto.comp lim
    simp only [Function.comp_def,he] at h
    exact tendsto_nhds_unique tendsto_const_nhds h

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Octave
