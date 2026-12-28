import Mathlib
namespace Arche.Lessons.Astra.ClaimsSpectral1.Elementary
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem spin (a b c x y z E : ℝ) (h : x^2+y^2+z^2=1) (e : a*x^2+b*y^2+c*z^2=E) :
    (a-b)*y^2+(a-c)*z^2=a-E ∧ (a-b)*x^2-(b-c)*z^2=E-b := by
  constructor <;> nlinarith [congrArg (a * ·) h,congrArg (b * ·) h]

theorem multiply (f : ℝ → ℝ) (l : ℝ) (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, t*f t = l*f t) : ∀ t ∈ Icc (0:ℝ) 1, f t = 0 := by
  have zero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ne : t ≠ l) : f t = 0 :=
    (mul_eq_zero.mp (by rw [sub_mul,h t ht,sub_self] : (t-l)*f t=0)).resolve_left (sub_ne_zero.mpr ne)
  intro t ht
  by_cases ne : t = l
  · subst l
    by_cases hp : 0 < t
    · have a : EqOn f (fun _ => 0) (Ioo 0 t) :=
        fun u hu => zero u ⟨hu.1.le,hu.2.le.trans ht.2⟩ hu.2.ne
      exact a.of_subset_closure (hf.mono (Icc_subset_Icc le_rfl ht.2)) continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo hp.ne]) (right_mem_Icc.mpr hp.le)
    · have e : t = 0 := le_antisymm (le_of_not_gt hp) ht.1
      subst t
      have a : EqOn f (fun _ => 0) (Ioo 0 1) := fun u hu => zero u (Ioo_subset_Icc_self hu) hu.1.ne'
      exact a.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo zero_ne_one]) ht
  · exact zero t ht ne

end
end Arche.Lessons.Astra.ClaimsSpectral1.Elementary
