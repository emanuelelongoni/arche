import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Bounded

open Matrix Metric Filter
noncomputable section
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def solution (A : Mat n) (x : ℝ → Vec n) :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (A *ᵥ x t) (Set.Ici 0) t

def form (P : Mat n) (x : Vec n) := x ⬝ᵥ (P *ᵥ x)

def bounded (x : ℝ → Vec n) := ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C

lemma bound [NeZero n] (P : Mat n) (pos : ∀ v, v ≠ 0 → 0 < form P v)
    (x : ℝ → Vec n) (h : ∀ t : ℝ, 0 ≤ t → form P (x t) ≤ form P (x 0)) :
    bounded x := by
  have c : Continuous (form P) := by
    unfold form mulVec dotProduct
    fun_prop
  have ne : (sphere (0 : Vec n) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u,hu,lo⟩ := (isCompact_sphere (0 : Vec n) 1).exists_isMinOn ne c.continuousOn
  have hp := pos u (ne_zero_of_mem_unit_sphere ⟨u,hu⟩)
  refine ⟨Real.sqrt (form P (x 0) / form P u), fun t ht => ?_⟩
  by_cases hx : x t = 0
  · rw [hx,norm_zero]; exact Real.sqrt_nonneg _
  have hn := norm_pos_iff.mpr hx
  have mem : ‖x t‖⁻¹ • x t ∈ sphere (0 : Vec n) 1 := by simp [norm_smul,hn.ne']
  have le : form P u ≤ form P (‖x t‖⁻¹ • x t) := lo mem
  unfold form at le
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at le
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hp]
  apply le_trans _ (h t ht)
  unfold form
  field_simp at le
  nlinarith

lemma spectral (A : Mat n) (all : ∀ x, solution A x → bounded x)
    (z : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (he : A.map Complex.ofReal *ᵥ v = z • v) : z.re ≤ 0 := by
  by_contra! pos
  let y (t : ℝ) := Complex.exp ((t:ℂ)*z) • v
  have d (t : ℝ) (i : Fin n) :
      HasDerivAt (fun s => y s i) ((A.map Complex.ofReal *ᵥ y t) i) t := by
    unfold y
    rw [mulVec_smul,he]
    simpa [Pi.smul_apply,smul_eq_mul,mul_assoc] using
      (((hasDerivAt_id' t).ofReal_comp.mul_const z).cexp.mul_const (v i))
  have sol (L : ℂ →L[ℝ] ℝ) : solution A (fun s i => L (y s i)) := by
    intro t _
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    refine (L.hasFDerivAt.comp_hasDerivAt t (d t i)).congr_deriv ?_
    simp only [mulVec,dotProduct,Matrix.map_apply,map_sum]
    exact Finset.sum_congr rfl fun j _ => (show L (A i j • y t j) = A i j • L (y t j) from
      L.map_smul _ _)
  obtain ⟨a,ha⟩ := all _ (sol Complex.reCLM)
  obtain ⟨b,hb⟩ := all _ (sol Complex.imCLM)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have grow : Tendsto (fun t : ℝ => Real.exp (t*z.re)*‖v i‖) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const pos)).atTop_mul_const
      (norm_pos_iff.mpr hi)
  obtain ⟨t,ht,gt⟩ := ((eventually_ge_atTop (0:ℝ)).and (grow.eventually (eventually_gt_atTop (a+b)))).exists
  apply not_le_of_gt gt
  have norm : ‖y t i‖ = Real.exp (t*z.re)*‖v i‖ := by
    simp [y,Complex.norm_exp]
  rw [← norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · exact (norm_le_pi_norm (fun j => Complex.reCLM (y t j)) i).trans (ha t ht)
  · exact (norm_le_pi_norm (fun j => Complex.imCLM (y t j)) i).trans (hb t ht)

theorem never_rises [NeZero n] (A P : Mat n)
    (pos : ∀ v, v ≠ 0 → 0 < form P v)
    (h : ∀ x, solution A x → AntitoneOn (fun t => form P (x t)) (Set.Ici 0)) :
    (∀ x, solution A x → bounded x) ∧
    (∀ z : ℂ, ∀ v : Fin n → ℂ, v ≠ 0 → A.map Complex.ofReal *ᵥ v = z • v → z.re ≤ 0) := by
  have all (x) (hx : solution A x) : bounded x :=
    bound P pos x fun t ht => h x hx (by simp) (Set.mem_Ici.mpr ht) ht
  exact ⟨all,spectral A all⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Bounded
