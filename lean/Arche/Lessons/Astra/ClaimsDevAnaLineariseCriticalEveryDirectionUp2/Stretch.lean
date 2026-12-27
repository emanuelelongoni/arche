import Mathlib

open Set Metric Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Stretch

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Near (f : Plane → ℝ) := ∃ r : ℝ, 0 < r ∧ ∀ x : Plane, x ≠ 0 → ‖x‖ < r → 0 < f x
def Along (f : Plane → ℝ) (u : Plane) (r : ℝ) :=
  ∀ t : ℝ, 0 < t → t < r → 0 < f (t • u)

private theorem uniform (f : Plane → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ u ∈ sphere (0 : Plane) 1, Along f u r) : Near f := by
  refine ⟨r,hr,fun x hx hrx => ?_⟩
  have ht := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ht.ne']
  simpa [smul_inv_smul₀ ht.ne'] using h _ hu _ ht hrx


theorem which_stretch :
    (∀ f : Plane → ℝ, f 0 = 0 →
      (∀ u ∈ sphere (0:Plane) 1, Along f u 0.01) → Near f) ∧
    (∃ f : Plane → ℝ, f 0 = 0 ∧
      (∀ u ∈ sphere (0:Plane) 1, ∃ r : ℝ, 0 < r ∧ Along f u r) ∧ ¬ Near f) ∧
    (∀ f : Plane → ℝ, f 0 = 0 → ∀ δ : Plane → ℝ, ContinuousOn δ (sphere 0 1) →
      (∀ u ∈ sphere (0:Plane) 1, 0 < δ u ∧ Along f u (δ u)) → Near f) ∧
    (∀ f : Plane → ℝ, f 0 = 0 →
      (∀ u ∈ sphere (0:Plane) 1, ∀ t : ℝ, 0 < t → 0 < f (t • u)) → Near f) := by
  refine ⟨fun f _ => uniform f 0.01 (by norm_num), ?_, ?_,
    fun f _ h => uniform f 1 zero_lt_one (fun u hu t ht _ => h u hu t ht)⟩
  · let f := fun x : Plane => (x 1 - (x 0)^2)^2
    refine ⟨f,by simp [f],?_,?_⟩
    · intro u hu
      by_cases h : u 1 = 0
      · have h' : u 0 ≠ 0 := by
          intro he
          have he' : u = 0 := by ext i; fin_cases i <;> simp [he,h]
          simp [he'] at hu
        refine ⟨1,zero_lt_one,fun t ht _ => ?_⟩
        simp [f,h]
        positivity
      · have he : ∀ᶠ t : ℝ in 𝓝 0, u 1 - t * (u 0)^2 ≠ 0 := by
          exact (show Continuous (fun t : ℝ => u 1 - t * (u 0)^2) by fun_prop).continuousAt
            .eventually (eventually_ne_nhds (by simpa using h))
        obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp he
        refine ⟨r,hr,fun t ht htr => sq_pos_of_ne_zero ?_⟩
        have hn := hh (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using htr)
        change t * u 1 - (t * u 0)^2 ≠ 0
        rw [show t * u 1 - (t * u 0)^2 = t * (u 1 - t * (u 0)^2) by ring]
        exact mul_ne_zero ht.ne' hn
    · rintro ⟨r,hr,hh⟩
      let γ := fun t : ℝ => t • (EuclideanSpace.single (0:Fin 2) (1:ℝ)) +
        t^2 • EuclideanSpace.single (1:Fin 2) (1:ℝ)
      have he : ∀ᶠ t : ℝ in 𝓝 0, ‖γ t‖ < r :=
        (show Continuous (fun t => ‖γ t‖) by unfold γ; fun_prop).continuousAt.eventually
          (gt_mem_nhds (by simpa [γ] using hr))
      obtain ⟨t,ht,hne⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))).and
        (Eventually.of_forall fun _ => trivial) |>.and self_mem_nhdsWithin).exists
      have hn : t ≠ 0 := hne
      have hp : γ t ≠ 0 := by
        intro h
        have h' := congrArg (fun x : Plane => x 0) h
        simp [γ,EuclideanSpace.single_apply,hn] at h'
      have h := hh (γ t) hp ht.1
      simp [γ, f, EuclideanSpace.single_apply] at h
  · intro f _ δ hδ h
    obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:Plane) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hδ
    exact uniform f (δ u) (h u hu).1 fun v hv t ht htv =>
      (h v hv).2 t ht (htv.trans_le (isMinOn_iff.mp hm _ hv))

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Stretch
