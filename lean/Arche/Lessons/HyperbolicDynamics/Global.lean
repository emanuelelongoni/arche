import Arche.Lessons.HyperbolicDynamics.Shared

/-! # Small perturbations of a hyperbolic linear map are conjugate

The norm of the space `E` is the adapted norm of the statement. -/

namespace Arche.Lessons.HyperbolicDynamics.Global

open Filter Topology BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Step 1: `A + φ` is a homeomorphism if `φ` is Lipschitz with a small constant. -/
theorem perturbation_homeo (A : E ≃L[ℝ] E) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ε * ‖(A.symm : E →L[ℝ] E)‖ < 1) (φ : E → E) (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) :
    ∃ f : E ≃ₜ E, ∀ x, f x = A x + φ x := by
  set c := ‖(A.symm : E →L[ℝ] E)‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hle (x : E) : ‖A.symm x‖ ≤ c * ‖x‖ := (A.symm : E →L[ℝ] E).le_opNorm x
  have hφc : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨ε, hε⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hφ x y
  have hT (y : E) : ContractingWith ⟨ε * c, by positivity⟩ fun x => A.symm (y - φ x) := by
    refine ⟨by exact_mod_cast hA, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change _ ≤ ε * c * _
    refine (hle _).trans ?_
    rw [show y - φ x - (y - φ x') = φ x' - φ x by abel, norm_sub_rev x x']
    nlinarith [hφ x' x]
  have hiff (x y : E) : A x + φ x = y ↔ A.symm (y - φ x) = x := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    constructor
    · rintro rfl; abel
    · intro h; rw [← h]; abel
  let g (y : E) : E := (hT y).fixedPoint
  have hg (y : E) : A (g y) + φ (g y) = y := (hiff _ _).2 (hT y).fixedPoint_isFixedPt
  have hest (x x' : E) : ‖x - x'‖ ≤ c / (1 - ε * c) * ‖(A x + φ x) - (A x' + φ x')‖ := by
    have e : x - x' = A.symm (((A x + φ x) - (A x' + φ x')) - (φ x - φ x')) := by
      rw [ContinuousLinearEquiv.eq_symm_apply, map_sub]; abel
    have h1 : ‖x - x'‖ ≤ c * (‖(A x + φ x) - (A x' + φ x')‖ + ε * ‖x - x'‖) := by
      conv_lhs => rw [e]
      exact (hle _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by gcongr; exact hφ _ _)) hc0)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  refine ⟨⟨⟨fun x => A x + φ x, g, fun x => ?_, hg⟩, by fun_prop, ?_⟩, fun x => rfl⟩
  · have := hest (g (A x + φ x)) x
    rw [hg, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · refine (LipschitzWith.of_dist_le_mul (K := ⟨c / (1 - ε * c),
      div_nonneg hc0 (by linarith)⟩) fun y y' => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have := hest (g y) (g y')
    rwa [hg, hg] at this

variable {A : E ≃L[ℝ] E} {lam ε : ℝ}

/-- Step 2: there is a bounded continuous `u` for which `id + u` conjugates the maps, and it
satisfies the inequality. -/
theorem exists_conj (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1) (φ ψ : E → E)
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖)
    {δ : ℝ} (hδ : ∀ x, ‖φ x - ψ x‖ ≤ δ) (f : E ≃ₜ E) (hf : ∀ x, f x = A x + φ x) :
    ∃ u : E →ᵇ E, (∀ x, f x + u (f x) = A (x + u x) + ψ (x + u x)) ∧
      ∀ x, ‖u x‖ ≤ δ / (1 - lam - ε) := by
  have lip {χ : E → E} (hχ : ∀ x y, ‖χ x - χ y‖ ≤ ε * ‖x - y‖) : Continuous χ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨ε, hε⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hχ x y
  have c1 := lip hφ
  have c2 := lip hψ
  have hw (x v v' : E) : ‖(ψ (x + v) - φ x) - (ψ (x + v') - φ x)‖ ≤ ε * ‖v - v'‖ := by
    simpa using hψ (x + v) (x + v')
  have h0 (x : E) : ‖ψ (x + 0) - φ x‖ ≤ δ := by rw [add_zero, norm_sub_rev]; exact hδ x
  obtain ⟨u, hu⟩ := h.solve f hε hlt (fun x v => ψ (x + v) - φ x)
    (by simp only [Function.uncurry_def]; fun_prop) hw h0
  refine ⟨u, fun x => by rw [hu, hf, map_add]; abel, ?_⟩
  refine h.bound f.toEquiv hε hlt u (fun x => ψ (x + u x) - φ x) ⟨‖u‖, u.norm_coe_le_norm⟩
    (fun x => ?_) hu
  have := (norm_add_le ((ψ (x + u x) - φ x) - (ψ (x + 0) - φ x)) (ψ (x + 0) - φ x)).trans
    (add_le_add (hw x (u x) 0) (h0 x))
  rwa [sub_add_cancel, sub_zero] at this

omit [CompleteSpace E] in
/-- Step 2: uniqueness among all bounded maps, continuous or not. -/
theorem unique_conj (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1) (φ ψ : E → E)
    (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖) (f : E ≃ₜ E) (hf : ∀ x, f x = A x + φ x)
    {u u' : E → E} (hb : ∃ C, ∀ x, ‖u x‖ ≤ C) (hb' : ∃ C, ∀ x, ‖u' x‖ ≤ C)
    (hu : ∀ x, f x + u (f x) = A (x + u x) + ψ (x + u x))
    (hu' : ∀ x, f x + u' (f x) = A (x + u' x) + ψ (x + u' x)) : u = u' := by
  have key {u : E → E} (hu : ∀ x, f x + u (f x) = A (x + u x) + ψ (x + u x)) (x : E) :
      u (f x) = A (u x) + (ψ (x + u x) - φ x) := by
    have := hu x
    rw [← eq_sub_iff_add_eq', map_add] at this
    rw [this, hf x]; abel
  exact h.unique f.toEquiv hε hlt (fun x v => ψ (x + v) - φ x)
    (fun x v v' => by simpa using hψ (x + v) (x + v')) hb hb' (key hu) (key hu')

/-- Step 3: the bounded solution gives a homeomorphism. -/
theorem conj_homeo (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1) (φ ψ : E → E)
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖)
    {δ : ℝ} (hδ : ∀ x, ‖φ x - ψ x‖ ≤ δ) (f g : E ≃ₜ E) (hf : ∀ x, f x = A x + φ x)
    (hg : ∀ x, g x = A x + ψ x) (u : E →ᵇ E)
    (hu : ∀ x, f x + u (f x) = A (x + u x) + ψ (x + u x)) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + u x := by
  obtain ⟨u', hu', -⟩ := exists_conj h hε hlt ψ φ hψ hφ
    (fun x => by rw [norm_sub_rev]; exact hδ x) g hg
  -- `(id + v') ∘ (id + v)` is the identity for `v`, `v'` conjugating in opposite directions
  have comp (φ ψ : E → E) (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (f g : E ≃ₜ E)
      (hf : ∀ x, f x = A x + φ x) (hg : ∀ x, g x = A x + ψ x) (v v' : E →ᵇ E)
      (hv : ∀ x, f x + v (f x) = A (x + v x) + ψ (x + v x))
      (hv' : ∀ x, g x + v' (g x) = A (x + v' x) + φ (x + v' x)) (x : E) :
      (x + v x) + v' (x + v x) = x := by
    have := unique_conj h hε hlt φ φ hφ f hf (u := fun x => v x + v' (x + v x)) (u' := fun _ => 0)
      ⟨‖v‖ + ‖v'‖, fun x => (norm_add_le _ _).trans
        (add_le_add (v.norm_coe_le_norm _) (v'.norm_coe_le_norm _))⟩ ⟨0, by simp⟩
      (fun x => by
        have h1 := hv' (x + v x)
        rw [hg, ← hv x] at h1
        rw [← add_assoc, h1, add_assoc x])
      (fun x => by simp [hf])
    have := congrFun this x
    change v x + v' (x + v x) = 0 at this
    rw [add_assoc, this, add_zero]
  exact ⟨⟨⟨fun x => x + u x, fun x => x + u' x, comp φ ψ hφ f g hf hg u u' hu hu',
    comp ψ φ hψ g f hg hf u' u hu' hu⟩, by fun_prop, by fun_prop⟩, fun x => rfl⟩

/-- `top.hyperbolic-dynamics.global.proof`. The norm of `E` is adapted to `A` with the factor `lam`,
and `φ`, `ψ` are bounded with the Lipschitz constant `ε`. -/
theorem global (h : Adapted A lam) (hε : 0 < ε) (hlt : lam + ε < 1)
    (hA : ε * ‖(A.symm : E →L[ℝ] E)‖ < 1) (φ ψ : E → E)
    (bφ : ∃ C, ∀ x, ‖φ x‖ ≤ C) (bψ : ∃ C, ∀ x, ‖ψ x‖ ≤ C)
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖) :
    IsHomeomorph (fun x => A x + φ x) ∧ IsHomeomorph (fun x => A x + ψ x) ∧
    ∃ u : E → E, ((∃ C, ∀ x, ‖u x‖ ≤ C) ∧
        (fun x => x + u x) ∘ (fun x => A x + φ x) = (fun x => A x + ψ x) ∘ (fun x => x + u x)) ∧
      (∀ u' : E → E, (∃ C, ∀ x, ‖u' x‖ ≤ C) →
        (fun x => x + u' x) ∘ (fun x => A x + φ x) = (fun x => A x + ψ x) ∘ (fun x => x + u' x) →
        u' = u) ∧
      IsHomeomorph (fun x => x + u x) ∧
      ∀ x, ‖u x‖ ≤ 1 / (1 - lam - ε) * ⨆ y, ‖φ y - ψ y‖ := by
  obtain ⟨f, hf⟩ := perturbation_homeo A hε.le hA φ hφ
  obtain ⟨g, hg⟩ := perturbation_homeo A hε.le hA ψ hψ
  obtain ⟨C, hC⟩ := bφ
  obtain ⟨C', hC'⟩ := bψ
  have hδ (x : E) : ‖φ x - ψ x‖ ≤ ⨆ y, ‖φ y - ψ y‖ :=
    le_ciSup (f := fun y => ‖φ y - ψ y‖) ⟨C + C', by
      rintro _ ⟨y, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hC y) (hC' y))⟩ x
  obtain ⟨u, hu, hub⟩ := exists_conj h hε.le hlt φ ψ hφ hψ hδ f hf
  obtain ⟨H, hH⟩ := conj_homeo h hε.le hlt φ ψ hφ hψ hδ f g hf hg u hu
  refine ⟨funext hf ▸ f.isHomeomorph, funext hg ▸ g.isHomeomorph, u,
    ⟨⟨‖u‖, u.norm_coe_le_norm⟩, ?_⟩, fun u' hb' hu' => ?_, funext hH ▸ H.isHomeomorph,
    fun x => (hub x).trans_eq (by ring)⟩
  · funext x; simpa [hf] using hu x
  · exact unique_conj h hε.le hlt φ ψ hψ f hf hb' ⟨‖u‖, u.norm_coe_le_norm⟩
      (fun x => by simpa [hf] using congrFun hu' x) hu

end Arche.Lessons.HyperbolicDynamics.Global
