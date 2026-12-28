import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Waves

noncomputable section

def wave (v : ℝ) (f : ℝ → ℝ) (x t : ℝ) := f (x - v*t)

private lemma space {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v x t : ℝ) :
    deriv (fun s => wave v f s t) x = deriv f (x - v*t) := by
  have H := (hf (x - v*t)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (v*t))
  simpa [wave, Function.comp_def] using H.deriv

private lemma time {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v x t : ℝ) :
    deriv (wave v f x) t = deriv f (x - v*t) * (-v) := by
  have H := (hf (x - v*t)).hasDerivAt.comp t (((hasDerivAt_id' t).const_mul v).const_sub x)
  unfold wave
  simpa [wave, Function.comp_def] using H.deriv

def pairLaws (v k : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x t, deriv (fun s => wave v f s t) x = -deriv (fun s => k * wave v f x s) t ∧
    deriv (fun s => k * wave v f s t) x = -deriv (wave v f x) t

theorem partner (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (bump : ∃ a b, f a ≠ f b) (v k : ℝ) :
    pairLaws v k f ↔ (0 < v ∧ v = 1 ∧ k = 1) ∨ (v < 0 ∧ v = -1 ∧ k = -1) := by
  have eqs (x t : ℝ) :
      deriv (fun s => k * wave v f x s) t = k * (deriv f (x - v*t) * (-v)) ∧
      deriv (fun s => k * wave v f s t) x = k * deriv f (x - v*t) := by
    have dt : DifferentiableAt ℝ (wave v f x) t :=
      (hf _).comp t (by fun_prop : DifferentiableAt ℝ (fun s => x - v*s) t)
    have dx : DifferentiableAt ℝ (fun s => wave v f s t) x :=
      (hf _).comp x (by fun_prop : DifferentiableAt ℝ (fun s => s - v*t) x)
    exact ⟨by rw [deriv_const_mul k dt, time hf], by rw [deriv_const_mul k dx, space hf]⟩
  constructor
  · intro H
    obtain ⟨a,b,hab⟩ := bump
    obtain ⟨x,hx⟩ : ∃ x, deriv f x ≠ 0 := by
      by_contra! h
      exact hab (is_const_of_deriv_eq_zero hf h a b)
    have hs := H x 0
    rw [space hf, (eqs x 0).1, (eqs x 0).2, time hf, mul_zero, sub_zero] at hs
    have hk : k = v := mul_right_cancel₀ hx (by linarith [hs.2])
    subst k
    have hv : v^2 = 1 := mul_right_cancel₀ hx (by linarith [hs.1])
    rcases sq_eq_one_iff.mp hv with h|h
    · exact Or.inl ⟨by linarith, h, h⟩
    · exact Or.inr ⟨by linarith, h, h⟩
  · intro h x t
    rw [space hf, (eqs x t).1, (eqs x t).2, time hf]
    rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> simp

abbrev Profile := Fin 3 → ℝ → ℝ

def dx (v : ℝ) (F : Profile) (i : Fin 3) (x t : ℝ) :=
  deriv (fun s => wave v (F i) s t) x

def dt (v : ℝ) (F : Profile) (i : Fin 3) (x t : ℝ) :=
  deriv (wave v (F i) x) t

/-- All four vacuum equations in axes adapted to the direction of dependence.
The curl has components (0, -∂x F₂, ∂x F₁). -/
def vacuum (ε μ v : ℝ) (E B : Profile) : Prop :=
  ∀ x t, dx v E 0 x t = 0 ∧ dx v B 0 x t = 0 ∧
    0 = -dt v B 0 x t ∧ -dx v E 2 x t = -dt v B 1 x t ∧ dx v E 1 x t = -dt v B 2 x t ∧
    0 = ε*μ*dt v E 0 x t ∧ -dx v B 2 x t = ε*μ*dt v E 1 x t ∧ dx v B 1 x t = ε*μ*dt v E 2 x t

theorem speed (ε μ v : ℝ) (he : 0 < ε) (hm : 0 < μ) (E B : Profile)
    (hE : ∀ i, Differentiable ℝ (E i)) (hB : ∀ i, Differentiable ℝ (B i))
    (bump : ∃ i a b, E i a ≠ E i b ∨ B i a ≠ B i b)
    (laws : vacuum ε μ v E B) : |v| = 1 / Real.sqrt (ε*μ) := by
  have prod : ε*μ*v^2 = 1 := by
    by_contra hn
    have kill (p q : ℝ) (h : p = v*q) (h' : q = ε*μ*v*p) : p = 0 ∧ q = 0 := by
      have hp : p = 0 := (mul_eq_zero.mp (show (ε*μ*v^2-1)*p = 0 by
        linear_combination -h - v*h')).resolve_left (sub_ne_zero.mpr hn)
      exact ⟨hp, by rw [h', hp, mul_zero]⟩
    have vanish (x : ℝ) (i : Fin 3) : deriv (E i) x = 0 ∧ deriv (B i) x = 0 := by
      have L := laws x 0
      simp only [dx, dt, space (hE _), space (hB _), time (hE _), time (hB _),
        mul_zero, sub_zero] at L
      obtain ⟨e,b,_,e2,e1,_,b2,b1⟩ := L
      have A := kill (deriv (E 1) x) (deriv (B 2) x) (by linarith) (by linarith)
      have C := kill (deriv (E 2) x) (-deriv (B 1) x) (by linarith) (by linarith)
      fin_cases i
      · exact ⟨e,b⟩
      · exact ⟨A.1, neg_eq_zero.mp C.2⟩
      · exact ⟨C.1, A.2⟩
    obtain ⟨i,a,b,h|h⟩ := bump
    · exact h (is_const_of_deriv_eq_zero (hE i) (fun x => (vanish x i).1) a b)
    · exact h (is_const_of_deriv_eq_zero (hB i) (fun x => (vanish x i).2) a b)
  rw [eq_div_iff (by positivity : Real.sqrt (ε*μ) ≠ 0)]
  have hs : (|v| * Real.sqrt (ε*μ))^2 = 1 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_comm, prod]
  exact (sq_eq_one_iff.mp hs).resolve_right (by
    have : 0 ≤ |v| * Real.sqrt (ε*μ) := by positivity
    linarith)

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Waves
