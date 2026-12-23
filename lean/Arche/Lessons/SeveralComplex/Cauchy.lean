import Mathlib

namespace Arche.Lessons.SeveralComplex.Cauchy
noncomputable section
open Real Complex Metric Function

variable {n : ℕ}
abbrev Point (n : ℕ) := Fin n → ℂ

def closedPoly (a : Point n) (r : ℝ) := {x : Point n | ∀ j, dist (x j) (a j) ≤ r}

def holomorphic (U : Set (Point n)) (f : Point n → ℂ) :=
  ContinuousOn f U ∧ ∀ x ∈ U, ∀ j, DifferentiableAt ℂ (fun t => f (update x j t)) (x j)

-- Each level carries its own normalizing factor and kernel.
def integral (f : Point n → ℂ) (a : Point n) (r : ℝ) :
    List (Fin n) → Point n → ℂ
  | [], x => f x
  | j :: js, x => (2 * π * I : ℂ)⁻¹ *
    (∮ t in C(a j,r), (t - x j)⁻¹ • integral f a r js (update x j t))

lemma replace {a x : Point n} {r : ℝ} (hx : x ∈ closedPoly a r) (j : Fin n)
    {t : ℂ} (ht : t ∈ closedBall (a j) r) : update x j t ∈ closedPoly a r := by
  intro i
  by_cases e : i = j
  · subst i
    simpa using (mem_closedBall.mp ht)
  · simpa [e] using hx i

lemma slice {U : Set (Point n)} {f : Point n → ℂ} {a x : Point n} {r : ℝ}
    (hf : holomorphic U f) (hU : closedPoly a r ⊆ U) (hx : x ∈ closedPoly a r)
    (j : Fin n) : DifferentiableOn ℂ (fun t => f (update x j t)) (closedBall (a j) r) := by
  intro t ht
  have H := hf.2 _ (hU (replace hx j ht)) j
  simp only [update_self, update_idem] at H
  exact H.differentiableWithinAt

lemma repeatFormula {U : Set (Point n)} {f : Point n → ℂ} {a : Point n} {r : ℝ}
    (hr : 0 < r) (hf : holomorphic U f) (hU : closedPoly a r ⊆ U)
    (js : List (Fin n)) (hn : js.Nodup) (x : Point n) (hx : x ∈ closedPoly a r)
    (hi : ∀ j ∈ js, dist (x j) (a j) < r) :
    integral f a r js x = f x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨hne,hn'⟩ := List.nodup_cons.mp hn
    have inner : Set.EqOn (fun t => (t - x j)⁻¹ • integral f a r js (update x j t))
        (fun t => (t - x j)⁻¹ • f (update x j t)) (sphere (a j) r) := by
      intro t ht
      have hxt := replace hx j (sphere_subset_closedBall ht)
      have rest : ∀ i ∈ js, dist (update x j t i) (a i) < r := by
        intro i h
        have ne : i ≠ j := by rintro rfl; exact hne h
        simpa [ne] using hi i (List.mem_cons_of_mem _ h)
      simp only [ih hn' _ hxt rest]
    rw [integral, circleIntegral.integral_congr hr.le inner,
      (slice hf hU hx j).circleIntegral_sub_inv_smul (mem_ball.mpr (hi j (by simp)))]
    simp [smul_eq_mul, ← mul_assoc, Real.pi_ne_zero]

/-- ana.several-complex.cauchy.proof (a), integrating in coordinate order. -/
theorem formula {U : Set (Point n)} {f : Point n → ℂ} {a z : Point n} {r : ℝ}
    (_open : IsOpen U) (hr : 0 < r) (hf : holomorphic U f) (hU : closedPoly a r ⊆ U)
    (hz : ∀ j, dist (z j) (a j) < r) :
    f z = integral f a r (List.finRange n) z :=
  (repeatFormula hr hf hU _ (List.nodup_finRange n) z (fun i => (hz i).le)
    (fun j _ => hz j)).symm

end
end Arche.Lessons.SeveralComplex.Cauchy
