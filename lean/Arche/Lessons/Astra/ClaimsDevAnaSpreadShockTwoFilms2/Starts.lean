import Arche.Lessons.Pde.Burgers

open Real Set Arche.Lessons.Pde.Burgers
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Starts

def Breaks (f d : ℝ → ℝ) (m T : ℝ) :=
  deriv f = d ∧ sInf (range (deriv f)) = m ∧ T = -1/m ∧
  (∃ u D, Solution f (Ico 0 T) u D ∧
    ∀ v E, Solution f (Ico 0 T) v E → EqOn v u (strip (Ico 0 T))) ∧
  ∀ t > T, ∀ u D, ¬ Solution f (Ico 0 t) u D

private lemma breaks {f d : ℝ → ℝ} {m T : ℝ} (hf : ContDiff ℝ 1 f)
    (df : ∀ x, HasDerivAt f (d x) x) (bound : ∀ x, m ≤ d x) (y : ℝ)
    (atY : d y = m) (neg : m < 0) (time : T = -1/m) : Breaks f d m T := by
  have e : deriv f = d := funext fun x => (df x).deriv
  have l : IsLeast (range (deriv f)) m := by
    rw [e]
    exact ⟨⟨y,atY⟩,by rintro _ ⟨x,rfl⟩; exact bound x⟩
  have b := (burgers hf l.bddBelow).2
  rw [l.csInf_eq, times,ite_eq_left neg,← time] at b
  exact ⟨e,l.csInf_eq,time,b.1,b.2 neg⟩

theorem breakingTime :
    Breaks (fun x => sin (2*x)) (fun x => 2*cos (2*x)) (-2) (1/2) ∧
    Breaks (fun x => -arctan x) (fun x => -1/(1+x^2)) (-1) 1 ∧
    Breaks (fun x => 7-1/4*sin x) (fun x => -1/4*cos x) (-1/4) 4 ∧
    ∀ x, 6 < 7-1/4*sin x := by
  refine ⟨?_,?_,?_,fun x => by linarith [sin_le_one x]⟩
  · apply breaks (by fun_prop) _ _ (π/2) (by norm_num [show 2*(π/2) = π by ring]) (by norm_num) (by norm_num)
    · intro x
      convert! ((hasDerivAt_id' x).const_mul 2).sin using 1
      ring
    · intro x
      linarith [neg_one_le_cos (2*x)]
  · apply breaks contDiff_arctan.neg _ _ 0 (by simp) (by norm_num) (by norm_num)
    · intro x
      convert! (hasDerivAt_arctan x).neg using 1
      ring
    · intro x
      rw [le_div_iff₀ (by positivity : 0 < 1+x^2)]
      nlinarith
  · apply breaks (by fun_prop) _ _ 0 (by simp) (by norm_num) (by norm_num)
    · intro x
      convert! ((hasDerivAt_sin x).const_mul (1/4)).const_sub 7 using 1
      ring
    · intro x
      linarith [cos_le_one x]

def Global (f : ℝ → ℝ) := ∃ u D, Solution f (Ici 0) u D

private lemma criterion {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Global f ↔ Monotone f := by
  constructor
  · rintro ⟨u,D,h⟩ x y hxy
    by_contra! p
    let t := (y-x)/(f x-f y)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) (sub_pos.mpr p).le
    have eq : phi f t x = phi f t y := by
      unfold phi t
      have hn := sub_pos.mpr p
      field_simp
      ring
    have hx := travel h x t ht Icc_subset_Ici_self
    rw [eq,travel h y t ht Icc_subset_Ici_self] at hx
    exact p.ne hx
  · intro h
    have b : 0 ∈ lowerBounds (range (deriv f)) := by
      rintro _ ⟨z,rfl⟩
      exact h.deriv_nonneg
    have l := lifespan hf ⟨0,b⟩
    rw [times,ite_eq_right (not_lt_of_ge (le_csInf (range_nonempty _) b))] at l
    obtain ⟨u,D,hS,_⟩ := l
    exact ⟨u,D,hS⟩

theorem never :
    (∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (Global f ↔ Monotone f)) ∧
    Global arctan ∧ ¬ Global (fun x => exp (-x^2)) ∧ ¬ Global cos ∧ Global (fun _ => 5) ∧
    StrictAntiOn (fun x => exp (-x^2)) (Ici (0:ℝ)) ∧ StrictAntiOn cos (Icc 0 π) := by
  have bell : StrictAntiOn (fun x => exp (-x^2)) (Ici (0:ℝ)) := by
    intro x hx y _ xy
    apply exp_lt_exp.mpr
    exact neg_lt_neg (pow_lt_pow_left₀ xy hx (by decide : 2 ≠ 0))
  refine ⟨fun _ hf => criterion hf, (criterion contDiff_arctan).mpr arctan_mono,
    ?_,?_, (criterion contDiff_const).mpr monotone_const,bell,strictAntiOn_cos⟩
  · intro h
    have m := (criterion (f := fun x => exp (-x^2)) (by fun_prop)).mp h
    exact (bell (by simp) (by simp) zero_lt_one).not_ge (m zero_le_one)
  · intro h
    have m := (criterion contDiff_cos).mp h
    have := m pi_pos.le
    norm_num at this

end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Starts
