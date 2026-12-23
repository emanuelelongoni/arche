import Mathlib

open Filter Set Metric
open scoped Topology RealInnerProductSpace
namespace Arche.Lessons.Pde.HeatUnique

noncomputable section

-- The two differential tests needed for the parabolic maximum principle.
lemma second {f : ℝ → ℝ} (h : IsLocalMax f 0) (c : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! p
  have m := isLocalMin_of_deriv_deriv_pos p h.deriv_eq_zero c
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [h,m] with x a b using le_antisymm a b
  have q := e.deriv.deriv_eq
  simp at q
  exact p.ne' q

lemma left {f : ℝ → ℝ} {a T d : ℝ} (ha : 0 < a) (ht : a ≤ T)
    (h : ∀ t ∈ Icc 0 T, f t ≤ f a) (D : HasDerivWithinAt f d (Icc 0 T) a) :
    0 ≤ d := by
  have sub : Icc (0 : ℝ) T \ {a} ∈ 𝓝[<] a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha),
      self_mem_nhdsWithin] with x hx hxa
    exact ⟨⟨le_of_lt hx,(show x < a from hxa).le.trans ht⟩,(show x < a from hxa).ne⟩
  have L := (hasDerivWithinAt_iff_tendsto_slope.mp D).mono_left
    (nhdsWithin_le_iff.mpr sub)
  apply ge_of_tendsto L
  filter_upwards [sub,self_mem_nhdsWithin] with t ht' lt
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h t ht'.1)) (sub_nonpos.mpr (le_of_lt lt))

variable {n : ℕ}
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def axis (i : Fin n) : Space n := PiLp.single 2 i 1

def line (u : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) (i : Fin n) (s : ℝ) :=
  u (x + s • axis i) t

-- Restriction of the comparison polynomial to a coordinate line.
lemma spatial (x : Space n) (i : Fin n) (e b : ℝ) (f : ℝ → ℝ)
    (df : ∀ s, DifferentiableAt ℝ f s) {d : ℝ} (dd : HasDerivAt (deriv f) d 0)
    (h : IsLocalMax (fun s : ℝ => f s - e * (‖x + s • axis i‖ ^ 2 + b)) 0) :
    d ≤ 2 * e := by
  let a := 2 * ⟪x, axis i⟫
  let g := fun s : ℝ => e * (‖x‖ ^ 2 + a*s + s^2 + b)
  have eq (s : ℝ) : e * (‖x + s • axis i‖ ^ 2 + b) = g s := by
    have unit : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
    unfold g a
    ring
  simp_rw [eq] at h
  have dg (s : ℝ) : HasDerivAt g (e * (a + 2*s)) s := by
    have id' := hasDerivAt_id' s
    convert (((((id'.const_mul a).const_add (‖x‖ ^ 2)).add (id'.pow 2)).add_const b).const_mul e) using 1
    simp
  have E : deriv (fun s => f s - g s) = fun s => deriv f s - e * (a + 2*s) :=
    funext fun s => ((df s).hasDerivAt.sub (dg s)).deriv
  have bound := second h ((df 0).continuousAt.sub (dg 0).continuousAt)
  rw [E] at bound
  change deriv (deriv f - fun y => e * (a + 2 * y)) 0 ≤ 0 at bound
  rw [(dd.sub ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add a).const_mul e)).deriv] at bound
  linarith

def Solves (u : Space n → ℝ → ℝ) (T : ℝ) (d : Space n → ℝ → Fin n → ℝ) :=
  ∀ x t, 0 < t → t ≤ T →
    (∀ i s, DifferentiableAt ℝ (line u x t i) s) ∧
    (∀ i, HasDerivAt (deriv (line u x t i)) (d x t i) 0) ∧
    HasDerivWithinAt (u x) (∑ i, d x t i) (Icc 0 T) t

lemma upper (u : Space n → ℝ → ℝ) (T M : ℝ) (d : Space n → ℝ → Fin n → ℝ)
    (C : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 T))
    (B : ∀ x t, t ∈ Icc 0 T → u x t ≤ M)
    (Z : ∀ x, u x 0 = 0) (D : Solves u T d)
    (x : Space n) (t : ℝ) (ht : t ∈ Icc 0 T) : u x t ≤ 0 := by
  have cmp (e : ℝ) (he : 0 < e) : u x t ≤ e * (‖x‖^2 + 2*n*t) := by
    let R := max (‖x‖ + 1) (Real.sqrt (M / e))
    have rx : ‖x‖ < R := lt_of_lt_of_le (by linarith : ‖x‖ < ‖x‖ + 1) (le_max_left _ _)
    have big : M ≤ R^2 * e := (div_le_iff₀ he).mp
      ((show M / e ≤ Real.sqrt (M / e) ^ 2 by rw [Real.sq_sqrt']; exact le_max_left _ _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2))
    let K := closedBall (0 : Space n) R ×ˢ Icc 0 T
    have X : (x,t) ∈ K := ⟨by simpa using rx.le, ht⟩
    -- Strict time perturbation in the proof of the cited maximum principle.
    have strict (δ : ℝ) (hp : 0 < δ) :
        u x t - e * (‖x‖^2 + 2*n*t) ≤ δ*t := by
      let v := fun p : Space n × ℝ =>
        u p.1 p.2 - e * (‖p.1‖^2 + 2*n*p.2) - δ*p.2
      have cv : ContinuousOn v K := by
        have cu : ContinuousOn (fun p : Space n × ℝ => u p.1 p.2) K :=
          C.mono fun _ h => ⟨trivial,h.2⟩
        unfold v
        fun_prop
      obtain ⟨⟨y,s⟩,Y,H⟩ := ((isCompact_closedBall (0 : Space n) R).prod
        (isCompact_Icc (a := 0) (b := T))).exists_isMaxOn ⟨(x,t),X⟩ cv
      apply sub_nonpos.mp
      apply (show v (x,t) ≤ v (y,s) from H X).trans
      have S : s ∈ Icc 0 T := Y.2
      have hs := S.1
      by_contra! h
      change 0 < u y s - e * (‖y‖^2 + 2*n*s) - δ*s at h
      have st : 0 < s := hs.lt_of_ne fun eq => by
        subst s
        simp [Z] at h
        nlinarith [mul_nonneg he.le (sq_nonneg ‖y‖)]
      have yr : ‖y‖ < R := by
        have le : ‖y‖ ≤ R := by simpa using (show y ∈ closedBall (0 : Space n) R from Y.1)
        apply le.lt_of_ne
        intro eq
        rw [eq] at h
        linarith [B y s S, show 0 ≤ e * (2*n*s) by positivity, mul_pos hp st]
      obtain ⟨f,g,a⟩ := D y s st S.2
      have space (i : Fin n) : d y s i ≤ 2*e := by
        apply spatial y i e (2*n*s) _ (f i) (g i)
        have N : ContinuousAt (fun r : ℝ => y + r • axis i) 0 := by fun_prop
        have m : (fun r : ℝ => y + r • axis i) 0 ∈ ball (0 : Space n) R := by simpa using yr
        filter_upwards [N.eventually (isOpen_ball.mem_nhds m)] with r hr
        have q : v (y + r • axis i,s) ≤ v (y,s) := H ⟨ball_subset_closedBall hr,S⟩
        simpa [v,line] using q
      have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => space i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
      have time := left st S.2 (f := fun r => v (y,r)) (fun r hr => H ⟨Y.1,hr⟩)
        ((a.sub (((((hasDerivAt_id' s).const_mul (2*n : ℝ)).const_add (‖y‖^2)).const_mul e).hasDerivWithinAt)).sub
          (((hasDerivAt_id' s).const_mul δ).hasDerivWithinAt))
      linarith
    have L : Tendsto (fun δ : ℝ => δ*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const t
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds L
      (eventually_mem_nhdsWithin.mono fun δ h => strict δ h))
  have L : Tendsto (fun e : ℝ => e*(‖x‖^2 + 2*n*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const
      (‖x‖^2 + 2*n*t)
  exact ge_of_tendsto L (eventually_mem_nhdsWithin.mono fun e h => cmp e h)

/-- x.ana.pde.heat-unique.solution. Only the pure spatial second derivatives
are needed. The time derivative is taken within the closed time interval. -/
theorem unique (u : Space n → ℝ → ℝ) (T M : ℝ) (d : Space n → ℝ → Fin n → ℝ)
    (C : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 T))
    (B : ∀ x t, t ∈ Icc 0 T → |u x t| ≤ M)
    (Z : ∀ x, u x 0 = 0) (D : Solves u T d)
    (x : Space n) (t : ℝ) (ht : t ∈ Icc 0 T) : u x t = 0 := by
  have U := upper u T M d C (fun y s h => (le_abs_self _).trans (B y s h)) Z D x t ht
  have N : Solves (-u) T (-d) := by
    intro y s hs hT
    obtain ⟨a,b,c⟩ := D y s hs hT
    refine ⟨fun i r => (a i r).neg, fun i => ?_, ?_⟩
    · have eq : line (-u) y s i = -line u y s i := rfl
      rw [eq,deriv.neg']
      exact (b i).neg
    · simpa only [Pi.neg_apply, Finset.sum_neg_distrib] using c.neg
  have V := upper (-u) T M (-d) C.neg (fun y s h => (neg_le_abs _).trans (B y s h))
    (fun y => by simp [Z]) N x t ht
  exact le_antisymm U (neg_nonpos.mp V)

end
end Arche.Lessons.Pde.HeatUnique
