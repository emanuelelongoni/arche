import Mathlib

open Set Filter Topology
namespace Arche.Lessons.ContinuousFunctions.Chords

open Real

-- Application of the intermediate value theorem cited in both atoms.
private lemma zeroBetween {g : ℝ → ℝ} {a b u v : ℝ}
    (cg : ContinuousOn g (Icc a b)) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (lo : g u ≤ 0) (hi : 0 ≤ g v) : ∃ x ∈ Icc a b, g x = 0 := by
  rcases lo.eq_or_lt with e|lt
  · exact ⟨u,hu,e⟩
  rcases hi.eq_or_lt with e|gt
  · exact ⟨v,hv,e.symm⟩
  have sub : uIcc u v ⊆ Icc a b :=
    Icc_subset_Icc (le_min hu.1 hv.1) (max_le hu.2 hv.2)
  obtain ⟨x,hx,e⟩ := intermediate_value_uIcc (cg.mono sub)
    (mem_uIcc.mpr (.inl ⟨lt.le,gt.le⟩))
  exact ⟨x,sub hx,e⟩

/-- ana.cont.universal-chord.proof, step 1. -/
theorem equalSteps (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (ends : f 0 = f 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ x ∈ Icc (0 : ℝ) (1 - 1/(n : ℝ)), f x = f (x + 1/n) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  let d := 1 / (n : ℝ)
  let t := fun i : ℕ => i * d
  let g := fun x => f (x+d) - f x
  have hd : 0 < d := by unfold d; positivity
  have last : t n = 1 := by unfold t d; field_simp
  have next (i : ℕ) : t (i+1) = t i + d := by simp [t,add_mul]
  have grid (i : ℕ) (hi : i ∈ Finset.range n) : t i ∈ Icc 0 (1-d) := by
    have le : t (i+1) ≤ t n := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.mem_range.mp hi : i+1 ≤ n)) hd.le
    rw [last,next] at le
    exact ⟨by unfold t; positivity,by linarith⟩
  have cg : ContinuousOn g (Icc 0 (1-d)) := by
    apply ContinuousOn.sub
    · apply hf.comp (continuousOn_id.add continuousOn_const)
      intro x hx
      change x + d ∈ Icc (0 : ℝ) 1
      constructor <;> linarith [hx.1,hx.2]
    · exact hf.mono (Icc_subset_Icc le_rfl (by linarith))
  have total : ∑ i ∈ Finset.range n, g (t i) = 0 := by
    calc
      _ = ∑ i ∈ Finset.range n, (f (t (i+1)) - f (t i)) := by simp only [next,g]
      _ = f (t n) - f (t 0) := Finset.sum_range_sub (fun i => f (t i)) n
      _ = 0 := by rw [last,show t 0 = 0 by simp [t],ends,sub_self]
  have ne : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
  have low : ∃ i ∈ Finset.range n, g (t i) ≤ 0 := by
    by_contra! h
    exact (Finset.sum_pos h ne).ne total.symm
  have high : ∃ i ∈ Finset.range n, 0 ≤ g (t i) := by
    by_contra! h
    exact (Finset.sum_neg h ne).ne total
  obtain ⟨i,hi,lo⟩ := low
  obtain ⟨j,hj,up⟩ := high
  obtain ⟨x,hx,e⟩ := zeroBetween cg (grid i hi) (grid j hj) lo up
  exact ⟨x,hx,(sub_eq_zero.mp e).symm⟩

/-- ana.cont.universal-chord.proof, step 2. -/
theorem otherLengths (l : ℝ) (hl : 0 < l) (_h : l < 1)
    (exception : ∀ n : ℤ, l ≠ 1 / (n : ℝ)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 = f 1 ∧
      ∀ x ∈ Icc (0 : ℝ) (1-l), f x ≠ f (x+l) := by
  let f := fun x : ℝ => sin (π*x/l)^2 - x*sin (π/l)^2
  have cf : Continuous f := by unfold f; fun_prop
  have ends : f 0 = f 1 := by simp [f]
  have diff (x) : f (x+l) - f x = -l*sin (π/l)^2 := by
    unfold f
    rw [show π*(x+l)/l = π*x/l + π by field_simp,sin_add_pi]
    ring
  have nz : sin (π/l) ≠ 0 := by
    intro e
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp e
    have eq : (n : ℝ) = 1/l := by
      apply mul_right_cancel₀ pi_pos.ne'
      rw [hn]
      ring
    apply exception n
    rw [eq,one_div_one_div]
  refine ⟨f,cf.continuousOn,ends,fun x _ e => ?_⟩
  exact (mul_ne_zero (neg_ne_zero.mpr hl.ne') (pow_ne_zero 2 nz))
    ((diff x).symm.trans (sub_eq_zero.mpr e.symm))

/-- ana.cont.universal-chord.proof -/
theorem universalChord :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = f 1 →
      ∀ n : ℤ, 1 ≤ n → ∃ x ∈ Icc (0 : ℝ) (1 - 1/(n : ℝ)), f x = f (x+1/n)) ∧
    (∀ l : ℝ, 0 < l → l < 1 → (∀ n : ℤ, l ≠ 1 / (n : ℝ)) →
      ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 = f 1 ∧
        ∀ x ∈ Icc (0 : ℝ) (1-l), f x ≠ f (x+l)) := by
  refine ⟨?_,otherLengths⟩
  intro f hf ends n hn
  lift n to ℕ using (by omega)
  simpa using equalSteps f hf ends n (by omega)

private lemma rotation {g : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (cg : Continuous g)
    (turn : ∀ x, g (x+d) = -g x) : ∃ x ∈ Icc 0 d, g x = 0 := by
  have e := turn 0
  rw [zero_add] at e
  have l := left_mem_Icc.mpr hd.le
  have r := right_mem_Icc.mpr hd.le
  rcases le_total (g 0) 0 with h|h
  · exact zeroBetween cg.continuousOn l r h (by linarith)
  · exact zeroBetween cg.continuousOn r l (by linarith) h

/-- x.ana.cont.opposite-points.solution -/
theorem oppositePoints (f : ℝ → ℝ) (hf : Continuous f) (period : ∀ x, f (x+2*π) = f x) :
    (∃ x ∈ Icc 0 π, f x = f (x+π)) ∧
    (∃ x ∈ Icc 0 (π/2), f x + f (x+π) = f (x+π/2) + f (x+3*π/2)) := by
  constructor
  · let g := fun x => f (x+π) - f x
    have turn (x) : g (x+π) = -g x := by
      unfold g
      rw [show x+π+π = x+2*π by ring,period]
      ring
    obtain ⟨x,hx,e⟩ := rotation pi_pos (by unfold g; fun_prop : Continuous g) turn
    exact ⟨x,hx,(sub_eq_zero.mp e).symm⟩
  · let h := fun x => f x + f (x+π) - (f (x+π/2) + f (x+3*π/2))
    have turn (x) : h (x+π/2) = -h x := by
      unfold h
      rw [show x+π/2+π = x+3*π/2 by ring,show x+π/2+π/2 = x+π by ring,
        show x+π/2+3*π/2 = x+2*π by ring,period]
      ring
    obtain ⟨x,hx,e⟩ := rotation (half_pos pi_pos) (by unfold h; fun_prop : Continuous h) turn
    exact ⟨x,hx,sub_eq_zero.mp e⟩

end Arche.Lessons.ContinuousFunctions.Chords
