import Mathlib

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.ContinuousFunctions.Darboux

def wave (x : ℝ) := Real.sin (1 / x)

def Intermediate (f : ℝ → ℝ) : Prop :=
  ∀ a b, a < b → uIcc (f a) (f b) ⊆ f '' Icc a b

-- top.trace.aim
private lemma aim {c d : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hd : 0 < d) :
    ∃ x ∈ Ioo (0 : ℝ) d, wave x = c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / d - Real.arcsin c) / (2 * Real.pi))
  have h := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
  let t := Real.arcsin c + n * (2 * Real.pi)
  have ht : 1 / d < t := by unfold t; linarith
  have hp := lt_trans (by positivity : (0 : ℝ) < 1 / d) ht
  refine ⟨1 / t, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hd).mp ht
  · rw [wave, one_div_one_div]
    exact (Real.sin_add_nat_mul_two_pi _ n).trans (Real.sin_arcsin hc.1 hc.2)

private lemma property : Intermediate wave := by
  intro a b hab c hc
  by_cases h : 0 ∈ Icc a b
  · have bound : c ∈ Icc (-1 : ℝ) 1 :=
      uIcc_subset_Icc (show wave a ∈ Icc (-1 : ℝ) 1 from
        ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
        ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ hc
    rcases lt_or_eq_of_le h.2 with hb | hb
    · obtain ⟨x, hx, e⟩ := aim bound hb
      exact ⟨x, ⟨h.1.trans hx.1.le, hx.2.le⟩, e⟩
    · subst b
      obtain ⟨x, hx, e⟩ := aim (c := -c)
        ⟨by linarith [bound.2], by linarith [bound.1]⟩ (neg_pos.mpr hab)
      refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      rw [wave, div_neg, Real.sin_neg, show Real.sin (1 / x) = -c from e, neg_neg]
  · have cont : ContinuousOn wave (Icc a b) := by
      exact Real.continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id
        (fun x hx e => h (e ▸ hx)))
    rw [← uIcc_of_le hab.le] at cont ⊢
    exact intermediate_value_uIcc cont hc

/-- ana.cont.false-converse.witness. The wave hits every height arbitrarily near zero. -/
theorem counterexample : wave 0 = 0 ∧ Intermediate wave ∧ ¬ ContinuousAt wave 0 ∧
    ∀ c ∈ Icc (-1 : ℝ) 1, ∀ d : ℝ, 0 < d → ∃ x ∈ Ioo 0 d, wave x = c := by
  have hz : wave 0 = 0 := by simp [wave]
  refine ⟨hz, property, ?_, fun _ hc _ hd => aim hc hd⟩
  intro h
  obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.mp h 1 one_pos
  obtain ⟨x, hx, e⟩ := aim (c := 1) (by simp) hd
  have bad := H (x := x) (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2)
  simp [e, hz] at bad

/-- ana.cont.false-converse.witness, closing remark. Finite fibres suffice. -/
theorem finiteFibres {f : ℝ → ℝ} (h : Intermediate f)
    (fin : ∀ c, {x | f x = c}.Finite) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε he
  let S := {y | f y = f x - ε} ∪ {y | f y = f x + ε}
  have away : Sᶜ ∈ 𝓝 x := ((fin _).union (fin _)).isClosed.isOpen_compl.mem_nhds
    (by simp [he.ne']; linarith)
  obtain ⟨d, hd, H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp away
  rw [Real.closedBall_eq_Icc] at H
  refine ⟨d, hd, ?_⟩
  intro y hy
  rw [Real.dist_eq, abs_lt] at hy ⊢
  by_contra bad
  have ne : x ≠ y := by rintro rfl; simp [he, neg_lt_zero.mpr he] at bad
  have iv : uIcc (f x) (f y) ⊆ f '' uIcc x y := by
    rcases ne.lt_or_gt with l | l
    · rw [uIcc_of_le l.le]; exact h _ _ l
    · rw [uIcc_comm, uIcc_comm x, uIcc_of_le l.le]; exact h _ _ l
  have sub : uIcc x y ⊆ Icc (x-d) (x+d) := by
    simp only [uIcc, Icc_subset_Icc_iff min_le_max, le_min_iff, max_le_iff]
    constructor <;> constructor <;> linarith [hy.1, hy.2]
  rw [not_and_or, not_lt, not_lt] at bad
  rcases bad with l | l
  · obtain ⟨z,hz,e⟩ := iv (show f x - ε ∈ uIcc (f x) (f y) from
      mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩))
    exact H (sub hz) (.inl e)
  · obtain ⟨z,hz,e⟩ := iv (show f x + ε ∈ uIcc (f x) (f y) from
      mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩))
    exact H (sub hz) (.inr e)

/-- ana.cont.false-converse.witness. Infinite local fibres and the injective case. -/
theorem remarks :
    (∀ c ∈ Icc (-1 : ℝ) 1, ∀ d : ℝ, 0 < d →
      {x ∈ Ioo (0 : ℝ) d | wave x = c}.Infinite) ∧
    ∀ f : ℝ → ℝ, Intermediate f → Function.Injective f → Continuous f := by
  constructor
  · intro c hc d hd fin
    obtain ⟨x,hx,e⟩ := aim hc hd
    obtain ⟨y,hy,H⟩ := Set.exists_min_image _ id fin ⟨x,hx,e⟩
    obtain ⟨z,hz,g⟩ := aim hc hy.1.1
    exact hz.2.not_ge (H z ⟨⟨hz.1,hz.2.trans hy.1.2⟩,g⟩)
  · intro f h inj
    exact finiteFibres h fun c => Set.Subsingleton.finite
      (fun _ hx _ hy => inj ((show _ = c from hx).trans (Eq.symm hy)))

end Arche.Lessons.ContinuousFunctions.Darboux
