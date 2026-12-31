import Arche.Lessons.Astra.GeoCurvesCurves1.Branches

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Jump
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.PlaneFlows.Shared Arche.Lessons.Astra.GeoCurvesCurves1.Branches
variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

variable {l r : ℝ}

lemma remainder (p : Closed γ a b) (inj : InjOn γ (Ico a b))
    (al : a < l) (lt : l < τ) (tr : τ < r) (rb : r < b) :
    ∀ᶠ z in 𝓝 (γ τ), z ∉ trace γ a l ∧ z ∉ trace γ r b := by
  have ab := al.trans (lt.trans (tr.trans rb))
  have mt : τ ∈ Ico a b := ⟨(al.trans lt).le, tr.trans rb⟩
  have off : γ τ ∉ trace γ a l ∪ trace γ r b := by
    rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · have eq := inj ⟨ht.1, ht.2.trans_lt (lt.trans mt.2)⟩ mt e
      exact lt.not_ge (eq ▸ ht.2)
    rcases ht.2.eq_or_lt with rfl|h
    · have eq := inj ⟨le_rfl,ab⟩ mt (p.ends.trans e)
      exact (al.trans lt).ne eq
    · have eq := inj ⟨mt.1.trans (tr.le.trans ht.1),h⟩ mt e
      exact tr.not_ge (eq ▸ ht.1)
  have c1 := isCompact_Icc.image_of_continuousOn
    (p.cont.mono (Icc_subset_Icc_right (lt.trans mt.2).le))
  have c2 := isCompact_Icc.image_of_continuousOn
    (p.cont.mono (Icc_subset_Icc_left (mt.1.trans tr.le)))
  filter_upwards [(c1.union c2).isClosed.isOpen_compl.mem_nhds off] with z hz
  exact ⟨fun h => hz (.inl h), fun h => hz (.inr h)⟩

lemma cuts (nz : deriv γ τ ≠ 0) (h : ℝ) (ph : 0 < h) {t : ℝ}
    (axis : ((γ t - γ τ) / deriv γ τ).re = 0 → t = τ) :
    I / deriv γ τ * (γ t - side γ τ h) ∈ slitPlane ∧
    -I / deriv γ τ * (γ t - side γ τ (-h)) ∈ slitPlane := by
  have e (k : ℂ) (s : ℝ) : k / deriv γ τ * (γ t - side γ τ s) =
      k * ((γ t - γ τ) / deriv γ τ - I * s) := by
    unfold side
    field_simp
    ring
  rw [e, e]
  constructor
  · apply mem_slit_up
    intro he
    have := axis (by simpa using he)
    simp [this, ph]
  · apply mem_slit_down
    intro he
    have := axis (by simpa using he)
    simp [this, ph]

set_option maxHeartbeats 540000 in
theorem crossing (p : Closed γ a b) (inj : InjOn γ (Ico a b)) (reg : RegularAt γ a b τ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      side γ τ h ∉ trace γ a b ∧ side γ τ (-h) ∉ trace γ a b ∧
      wind γ a b (side γ τ h) - wind γ a b (side γ τ (-h)) = 1 := by
  obtain ⟨l,r,al,lt,tr,rb,arc,slope⟩ := Local.choose reg
  have lr := lt.trans tr
  have mt : τ ∈ Icc l r := ⟨lt.le,tr.le⟩
  have sl {t} (ht : t ∈ Icc l r) (le : t < τ) :
      ((γ t - γ τ) / deriv γ τ).re < 0 := by
    have bd := (slope t ht τ mt le.le).1
    rw [← neg_sub (γ τ) (γ t), neg_div, neg_re]
    linarith
  have sr {t} (ht : t ∈ Icc l r) (le : τ < t) :
      0 < ((γ t - γ τ) / deriv γ τ).re := by
    linarith [(slope τ mt t ht le.le).1]
  have axis (t) (ht : t ∈ Icc l r) : ((γ t - γ τ) / deriv γ τ).re = 0 → t = τ := by
    intro e
    rcases lt_trichotomy t τ with h|h|h
    · exact absurd e (sl ht h).ne
    · exact h
    · exact absurd e (sr ht h).ne'
  have hl := sl (left_mem_Icc.mpr lr.le) lt
  have hr := sr (right_mem_Icc.mpr lr.le) tr
  have rest := remainder p inj al lt tr rb
  obtain ⟨h1,h2⟩ := rest.self_of_nhds
  have cp : ContinuousAt (branch γ a l r b (I / deriv γ τ)) (γ τ) := by
    apply cont p al lr rb h1 h2
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mem_slit_up fun e => absurd e hl.ne
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mem_slit_up fun e => absurd e hr.ne'
  have cm : ContinuousAt (branch γ a l r b (-I / deriv γ τ)) (γ τ) := by
    apply cont p al lr rb h1 h2
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mem_slit_down fun e => absurd e hl.ne
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mem_slit_down fun e => absurd e hr.ne'
  have tp : Tendsto (side γ τ) (𝓝[>] 0) (𝓝 (γ τ)) := by
    have c : Continuous (side γ τ) := by unfold side; fun_prop
    simpa [side] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have tm : Tendsto (fun h => side γ τ (-h)) (𝓝[>] 0) (𝓝 (γ τ)) := by
    have c : Continuous (fun h => side γ τ (-h)) := by unfold side; fun_prop
    simpa [side] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have gap := (cp.tendsto.comp tp).sub (cm.tendsto.comp tm)
  rw [limitGap hr hl] at gap
  filter_upwards [tp.eventually rest, tm.eventually rest, Metric.tendsto_nhds.mp gap 1 one_pos,
    self_mem_nhdsWithin] with h hp hm hd ph
  obtain ⟨op,ep⟩ := agree p al lr rb arc hp.1 hp.2 (div_ne_zero I_ne_zero reg.2)
    (fun t ht => (cuts reg.2 h ph (axis t ht)).1)
  obtain ⟨om,em⟩ := agree p al lr rb arc hm.1 hm.2 (div_ne_zero (neg_ne_zero.mpr I_ne_zero) reg.2)
    (fun t ht => (cuts reg.2 h ph (axis t ht)).2)
  refine ⟨op,om,discrete (integer p op) (integer p om) ?_⟩
  rw [ep,em]; exact hd
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Jump

