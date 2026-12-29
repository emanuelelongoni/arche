import Mathlib
open MeasureTheory ProbabilityTheory Set
namespace Arche.Lessons.Astra.ProbEvidence4.NoFailures

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : Fin n → Ω → Bool}

def K (X : Fin n → Ω → Bool) (w : Ω) : ℕ :=
  (Finset.univ.filter (fun i => X i w = true)).card

def p (P : Measure Ω) (X : Fin n → Ω → Bool) (k : ℕ) := P.real {w | K X w ≤ k}

lemma meas (hm : ∀ i, Measurable (X i)) : Measurable (K X) := by
  have he : K X = fun w => ∑ i, if X i w = true then (1:ℕ) else 0 := by
    ext w
    simp [K,Finset.sum_boole]
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_eq_fun (hm i) measurable_const) measurable_const measurable_const

lemma valid (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ i, Measurable (X i)) :
    Measurable (fun w => p P X (K X w)) ∧ (∀ k, p P X k ∈ Icc (0:ℝ) 1) ∧
    ∀ u ∈ Icc (0:ℝ) 1, P.real {w | p P X (K X w) ≤ u} ≤ u := by
  refine ⟨(measurable_of_countable (p P X)).comp (meas hm), fun k =>
    ⟨measureReal_nonneg,measureReal_le_one⟩, ?_⟩
  intro u hu
  let D := (Finset.range (n+1)).filter (fun k => p P X k ≤ u)
  have incl (w) (h : p P X (K X w) ≤ u) : K X w ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),h⟩
    simpa [K] using Finset.card_filter_le (s:=Finset.univ) (fun i => X i w = true)
  rcases D.eq_empty_or_nonempty with h|h
  · have he : {w | p P X (K X w) ≤ u} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun w hw => by simpa [h] using incl w hw
    rw [he,measureReal_empty]
    exact hu.1
  · have e := (Finset.mem_filter.mp (D.max'_mem h)).2
    exact (measureReal_mono (show {w | p P X (K X w) ≤ u} ⊆ {w | K X w ≤ D.max' h}
      from fun w hw => D.le_max' _ (incl w hw))).trans e

lemma none (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) {θ : ℝ}
    (ht : ∀ i, P.real {w | X i w = true} = θ) :
    p P X 0 = (1-θ)^n := by
  have e : {w | K X w ≤ 0} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' ({true} : Set Bool)ᶜ := by
    ext w
    simp [K,Finset.filter_eq_empty_iff]
  have h (i : Fin n) : P.real (X i ⁻¹' ({true} : Set Bool)ᶜ) = 1-θ := by
    rw [preimage_compl,probReal_compl_eq_one_sub ((hm i) (measurableSet_singleton _)),← ht i]
    rfl
  rw [p,e,measureReal_def,hi.measure_inter_preimage_eq_mul _
    (sets:=fun _ => ({true} : Set Bool)ᶜ) (fun _ _ => (measurableSet_singleton _).compl),
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def,h]
  simp
variable {α θ : ℝ}

def upper (n : ℕ) (α : ℝ) : ℝ := 1 - α ^ (1 / (n:ℝ))

theorem threshold (hn : 0 < n) (ha : 0 < α) (_ha' : α < 1) (_ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    α < (1-θ)^n ↔ θ < upper n α := by
  rw [upper, lt_sub_comm, one_div, Real.rpow_inv_lt_iff_of_pos ha.le
    (sub_nonneg.mpr ht') (by positivity), Real.rpow_natCast]

theorem endpoints (hn : 0 < n) (ha : 0 < α) (ha' : α < 1) :
    upper n α ∈ Set.Ioo 0 1 := by
  constructor
  · rw [← threshold hn ha ha' le_rfl zero_le_one, sub_zero, one_pow]
    exact ha'
  · exact sub_lt_self 1 (Real.rpow_pos_of_pos ha _)

theorem upper_le (_hn : 0 < n) (ha : 0 < α) :
    upper n α ≤ 1 / (n:ℝ) * Real.log (1/α) := by
  rw [upper, Real.rpow_def_of_pos ha, Real.log_div one_ne_zero ha.ne', Real.log_one]
  linarith [Real.add_one_le_exp (Real.log α * (1/(n:ℝ)))]

theorem log_twenty : Real.log 20 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  calc
    (20:ℝ) < 2.7182818283 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by gcongr; exact Real.exp_one_gt_d9.le
    _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num

theorem rule (hn : 0 < n) : upper n 0.05 < 3/(n:ℝ) := by
  refine (upper_le hn (by norm_num : (0:ℝ) < 0.05)).trans_lt ?_
  rw [show (1:ℝ)/0.05 = 20 by norm_num, one_div, inv_mul_eq_div]
  exact div_lt_div_of_pos_right log_twenty (by positivity)

theorem hundred : upper 100 0.05 ∈ Set.Ioo 0.0295 0.0296 ∧
    (0.98 : ℝ)^100 ∈ Set.Ioo 0.13 0.14 := by
  refine ⟨⟨?_,?_⟩,by norm_num [Set.mem_Ioo]⟩
  · rw [← threshold (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [upper,sub_lt_comm,one_div,
      Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by positivity),Real.rpow_natCast]
    norm_num


def C (P : ℝ → Measure Ω) (X : Fin n → Ω → Bool) (α : ℝ) (k : ℕ) :=
  {θ ∈ Icc (0:ℝ) 1 | α < p (P θ) X k}

theorem certificate (hn : 0 < n) (ha : α ∈ Ioo (0:ℝ) 1) (P : ℝ → Measure Ω)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, IsProbabilityMeasure (P t))
    (hm : ∀ i, Measurable (X i))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, iIndepFun X (P t))
    (ht : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, (P t).real {w | X i w = true} = t) :
    (∀ t ∈ Icc (0:ℝ) 1,
      Measurable (fun w => p (P t) X (K X w)) ∧ (∀ k, p (P t) X k ∈ Icc (0:ℝ) 1) ∧
      (∀ u ∈ Icc (0:ℝ) 1, (P t).real {w | p (P t) X (K X w) ≤ u} ≤ u) ∧
      MeasurableSet {w | t ∈ C P X α (K X w)} ∧
      1 - α ≤ (P t).real {w | t ∈ C P X α (K X w)} ∧ p (P t) X 0 = (1-t)^n) ∧
    C P X α 0 = Ico 0 (upper n α) ∧ upper n α ≤ 1 / (n:ℝ) * Real.log (1/α) ∧
    Real.log 20 < 3 ∧ upper n 0.05 < 3/(n:ℝ) ∧
    (∀ t ∈ C P X 0.05 0, t < 3/(n:ℝ)) ∧
    upper 100 0.05 ∈ Ioo 0.0295 0.0296 ∧ (0.98 : ℝ)^100 ∈ Ioo 0.13 0.14 ∧
    (n = 100 → 0.02 ∈ C P X 0.05 0 ∧ p (P 0.02) X 0 = (0.98:ℝ)^100) := by
  have emptyProb (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : p (P t) X 0 = (1-t)^n := by
    have := hp t h
    exact none hm (hi t h) (ht t h)
  refine ⟨?_,?_,upper_le hn ha.1,log_twenty,rule hn,?_,hundred.1,hundred.2,?_⟩
  · intro t h
    have := hp t h
    obtain ⟨m,r,v⟩ := valid (P t) hm
    have e : {w | t ∈ C P X α (K X w)} = {w | p (P t) X (K X w) ≤ α}ᶜ := by
      ext w
      simp [C,h.1,h.2]
    have ms := measurableSet_le m (measurable_const (a:=α))
    rw [e,probReal_compl_eq_one_sub ms]
    exact ⟨m,r,v,ms.compl,sub_le_sub_left (v α ⟨ha.1.le,ha.2.le⟩) _,emptyProb t h⟩
  · ext t
    constructor
    · rintro ⟨h,h'⟩
      rw [emptyProb t h] at h'
      exact ⟨h.1,(threshold hn ha.1 ha.2 h.1 h.2).mp h'⟩
    · rintro ⟨hl,hu⟩
      have hh : t ≤ 1 := hu.le.trans (sub_le_self _ (Real.rpow_nonneg ha.1.le _))
      exact ⟨⟨hl,hh⟩,by rw [emptyProb t ⟨hl,hh⟩];exact (threshold hn ha.1 ha.2 hl hh).mpr hu⟩
  · rintro t ⟨h,h'⟩
    rw [emptyProb t h] at h'
    exact ((threshold hn (by norm_num) (by norm_num : (0.05:ℝ) < 1) h.1 h.2).mp h').trans
      (rule hn)
  · intro h
    have ht' : (0.02:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have e := emptyProb _ ht'
    conv_rhs at e => rw [h,show (1:ℝ)-0.02 = 0.98 by norm_num]
    exact ⟨⟨ht',by rw [e]; norm_num⟩,e⟩
end
end Arche.Lessons.Astra.ProbEvidence4.NoFailures
