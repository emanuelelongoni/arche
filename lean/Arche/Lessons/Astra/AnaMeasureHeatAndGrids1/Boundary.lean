import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Limit

/-! The opening heuristic in ana.measure.weak-limit.proof. Cell weights need not be the corresponding cell masses of any probability measure. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Boundary

open Set MeasureTheory Filter Topology Shared
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The valid general conclusion uses the closure. -/
theorem closure_bound [CompactSpace X] [BorelSpace X] [Nonempty X]
    {P : Grid X} {p : Set X → ℝ} (w : Weights P p) :
    ∃ h : ℝ → X, Measurable h ∧ IsProbabilityMeasure (Image.length.map h) ∧
      ∀ n, ∀ A ∈ P.cells n, p A ≤ (Image.length.map h).real (closure A) := by
  obtain ⟨b,r,u,h,q,_,_,_,_,_,hh,near⟩ := Maps.follow w
  refine ⟨h,hh,(Image.push hh).1,fun n A a => ?_⟩
  let : IsProbabilityMeasure Image.length := Image.unit
  have sub : slab p (b n) A ⊆ h ⁻¹' closure A := fun t ht => (near n A a t ht).1
  have e : (Image.length.map h).real (closure A) = Image.length.real (h ⁻¹' closure A) := by
    simp only [Measure.real,Measure.map_apply hh isClosed_closure.measurableSet]
  rw [e,← Image.exact_length w q n A a]
  exact measureReal_mono sub

abbrev I := Set.Icc (0:ℝ) 1

def A (n : ℕ) : Set I := {x | 0 < x.val ∧ x.val < mesh n}

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
lemma mesh_le (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by linarith : 1 ≤ (n:ℝ) + 1) |>.trans_eq (by norm_num)

def centre (n : ℕ) : I := ⟨mesh n / 2,by
  constructor <;> linarith [mesh_pos n,mesh_le n]⟩

lemma ball (n) : Metric.ball (centre n) (mesh n / 2) = A n := by
  ext x
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
  change - (mesh n / 2) < x.val - mesh n / 2 ∧ x.val - mesh n / 2 < mesh n / 2 ↔
    0 < x.val ∧ x.val < mesh n
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- These very pieces occur in the successive cuts from Step 1. -/
lemma actual : ∃ P : Grid I, ∀ n, A n ∈ P.cells n := by
  have nest (n) : Metric.ball (centre (n+1)) (mesh (n+1) / 2) ⊆
      Metric.ball (centre n) (mesh n / 2) := by
    rw [ball,ball]
    intro x hx
    exact ⟨hx.1,hx.2.trans_le (one_div_le_one_div_of_le (by positivity)
      (by push_cast; linarith))⟩
  simpa only [ball] using Balls.first centre nest

def x (i : ℕ) : I := ⟨mesh (i+2), (mesh_pos _).le, mesh_le _⟩

def μ (i : ℕ) : Measure I := Measure.dirac (x i)

lemma to_zero : Tendsto x atTop (𝓝 (0:I)) := by
  rw [tendsto_subtype_rng,Set.Icc.coe_zero]
  have h : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact h.comp (tendsto_add_atTop_nat 2)

lemma weak (k : ℕ → ℕ) (hk : StrictMono k) :
    Weak (μ ∘ k) (Measure.dirac 0) := by
  intro f hf
  simp only [Function.comp_apply,μ,integral_dirac]
  exact (hf.tendsto 0).comp (to_zero.comp hk.tendsto_atTop)

lemma eventual (k : ℕ → ℕ) (hk : StrictMono k) (n) :
    ∀ᶠ i in atTop, μ (k i) (A n) = 1 := by
  apply (eventually_ge_atTop n).mono
  intro i hi
  apply Measure.dirac_apply_of_mem
  refine ⟨mesh_pos _,one_div_lt_one_div_of_lt (by positivity) ?_⟩
  have h : (n : ℝ) ≤ k i := by exact_mod_cast hi.trans (hk.id_le i)
  push_cast
  linarith

lemma missing (n) : Measure.dirac (0:I) (A n) = 0 := by
  have h : (0:I) ∉ A n := by simp [A]
  rw [Measure.dirac_apply,indicator_of_notMem h]

lemma empty : (⋂ n, A n) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y m
  have h := mem_iInter.mp m
  have cv : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (h 0).1.not_ge (ge_of_tendsto' cv (fun n => (h n).2.le))

lemma impossible : ¬ ∃ ν : Measure I, IsProbabilityMeasure ν ∧ ∀ n, ν (A n) = 1 := by
  rintro ⟨ν,hν,h⟩
  have mass : ∀ᵐ y ∂ν, ∀ n, y ∈ A n :=
    ae_all_iff.mpr fun n => (mem_ae_iff_prob_eq_one
      (show MeasurableSet (A n) by rw [← ball]; exact Metric.isOpen_ball.measurableSet)).mpr (h n)
  obtain ⟨y,hy⟩ := mass.exists
  have : y ∈ ⋂ n, A n := mem_iInter.mpr hy
  rw [empty] at this
  exact this

lemma cell_limit (P : Grid I) (pieces : ∀ n, A n ∈ P.cells n) (n) (B) (m : B ∈ P.cells n) :
    Tendsto (fun i => (μ i).real B) atTop (𝓝 (if B = A n then 1 else 0)) := by
  by_cases e : B = A n
  · subst B
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual id strictMono_id n] with i hi
    simp only [Measure.real,id_eq] at hi ⊢
    rw [hi,ENNReal.toReal_one]
  rw [ite_eq_right e]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventual id strictMono_id n] with i hi
  have no : x i ∉ B := by
    intro u
    have v : x i ∈ A n := by
      by_contra v
      change Measure.dirac (x i) (A n) = 1 at hi
      rw [Measure.dirac_apply,indicator_of_notMem v] at hi
      exact zero_ne_one hi
    exact e ((P.split n).unique _ m _ (pieces n) _ u v)
  rw [Measure.real,μ,Measure.dirac_apply,indicator_of_notMem no,ENNReal.toReal_zero]

/-- Every realization by the interval construction lands at zero on the
whole parameter interval. In particular its image law is the weak limit. -/
lemma lands {P : Grid I} {p : Set I → ℝ} {b : ℕ → Set I → ℝ} {h : ℝ → I}
    (pieces : ∀ n, A n ∈ P.cells n) (ones : ∀ n, p (A n) = 1)
    (q : ∀ n, Split (P.cells n) Shared.segment (slab p (b n)))
    (near : ∀ n, ∀ B ∈ P.cells n, ∀ t ∈ slab p (b n) B, h t ∈ closure B) :
    (∀ t ∈ Shared.segment, h t = 0) ∧ Image.length.map h = Measure.dirac 0 := by
  have full (n) : slab p (b n) (A n) = Shared.segment := by
    have inc := (q n).inside _ (pieces n)
    rw [slab,ones] at inc ⊢
    let a := b n (A n)
    have ha : a ∈ Shared.segment := inc ⟨le_rfl,lt_add_one _⟩
    have z : a = 0 := by
      apply le_antisymm _ ha.1
      by_contra! h
      have bad : (1:ℝ) ∈ Shared.segment := inc ⟨ha.2.le,by change 1 < a + 1; linarith⟩
      exact lt_irrefl _ bad.2
    change Ico a (a+1) = _
    rw [z,zero_add]
    rfl
  have all (t) (ht : t ∈ Shared.segment) : h t = 0 := by
    have bd (n) : (h t).val ≤ mesh n := by
      have sub : A n ⊆ {y : I | y.val ≤ mesh n} := fun y hy => hy.2.le
      apply closure_minimal sub (isClosed_le continuous_subtypeVal continuous_const)
      exact near n _ (pieces n) t ((full n).symm ▸ ht)
    have cv : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact Set.Icc.coe_eq_zero.mp (le_antisymm (ge_of_tendsto' cv bd) (h t).property.1)
  have ae : h =ᵐ[Image.length] fun _ => 0 :=
    (ae_restrict_mem measurableSet_Ico).mono all
  refine ⟨all,?_⟩
  rw [Measure.map_congr ae,Measure.map_const,Image.unit.measure_univ,one_smul]

/-- All the weights converge even without extraction, every distinguished
piece has weight 1, and no probability can have those masses. -/
theorem counterexample :
    (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ k : ℕ → ℕ, StrictMono k → Weak (μ ∘ k) (Measure.dirac 0) ∧
      ∀ n, (∀ᶠ i in atTop, μ (k i) (A n) = 1) ∧ Measure.dirac (0:I) (A n) = 0) ∧
    (⋂ n, A n) = ∅ ∧ (¬ ∃ ν : Measure I, IsProbabilityMeasure ν ∧ ∀ n, ν (A n) = 1) ∧
    ∃ (P : Grid I) (p : Set I → ℝ), Weights P p ∧ (∀ n, A n ∈ P.cells n ∧ p (A n) = 1) ∧
      (∀ n, ∀ B ∈ P.cells n, Tendsto (fun i => (μ i).real B) atTop (𝓝 (p B))) ∧
      ∃ (b : ℕ → Set I → ℝ) (h : ℝ → I), Measurable h ∧
        (∀ n, Split (P.cells n) Shared.segment (slab p (b n))) ∧
        (∀ n, ∀ B ∈ P.cells n, ∀ t ∈ slab p (b n) B, h t ∈ closure B) ∧
        (∀ t ∈ Shared.segment, h t = 0) ∧ Image.length.map h = Measure.dirac 0 := by
  have prob (i) : IsProbabilityMeasure (μ i) := Measure.dirac.isProbabilityMeasure
  refine ⟨prob,fun k hk => ⟨weak k hk,fun n => ⟨eventual k hk n,missing n⟩⟩,empty,impossible,?_⟩
  obtain ⟨P,pieces⟩ := actual
  obtain ⟨k,p,hk,w,cv⟩ := Masses.extract P μ prob
  have wt (n) (B) (m : B ∈ P.cells n) : p B = if B = A n then 1 else 0 :=
    tendsto_nhds_unique (cv n B m) ((cell_limit P pieces n B m).comp hk.tendsto_atTop)
  have ones (n) : p (A n) = 1 := by rw [wt n _ (pieces n),ite_eq_left rfl]
  obtain ⟨b,r,u,h,q,_,_,_,_,_,hh,near⟩ := Maps.follow w
  have cl (n) (B) (m : B ∈ P.cells n) (t) (ht : t ∈ slab p (b n) B) := (near n B m t ht).1
  refine ⟨P,p,w,fun n => ⟨pieces n,ones n⟩,?_,b,h,hh,q,cl,lands pieces ones q cl⟩
  intro n B m
  rw [wt n B m]
  exact cell_limit P pieces n B m

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Boundary
