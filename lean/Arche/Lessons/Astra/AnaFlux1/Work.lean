import Mathlib

namespace Arche.Lessons.Astra.AnaFlux1.Work

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An oriented piece uses the derivative within its closed parameter interval,
so no extension across a corner is required. A chain joins matching ends. -/
inductive Walk (U : Set E) (F : E → E) : E → E → ℝ → Prop where
  | arc (a b : ℝ) (γ v : ℝ → E) (inU : MapsTo γ (uIcc a b) U)
      (d : ∀ t ∈ uIcc a b, HasDerivWithinAt γ (v t) (uIcc a b) t)
      (cv : ContinuousOn v (uIcc a b)) :
      Walk U F (γ a) (γ b) (∫ t in a..b, ⟪F (γ t), v t⟫)
  | join {x y z : E} {u w : ℝ} (left : Walk U F x y u) (right : Walk U F y z w) :
      Walk U F x z (u+w)

variable {U : Set E} {F : E → E} {x y : E} {w : ℝ} {f : E → ℝ}

def Potential (U : Set E) (F : E → E) (f : E → ℝ) :=
  ∀ x ∈ U, HasFDerivAt f (innerSL ℝ (F x)) x

def Independent (U : Set E) (F : E → E) :=
  ∀ ⦃x y u w⦄, Walk U F x y u → Walk U F x y w → u = w

def Vanishes (U : Set E) (F : E → E) :=
  ∀ ⦃x w⦄, Walk U F x x w → w = 0

lemma Walk.ends (p : Walk U F x y w) : x ∈ U ∧ y ∈ U := by
  induction p with
  | arc a b γ v h _ _ => exact ⟨h left_mem_uIcc,h right_mem_uIcc⟩
  | join _ _ l r => exact ⟨l.1,r.2⟩

lemma Walk.reverse (p : Walk U F x y w) : Walk U F y x (-w) := by
  induction p with
  | arc a b γ v h d c =>
    rw [← intervalIntegral.integral_symm]
    apply Walk.arc b a γ v <;> rwa [uIcc_comm]
  | join _ _ l r =>
    rw [neg_add_rev]
    exact r.join l

lemma Walk.stay (h : x ∈ U) : Walk U F x x 0 := by
  have p := Walk.arc (U := U) (F := F) 0 1 (fun _ => x) (fun _ => 0)
    (fun _ _ => h) (fun t _ => hasDerivWithinAt_const t _ x) continuousOn_const
  simpa using p

lemma Walk.change (p : Walk U F x y w) (hF : ContinuousOn F U)
    (hf : Potential U F f) : w = f y - f x := by
  induction p with
  | arc a b γ v h d c =>
    have cg : ContinuousOn γ (uIcc a b) := fun t ht => (d t ht).continuousWithinAt
    have D (t) (ht : t ∈ uIcc a b) :
        HasDerivWithinAt (f ∘ γ) ⟪F (γ t),v t⟫ (uIcc a b) t :=
      (hf _ (h ht)).comp_hasDerivWithinAt t (d t ht)
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (f := f ∘ γ) (fun t ht => (D t ht).continuousWithinAt) ?_
      (((hF.comp cg h).inner c).intervalIntegrable)
    intro t ht
    exact ((D t (mem_Icc_of_Ioo ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  | join _ _ l r => rw [l,r]; ring

lemma closed_iff : Vanishes U F ↔ Independent U F := by
  constructor
  · intro h x y u w p q
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h (p.join q.reverse))
  · intro h x w p
    exact h p (.stay p.ends.1)

lemma segment (a b : ℝ) (d : E)
    (h : ∀ t ∈ uIcc a b, x + t • d ∈ U) :
    Walk U F (x + a • d) (x + b • d) (∫ t in a..b, ⟪F (x + t • d),d⟫) := by
  apply Walk.arc a b (fun t => x + t • d) (fun _ => d) h _ continuousOn_const
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  simpa using (((hasDerivAt_id' t).smul_const d).const_add x)

def Changes (U : Set E) (F : E → E) (f : E → ℝ) :=
  ∀ ⦃x y w⦄, Walk U F x y w → w = f y - f x

/-- Choose a walk from a base point to each point of the domain. -/
lemma heights (ne : U.Nonempty) (join : ∀ x ∈ U, ∀ y ∈ U, ∃ w, Walk U F x y w)
    (hi : Independent U F) : ∃ f, Changes U F f := by
  classical
  obtain ⟨p,hp⟩ := ne
  have get (x : E) : ∃ w, x ∈ U → Walk U F p x w := by
    by_cases hx : x ∈ U
    · obtain ⟨w,h⟩ := join _ hp _ hx
      exact ⟨w,fun _ => h⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using get
  refine ⟨f,?_⟩
  intro x y w path
  have e := hi ((hf x path.ends.1).join path) (hf y path.ends.2)
  linarith

/-- The short-segment identity, also for negative increments. -/
lemma increment (hf : Changes U F f) (d : E) (a : ℝ)
    (h : ∀ t ∈ uIcc 0 a, x + t • d ∈ U) :
    f (x+a • d) - f x = ∫ t in (0:ℝ)..a, ⟪F (x+t • d),d⟫ := by
  simpa using (hf (segment 0 a d h)).symm

/-- Uniformly in the direction of the segment, the error after subtracting the
field at the initial point is at most ε times the length. -/
lemma gradient (op : IsOpen U) (hF : ContinuousOn F U) (hf : Changes U F f) :
    Potential U F f := by
  intro x hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have close : ∀ᶠ y in 𝓝 x, y ∈ U ∧ dist (F y) (F x) < ε :=
    (eventually_mem_set.mpr (op.mem_nhds hx)).and
      ((hF.continuousAt (op.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ he))
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp close
  filter_upwards [Metric.ball_mem_nhds (0 : E) hd] with d h
  have hd' : ‖d‖ < δ := by simpa [Metric.mem_ball] using h
  have along (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      x + t • d ∈ U ∧ dist (F (x+t • d)) (F x) < ε := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    rw [uIcc_of_le zero_le_one] at ht
    rw [abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt hd'
  have inU : MapsTo (fun t : ℝ => x+t • d) (uIcc 0 1) U := fun t ht => (along t ht).1
  have cont : ContinuousOn (fun t : ℝ => ⟪F (x+t • d),d⟫) (uIcc 0 1) :=
    (hF.comp (by fun_prop) inU).inner continuousOn_const
  have eq : f (x+d) - f x = ∫ t in (0:ℝ)..1, ⟪F (x+t • d),d⟫ := by
    simpa using increment hf d 1 (x := x) (fun t ht => along t ht |>.1)
  have est : ‖∫ t in (0:ℝ)..1, ⟪F (x+t • d),d⟫ - ⟪F x,d⟫‖ ≤ ε * ‖d‖ * |(1:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [← inner_sub_left,Real.norm_eq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
    rw [← dist_eq_norm]
    exact (along t (uIoc_subset_uIcc ht)).2.le
  rw [intervalIntegral.integral_sub cont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const] at est
  simpa only [sub_zero,one_smul,abs_one,mul_one,eq,innerSL_apply_apply] using est

set_option maxHeartbeats 600000 in
/-- This includes all coordinate directions, and the corresponding partial
derivatives depend continuously on the point. -/
lemma partials (hf : Potential U F f) (hF : ContinuousOn F U) (e : E) :
    ContinuousOn (fun x => ⟪F x,e⟫) U ∧
      ∀ x ∈ U, HasDerivAt (fun t : ℝ => f (x+t • e)) ⟪F x,e⟫ 0 := by
  refine ⟨hF.inner continuousOn_const,?_⟩
  intro x hx
  have d : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x)
  have df : HasFDerivAt f (innerSL ℝ (F x)) (x + (0:ℝ) • e) := by
    simpa using hf x hx
  have hh := df.comp_hasDerivAt 0 d
  simpa only [Function.comp_def,innerSL_apply_apply] using hh

theorem work (op : IsOpen U) (ne : U.Nonempty)
    (join : ∀ x ∈ U, ∀ y ∈ U, ∃ w, Walk U F x y w)
    (hF : ContinuousOn F U) :
    ((∃ f, Potential U F f) ↔ Independent U F) ∧
    (Vanishes U F ↔ Independent U F) ∧
    (∀ f, Potential U F f → Changes U F f) ∧
    (∀ f, Potential U F f → ∀ e : E,
      ContinuousOn (fun x => ⟪F x,e⟫) U ∧
        ∀ x ∈ U, HasDerivAt (fun t : ℝ => f (x+t • e)) ⟪F x,e⟫ 0) ∧
    (∀ f g, Potential U F f → Potential U F g → ∃ c : ℝ, ∀ x ∈ U, g x = f x + c) := by
  refine ⟨⟨?_,?_⟩,closed_iff,?_,fun _ hf => partials hf hF,?_⟩
  · rintro ⟨f,hf⟩ x y u w p q
    exact (p.change hF hf).trans (q.change hF hf).symm
  · intro hi
    obtain ⟨f,hf⟩ := heights ne join hi
    exact ⟨f,gradient op hF hf⟩
  · intro f hf x y w p
    exact p.change hF hf
  · intro f g hf hg
    obtain ⟨p,hp⟩ := ne
    refine ⟨g p - f p,?_⟩
    intro x hx
    obtain ⟨w,path⟩ := join p hp x hx
    linarith [path.change hF hf,path.change hF hg]

end
end Arche.Lessons.Astra.AnaFlux1.Work
