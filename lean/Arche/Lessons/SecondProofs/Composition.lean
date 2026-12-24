import Arche.Lessons.RiemannIntegral.Classes
import Arche.Lessons.SecondProofs.LebesgueCriterion

noncomputable section
namespace Arche.Lessons.SecondProofs.Composition
open Set Filter Topology RiemannIntegral.Defs RiemannIntegral.Classes LebesgueCriterion

/-- Step 1. A continuous function of an integrable function is integrable. -/
lemma stepOne {f g : ℝ → ℝ} (maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf : Integrable f 0 1)
    (hg : ContinuousOn g (Icc 0 1)) : Integrable (g ∘ f) 0 1 := by
  obtain ⟨M,HM⟩ := cb hg one_pos
  have B : Bounded (g ∘ f) 0 1 := ⟨M,fun x hx => HM _ (maps hx)⟩
  refine (lebesgue one_pos B).1.mpr (((lebesgue one_pos hf.1).1.mp hf).mono ?_)
  rintro x ⟨hx,d⟩
  exact ⟨hx,fun c => d ((hg (f x) (maps hx)).comp c maps)⟩

open Classical in
/-- The function with g(0)=0 and g(u)=1 for u ≠ 0. -/
def step (u : ℝ) : ℝ := if u = 0 then 0 else 1

lemma step_limits (u : ℝ) : 0 ≤ step u ∧ step u ≤ 1 := by
  unfold step; split <;> norm_num

/-- The only discontinuity of the step on [0,1] is 0. -/
lemma step_disc : Disc step 0 1 = {0} := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨_,d⟩
    by_contra ne
    refine d (ContinuousAt.continuousWithinAt ?_)
    refine (continuousAt_const (y := (1:ℝ))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds ne] with u hu
    exact (ite_eq_right hu).symm
  · rintro rfl
    refine ⟨left_mem_Icc.mpr zero_le_one,fun c => ?_⟩
    obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp c 1 one_pos
    have m0 : 0 < min (δ/2) 1 := lt_min (half_pos hd) one_pos
    have := H (x := min (δ/2) 1) ⟨m0.le,min_le_right _ _⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos m0]
      linarith [min_le_left (δ/2) 1])
    simp [step, m0.ne'] at this

/-- One point is a null set. -/
lemma point_null (x : ℝ) : Null {x} := by
  intro η hη
  refine ⟨Unit, inferInstance, fun _ => x-η/2, fun _ => x+η/2, fun _ => by linarith, ?_,
    Summable.of_finite, ?_⟩
  · rintro _ rfl
    exact mem_iUnion.mpr ⟨(),by linarith,by linarith⟩
  · simp

lemma step_integrable : Integrable step 0 1 := by
  refine (lebesgue one_pos ⟨1,fun u _ => ?_⟩).1.mpr (step_disc ▸ point_null 0)
  rw [abs_of_nonneg (step_limits u).1]; exact (step_limits u).2

lemma comp_rat (q : ℚ) : step (popcorn q) = 1 := by
  refine ite_eq_right ?_
  rw [ratValue]
  have := q.den_pos
  positivity

lemma comp_irr {x : ℝ} (h : Irrational x) : step (popcorn x) = 0 := by
  rw [irrValue x h]; exact ite_eq_left rfl

/-- Step 2. Each piece contains rational and irrational numbers. -/
lemma sums {a b : ℝ} (p : RiemannIntegral.Defs.Partition a b) :
    lower (step ∘ popcorn) p = 0 ∧ upper (step ∘ popcorn) p = b-a := by
  refine ⟨zeroLower p (fun _ => (step_limits _).1) (fun _ h => comp_irr h), ?_⟩
  induction p with
  | @one x y e =>
    obtain ⟨q,l,r⟩ := exists_rat_btwn e
    have B : Bounded (step ∘ popcorn) x y := ⟨1,fun u _ => by
      rw [Function.comp_apply, abs_of_nonneg (step_limits _).1]; exact (step_limits _).2⟩
    have A := (B.bounds (show (q:ℝ) ∈ Icc x y from ⟨l.le,r.le⟩)).2
    rw [Function.comp_apply, comp_rat] at A
    have E : hi (step ∘ popcorn) x y = 1 :=
      le_antisymm (hi_le e.le fun _ _ => (step_limits _).2) A
    change hi _ x y * _ = _
    rw [E,one_mul]
  | join p q l r => change upper _ p + upper _ q = _; linarith

/-- x.ana.second-proofs.composition.solution. Part (a), and the counterexample for part (b). -/
theorem composition :
    (∀ f g : ℝ → ℝ, MapsTo f (Icc 0 1) (Icc 0 1) → Integrable f 0 1 →
      ContinuousOn g (Icc 0 1) → Integrable (g ∘ f) 0 1) ∧
    ∃ f g : ℝ → ℝ, MapsTo f (Icc 0 1) (Icc 0 1) ∧ Integrable f 0 1 ∧ Integrable g 0 1 ∧
      Disc g 0 1 = {0} ∧
      (∀ p : RiemannIntegral.Defs.Partition 0 1, lower (g ∘ f) p = 0 ∧ upper (g ∘ f) p = 1) ∧
      ¬ Integrable (g ∘ f) 0 1 := by
  have S (p : RiemannIntegral.Defs.Partition 0 1) :
      lower (step ∘ popcorn) p = 0 ∧ upper (step ∘ popcorn) p = 1 := by simpa using sums p
  refine ⟨fun _ _ => stepOne, popcorn, step, fun x _ => limits x, examplePopcorn.2.2.1,
    step_integrable, step_disc, S, fun h => ?_⟩
  obtain ⟨p,hp⟩ := h.2 1 one_pos
  rw [(S p).1,(S p).2] at hp
  linarith

end Arche.Lessons.SecondProofs.Composition
