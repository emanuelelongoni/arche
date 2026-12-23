import Mathlib
import Arche.Lessons.Contractions.Gronwall
noncomputable section
open Set Filter MeasureTheory Metric Function Topology
namespace Arche.Lessons.Contractions.Picard

open Gronwall
variable {a b L : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma integratePower (a t L D : ℝ) (n : ℕ) :
    (∫ s in a..t, L * ((L*(s-a))^n / n.factorial * D)) =
      (L*(t-a))^(n+1) / (n+1).factorial * D := by
  simp only [mul_pow, div_eq_mul_inv, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^n), integral_pow,
    sub_self, zero_pow (Nat.succ_ne_zero _), Nat.factorial_succ]
  push_cast
  simp only [mul_inv_rev]
  ring

-- The two integral operators use exactly the same induction in the sup metric.
theorem power {B : Type*} [MetricSpace B] [CompleteSpace B] [Nonempty B]
    (hab : a ≤ b) (hl : 0 ≤ L) (T : C(Icc a b,B) → C(Icc a b,B))
    (step : ∀ x y t, dist (T x t) (T y t) ≤
      ∫ s in a..t.val, L * dist (x (projIcc a b hab s)) (y (projIcc a b hab s))) :
    ∃! x, IsFixedPt T x := by
  have est : ∀ n : ℕ, ∀ x y : C(Icc a b,B), ∀ t : Icc a b,
      dist (T^[n] x t) (T^[n] y t) ≤ (L*(t.val-a))^n / n.factorial * dist x y := by
    intro n
    induction n with
    | zero =>
      intro x y t
      simpa using (ContinuousMap.dist_apply_le_dist (f := x) (g := y) t)
    | succ n ih =>
      intro x y t
      rw [iterate_succ_apply', iterate_succ_apply', ← integratePower]
      apply (step _ _ _).trans
      apply intervalIntegral.integral_mono_on t.property.1
      · exact (continuous_const.mul (((T^[n] x).continuous.comp continuous_projIcc).dist
          ((T^[n] y).continuous.comp continuous_projIcc))).intervalIntegrable _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro s hs
        apply mul_le_mul_of_nonneg_left _ hl
        have h : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
        rw [projIcc_of_mem hab h]
        exact ih x y ⟨s,h⟩
  obtain ⟨n, hn, _⟩ := (((FloorSemiring.tendsto_pow_div_factorial_atTop
    (L*(b-a))).eventually (gt_mem_nhds zero_lt_one)).and (eventually_gt_atTop 0)).exists
  have nn := sub_nonneg.mpr hab
  let k : NNReal := ⟨(L*(b-a))^n / n.factorial, by positivity⟩
  have con : ContractingWith k T^[n] := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun x y =>
      (ContinuousMap.dist_le (by positivity)).mpr fun t => (est n x y t).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hl (sub_nonneg.mpr t.property.1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) hl) n)
      (by positivity)) dist_nonneg
  let _ : Nonempty C(Icc a b,B) := ⟨ContinuousMap.const _ (Classical.arbitrary B)⟩
  exact ⟨_, con.isFixedPt_fixedPoint_iterate, fun _ h => con.fixedPoint_unique (h.iterate n)⟩

def motion (a b : ℝ) (p : E) (r : ℝ) (F : ℝ × E → E) (x : ℝ → E) :=
  MapsTo x (Icc a b) (closedBall p r) ∧ x a = p ∧
  ∀ t ∈ Icc a b, HasDerivWithinAt x (F (t,x t)) (Icc a b) t

lemma equation {p : E} {r : ℝ} {F : ℝ × E → E} {x : ℝ → E} (hab : a ≤ b)
    (cf : ContinuousOn F (Icc a b ×ˢ closedBall p r))
    (mx : MapsTo x (Icc a b) (closedBall p r)) :
    motion a b p r F x ↔ ContinuousOn x (Icc a b) ∧
      ∀ t ∈ Icc a b, x t = p + ∫ s in a..t, F (s,x s) := by
  have cont : ContinuousOn x (Icc a b) → ContinuousOn (fun s => F (s,x s)) (Icc a b) :=
    fun cx => cf.comp (continuousOn_id.prodMk cx) (fun _ hs => ⟨hs,mx hs⟩)
  constructor
  · rintro ⟨_,hx,dx⟩
    have cx : ContinuousOn x (Icc a b) := fun s hs => (dx s hs).continuousWithinAt
    refine ⟨cx, fun t ht => ?_⟩
    rw [recover (cont cx) dx ht,hx,add_sub_cancel]
  · rintro ⟨cx,h⟩
    exact ⟨mx, by simpa using h a (left_mem_Icc.mpr hab), fun t ht =>
      ((primitive (cont cx) ht).const_add p).congr h (h t ht)⟩

lemma vectorBound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : ℝ → V} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ‖∫ s in a..b, f s‖ ≤ ∫ s in a..b, ‖f s‖ := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  let w := ∫ s in Ioc a b, f s
  have i := hf.1
  have h : ‖w‖ ^ 2 ≤ ‖w‖ * ∫ s in Ioc a b, ‖f s‖ := by
    calc
      _ = ∫ s in Ioc a b, inner ℝ w (f s) := by
        rw [integral_inner i]
        exact (real_inner_self_eq_norm_sq w).symm
      _ ≤ ∫ s in Ioc a b, ‖w‖ * ‖f s‖ := integral_mono (i.const_inner w)
        (i.norm.const_mul _) (fun s => real_inner_le_norm w (f s))
      _ = _ := integral_const_mul _ _
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hz | hp
  · rw [← hz]
    exact integral_nonneg (fun _ => norm_nonneg _)
  · rw [sq] at h
    exact le_of_mul_le_mul_left h hp

/-- ana.contract.picard.proof. Uniqueness means equality on the entire time interval. -/
theorem picard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c r M : ℝ} (p : E) (hc : 0 < c) (hr : 0 < r) (hm : 0 < M)
    (hl : 0 ≤ L) {F : ℝ × E → E}
    (cf : ContinuousOn F (Icc a (a+c) ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a (a+c), ∀ z ∈ closedBall p r, ‖F (t,z)‖ ≤ M)
    (lip : ∀ t ∈ Icc a (a+c), ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r,
      ‖F (t,z)-F (t,w)‖ ≤ L*‖z-w‖) :
    let b := a + min c (r/M)
    ∃ x, motion a b p r F x ∧ ∀ y, motion a b p r F y → EqOn y x (Icc a b) := by
  intro b
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have sub : Icc a b ⊆ Icc a (a+c) := Icc_subset_Icc le_rfl (by unfold b; gcongr; exact min_le_left _ _)
  have cf' := cf.mono (Set.prod_mono sub (Subset.refl _))
  let B := closedBall p r
  let _ : Nonempty B := ⟨⟨p, mem_closedBall_self hr.le⟩⟩
  let _ : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let val := fun (x : C(Icc a b,B)) (s : ℝ) => (x (projIcc a b hab s)).val
  have cv : ∀ x, Continuous (val x) := fun x =>
    continuous_subtypeVal.comp (x.continuous.comp continuous_projIcc)
  let f := fun x s => F (s,val x s)
  have cg : ∀ x, ContinuousOn (f x) (Icc a b) := fun x =>
    cf'.comp (continuousOn_id.prodMk (cv x).continuousOn)
      (fun s hs => ⟨hs,(x (projIcc a b hab s)).property⟩)
  let G := fun x t => p + ∫ s in a..t, f x s
  have stays : ∀ x t, t ∈ Icc a b → G x t ∈ B := by
    intro x t ht
    rw [show B = closedBall p r from rfl, mem_closedBall, dist_eq_norm]
    unfold G
    rw [add_sub_cancel_left]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm, ← le_div_iff₀ hm]
      exact (sub_le_iff_le_add'.mpr ht.2).trans (min_le_right _ _)
    · rw [uIoc_of_le ht.1]
      exact fun s hs => bd s (sub ⟨hs.1.le,hs.2.trans ht.2⟩) _ (x (projIcc a b hab s)).property
  let T : C(Icc a b,B) → C(Icc a b,B) := fun x =>
    ⟨fun t => ⟨G x t, stays x t t.property⟩, Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn (G x) (Icc a b) from
        fun t ht => ((primitive (cg x) ht).const_add p).continuousWithinAt)) _⟩
  have step : ∀ x y t, dist (T x t) (T y t) ≤
      ∫ s in a..t.val, L * dist (x (projIcc a b hab s)) (y (projIcc a b hab s)) := by
    intro x y t
    change dist (G x t) (G y t) ≤ _
    unfold G
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      (integ (cg x) t.property) (integ (cg y) t.property)]
    apply (vectorBound t.property.1 ((integ (cg x) t.property).sub (integ (cg y) t.property))).trans
    apply intervalIntegral.integral_mono_on t.property.1 (integ ((cg x).sub (cg y)).norm t.property)
      ((continuous_const.mul ((x.continuous.comp continuous_projIcc).dist
        (y.continuous.comp continuous_projIcc))).intervalIntegrable _ _)
    intro s hs
    change ‖f x s - f y s‖ ≤ L * dist (val x s) (val y s)
    rw [dist_eq_norm]
    exact lip s (sub ⟨hs.1,hs.2.trans t.property.2⟩) _ (x _).property _ (y _).property
  obtain ⟨x,hx,uniq⟩ := power hab hl T step
  refine ⟨val x, (equation hab cf' (fun s _ => (x _).property)).mpr
    ⟨(cv x).continuousOn, ?_⟩, ?_⟩
  · intro t ht
    change val x t = G x t
    exact (show val x t = (x ⟨t,ht⟩).val by simp [val,projIcc_of_mem hab ht]).trans
      (congrArg (fun z : C(Icc a b,B) => (z ⟨t,ht⟩).val) hx.symm)
  · intro y hy
    obtain ⟨cy,eq⟩ := (equation hab cf' hy.1).mp hy
    let z : C(Icc a b,B) := ⟨fun t => ⟨y t,hy.1 t.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp cy).subtype_mk _⟩
    have ez : EqOn y (val z) (Icc a b) := by
      intro t ht
      simp [val,projIcc_of_mem hab ht]
      rfl
    have hz : IsFixedPt T z := by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      change G z t = y t
      rw [eq t t.property]
      apply congrArg (p + ·)
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le t.property.1]
      intro s hs
      simp [f, ← ez (show s ∈ Icc a b from ⟨hs.1,hs.2.trans t.property.2⟩)]
    rwa [uniq z hz] at ez

/-- ana.contract.picard.proof. The iterates in the exponential example. -/
theorem partialSums (n : ℕ) (t : ℝ) :
    ((fun x : ℝ → ℝ => fun u => 1 + ∫ s in (0:ℝ)..u, x s)^[n] (fun _ => 1)) t =
      ∑ i ∈ Finset.range (n+1), t^i / i.factorial := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    simp only [ih]
    rw [intervalIntegral.integral_finsetSum (s := Finset.range (n+1)) (f := fun (i : ℕ) (s : ℝ) => s^i / (i.factorial : ℝ))
      (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _),
      Finset.sum_range_succ' (fun i => t^i / (i.factorial : ℝ)) (n+1), add_comm]
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simpa using integratePower 0 t 1 1 i

end Arche.Lessons.Contractions.Picard
