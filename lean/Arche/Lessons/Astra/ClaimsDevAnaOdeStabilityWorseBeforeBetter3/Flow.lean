import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Flow

open Set Real Filter Topology
open Shared
open scoped NNReal

private lemma prod {a b c d R : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (hac : |a - c| ≤ R) (hbd : |b - d| ≤ R) : |a*b-c*d| ≤ 2*R := by
  calc
    _ = |a*(b-d) + (a-c)*d| := by ring_nf
    _ ≤ |a*(b-d)| + |(a-c)*d| := abs_add_le _ _
    _ ≤ 1*R + R*1 := by rw [abs_mul,abs_mul]; gcongr; exact (abs_nonneg _).trans hac
    _ = _ := by ring

variable {b : ℝ → ℝ} {M t : ℝ}

private def K (M : ℝ) : ℝ≥0 := ⟨4 + 2 * |M|, by positivity⟩

private lemma lip (h : |b t| ≤ M) : LipschitzWith (K M) (angle b t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have s := abs_sin_sub_sin_le x y
  have c := abs_cos_sub_cos_le x y
  unfold angle
  rw [show sin x ^ 2 - sin x * cos x + b t * cos x ^ 2 -
      (sin y ^ 2 - sin y * cos y + b t * cos y ^ 2) =
      (sin x*sin x - sin y*sin y) - (sin x*cos x - sin y*cos y) +
      b t * (cos x*cos x - cos y*cos y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have h' := mul_le_mul (h.trans (le_abs_self M))
    (prod (abs_cos_le_one x) (abs_cos_le_one y) c c) (abs_nonneg _) (abs_nonneg _)
  apply (add_le_add (abs_sub ..) h').trans
  change _ ≤ (4 + 2 * |M|) * |x-y|
  linarith [prod (abs_sin_le_one x) (abs_sin_le_one y) s s,
    prod (abs_sin_le_one x) (abs_cos_le_one y) s c]

private lemma bound (h : |b t| ≤ M) (x : ℝ) : ‖angle b t x‖ ≤ 2 + |M| := by
  have p (a d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) : |a*d| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hd (abs_nonneg _) zero_le_one).trans (by norm_num)
  rw [angle, Real.norm_eq_abs, sq, sq]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add (abs_sub ..) (mul_le_mul (h.trans (le_abs_self M))
    (p _ _ (abs_cos_le_one x) (abs_cos_le_one x)) (abs_nonneg _) (abs_nonneg _))).trans
  linarith [p _ _ (abs_sin_le_one x) (abs_sin_le_one x),
    p _ _ (abs_sin_le_one x) (abs_cos_le_one x)]


private lemma bounded (hb : Continuous b) (l r : ℝ) :
    ∃ M, ∀ t ∈ Icc l r, |b t| ≤ M := by
  simpa only [Real.norm_eq_abs] using
    (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hb.continuousOn

private lemma finite (hb : Continuous b) (x : ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ u : ℝ → ℝ, u 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt u (angle b t (u t)) t := by
  obtain ⟨M, hM⟩ := bounded hb (-T) T
  let L : ℝ≥0 := ⟨2 + |M|, by positivity⟩
  let a : ℝ≥0 := ⟨L*T, by positivity⟩
  let o : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have pic : IsPicardLindelof (angle b) o x a 0 L (K M) := by
    refine ⟨fun t ht => (lip (hM t ht)).lipschitzOnWith, ?_,
      fun t ht z _ => bound (hM t ht) z, ?_⟩
    · intro z _
      unfold angle
      fun_prop
    · simp [o, a]; exact le_rfl
  obtain ⟨u, h0, du⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨u,h0,fun t ht =>
    (du t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma global (hb : Continuous b) (x : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = x ∧ ∀ t, HasDerivAt u (angle b t (u t)) t := by
  choose v init deriv using fun T : ℝ => finite hb x (|T|+1) (by positivity)
  have agree (T R s : ℝ) (h : |s| < |T|+1) (h' : |s| < |R|+1) : v T s = v R s := by
    let r := min (|T|+1) (|R|+1)
    have hs : |s| < r := lt_min h h'
    have hr : 0 < r := (abs_nonneg s).trans_lt hs
    obtain ⟨M, hM⟩ := bounded hb (-r) r
    obtain ⟨q,hq,hqr⟩ := exists_between hs
    have hq0 := (abs_nonneg s).trans_lt hq
    have e (A : ℝ) (ha : r ≤ |A|+1) (t : ℝ) (ht : t ∈ Icc (-q) q) :=
      deriv A t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ODE_solution_unique_of_mem_Icc (s := fun _ => univ)
      (fun t ht => (lip (hM t ⟨by linarith [ht.1],by linarith [ht.2]⟩)).lipschitzOnWith)
      (show (0:ℝ) ∈ Ioo (-q) q from ⟨neg_lt_zero.mpr hq0,hq0⟩)
      (fun t ht => (e T (min_le_left _ _) t ht).continuousAt.continuousWithinAt)
      (fun t ht => e T (min_le_left _ _) t (Ioo_subset_Icc_self ht)) (fun _ _ => trivial)
      (fun t ht => (e R (min_le_right _ _) t ht).continuousAt.continuousWithinAt)
      (fun t ht => e R (min_le_right _ _) t (Ioo_subset_Icc_self ht)) (fun _ _ => trivial)
      ((init T).trans (init R).symm) (abs_le.mp hq.le)
  refine ⟨fun t => v t t, init 0, fun t => ?_⟩
  apply (deriv t t (abs_lt.mp (by linarith))).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (show |t| < |t|+1 by linarith))] with s hs
  exact agree s t s (by linarith) hs


private lemma transformed (b : ℝ → ℝ) (t x : ℝ) :
    1 / (1 + x ^ 2) * rhs b t x = angle b t (arctan x) := by
  have h : sin (arctan x) = x * cos (arctan x) := by
    rw [sin_arctan, cos_arctan]; ring
  unfold angle rhs
  rw [h, mul_pow, mul_assoc x (cos _) (cos _), ← sq (cos _), cos_sq_arctan]
  ring

theorem exists_flow (b : ℝ → ℝ) (hb : Continuous b) : ∃ u, Shared.Flow b u := by
  choose v init deriv using global hb
  have cont (x : ℝ) : Continuous (v x) := continuous_iff_continuousAt.mpr
    fun t => (deriv x t).continuousAt
  refine ⟨fun x => v (arctan x), fun _ => init _,
    fun _ t _ => (deriv _ t).hasDerivWithinAt, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨M,hM⟩ := bounded hb 0 t
    let C : ℝ≥0 := ⟨exp ((K M : ℝ)*t), by positivity⟩
    have h : LipschitzWith C (fun x => v x t) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have e := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
        (fun s hs => (lip (hM s (Ico_subset_Icc_self hs))).lipschitzOnWith)
        (cont x).continuousOn (fun s _ => (deriv x s).hasDerivWithinAt) (fun _ _ => trivial)
        (cont y).continuousOn (fun s _ => (deriv y s).hasDerivWithinAt) (fun _ _ => trivial)
        (show dist (v x 0) (v y 0) ≤ dist x y by rw [init,init]) t (right_mem_Icc.mpr ht)
      rw [sub_zero,mul_comm (dist x y)] at e
      exact e
    exact h.continuous.comp continuous_arctan
  · intro t ht x y hxy
    change v (arctan x) t < v (arctan y) t
    by_contra! h
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (show 0 ≤ t from ht)
      ((cont (arctan x)).sub (cont (arctan y))).continuousOn
      (show (0:ℝ) ∈ Icc ((v (arctan x) - v (arctan y)) 0)
          ((v (arctan x) - v (arctan y)) t) by
        simp only [Pi.sub_apply, init, mem_Icc, sub_nonpos, sub_nonneg]
        exact ⟨(arctan_strictMono hxy).le,h⟩)
    obtain ⟨M,hM⟩ := bounded hb 0 s
    have e := ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun z hz => (lip (hM z (Ioc_subset_Icc_self hz))).lipschitzOnWith)
      (cont (arctan x)).continuousOn (fun z _ => (deriv _ z).hasDerivWithinAt) (fun _ _ => trivial)
      (cont (arctan y)).continuousOn (fun z _ => (deriv _ z).hasDerivWithinAt) (fun _ _ => trivial)
      (sub_eq_zero.mp eq) (left_mem_Icc.mpr hs.1)
    rw [init,init] at e
    exact (arctan_strictMono hxy).ne e
  · intro x T _ dx
    obtain ⟨M,hM⟩ := bounded hb 0 T
    have d (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt (fun t => arctan (x t))
        (angle b s (arctan (x s))) (Icc 0 T) s := by
      rw [← transformed]
      exact (dx s hs).arctan
    have eq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun s hs => (lip (hM s (Ico_subset_Icc_self hs))).lipschitzOnWith)
      (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
      (fun _ _ => trivial) (cont (arctan (x 0))).continuousOn
      (fun s _ => (deriv _ s).hasDerivWithinAt) (fun _ _ => trivial)
      (init (arctan (x 0))).symm
    exact fun _ ht => eq ht

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Flow

