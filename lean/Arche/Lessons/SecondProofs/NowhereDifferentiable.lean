import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Arche.Lessons.SecondProofs.Landau

noncomputable section
namespace Arche.Lessons.SecondProofs.NowhereDifferentiable
open Set Filter Topology

abbrev I := Icc (0:ℝ) 1
/-- The continuous functions on [0,1] with the distance max |f-g|. -/
abbrev E := C(I, ℝ)

/-- Differentiability at a point of [0,1], within [0,1]. -/
def DiffAt (f : E) (x : I) : Prop :=
  DifferentiableWithinAt ℝ (IccExtend zero_le_one f) (Icc 0 1) x

/-- Banach's sets: at some point all chords have a slope of at most n. -/
def S (n : ℕ) : Set E := {f | ∃ x : I, ∀ y : I, |f y - f x| ≤ n * |(y:ℝ) - x|}

lemma apply_le (f g : E) (x : I) : |f x - g x| ≤ dist f g := by
  rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist x

/-- Step 1. A function with a derivative at one point lies in some S n. -/
lemma stepOne (f : E) (x : I) (h : DiffAt f x) : ∃ n, f ∈ S n := by
  obtain ⟨d,hd⟩ : ∃ d, HasDerivWithinAt (IccExtend zero_le_one f) d (Icc 0 1) x :=
    ⟨_, h.hasDerivWithinAt⟩
  have o := (hasDerivWithinAt_iff_isLittleO.mp hd).def one_pos
  obtain ⟨δ,D,H⟩ := Metric.mem_nhdsWithin_iff.mp o
  have near (y : I) (hy : |(y:ℝ)-x| < δ) : |f y - f x| ≤ (|d|+1) * |(y:ℝ)-x| := by
    have k := H ⟨by rwa [Metric.mem_ball, Real.dist_eq], y.2⟩
    simp only [mem_ofPred_eq, IccExtend_val, Real.norm_eq_abs, smul_eq_mul, one_mul] at k
    have := abs_add_le (f y - f x - ((y:ℝ)-x)*d) (((y:ℝ)-x)*d)
    rw [sub_add_cancel, abs_mul] at this
    linarith
  obtain ⟨n,hn⟩ := exists_nat_ge (max (|d|+1) (2*‖f‖/δ))
  refine ⟨n, x, fun y => ?_⟩
  rcases lt_or_ge |(y:ℝ)-x| δ with k|k
  · exact (near y k).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hn) (abs_nonneg _))
  · have a : |f y - f x| ≤ 2*‖f‖ := by
      have u := f.norm_coe_le_norm y
      have v := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at u v
      linarith [abs_sub (f y) (f x)]
    have b := (div_le_iff₀ D).mp ((le_max_right _ _).trans hn)
    exact a.trans (b.trans (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n)))

/-- Step 2. The set S n is closed: pass to a convergent subsequence of the points. -/
lemma stepTwo (n : ℕ) : IsClosed (S n) := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  choose z hz using hu
  obtain ⟨x,_,φ,mono,hx⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (z k))
  refine ⟨x, fun y => ?_⟩
  have hu' := hf.comp mono.tendsto_atTop
  have bound (k : ℕ) : |f y - f x| ≤
      2 * dist f (u (φ k)) + n * |(y:ℝ) - z (φ k)| + |f (z (φ k)) - f x| := by
    have a := apply_le f (u (φ k)) y
    have b := hz (φ k) y
    have c := apply_le f (u (φ k)) (z (φ k))
    rw [abs_sub_comm] at c
    have e : f y - f x = (f y - u (φ k) y) + (u (φ k) y - u (φ k) (z (φ k))) +
        (u (φ k) (z (φ k)) - f (z (φ k))) + (f (z (φ k)) - f x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_add_three (f y - u (φ k) y) (u (φ k) y - u (φ k) (z (φ k)))
        (u (φ k) (z (φ k)) - f (z (φ k)))]
  have l1 : Tendsto (fun k => dist f (u (φ k))) atTop (𝓝 0) := by
    simpa [dist_comm] using (tendsto_iff_dist_tendsto_zero.mp hu')
  have l2 : Tendsto (fun k => |(y:ℝ) - z (φ k)|) atTop (𝓝 |(y:ℝ)-x|) :=
    (tendsto_const_nhds.sub ((continuous_subtypeVal.tendsto x).comp hx)).abs
  have l3 : Tendsto (fun k => |f (z (φ k)) - f x|) atTop (𝓝 0) := by
    simpa using (((f.continuous.tendsto x).comp hx).sub_const (f x)).abs
  have l := ((l1.const_mul 2).add (l2.const_mul (n:ℝ))).add l3
  simp only [mul_zero, zero_add, add_zero] at l
  exact ge_of_tendsto' l bound

/-- The distance from u to the nearest integer. -/
def s (u : ℝ) : ℝ := |u - round u|

lemma s_cont : Continuous s := by
  have : s = fun u : ℝ => ‖(u : UnitAddCircle)‖ := by
    funext u; exact UnitAddCircle.norm_eq.symm
  rw [this]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

lemma s_up {k : ℤ} {u : ℝ} (l : (k:ℝ) ≤ u) (r : u ≤ k + 1/2) : s u = u - k := by
  have f : Int.fract u = u - k := Int.fract_eq_iff.mpr ⟨by linarith, by linarith, k, by ring⟩
  rw [s, abs_sub_round_eq_min, f]
  exact min_eq_left (by linarith)

lemma s_down {k : ℤ} {u : ℝ} (l : (k:ℝ) + 1/2 ≤ u) (r : u ≤ k + 1) : s u = k + 1 - u := by
  rcases r.eq_or_lt with rfl|r
  · have := s_up (k := k+1) (u := k+1) (by push_cast; rfl) (by push_cast; linarith)
    rw [this]; push_cast; ring
  have f : Int.fract u = u - k := Int.fract_eq_iff.mpr ⟨by linarith, by linarith, k, by ring⟩
  rw [s, abs_sub_round_eq_min, f, min_eq_right (by linarith)]
  ring

/-- On each half-unit piece the function s is linear with the slope 1 or -1. -/
lemma s_piece (j : ℤ) {u v : ℝ} (hu : u ∈ Icc ((j:ℝ)/2) ((j+1)/2))
    (hv : v ∈ Icc ((j:ℝ)/2) ((j+1)/2)) : |s v - s u| = |v-u| := by
  obtain ⟨k,rfl|rfl⟩ := Int.even_or_odd' j <;> push_cast at hu hv
  · rw [s_up (k := k) (by linarith [hv.1]) (by linarith [hv.2]),
      s_up (k := k) (by linarith [hu.1]) (by linarith [hu.2])]
    congr 1; ring
  · rw [s_down (k := k) (by linarith [hv.1]) (by linarith [hv.2]),
      s_down (k := k) (by linarith [hu.1]) (by linarith [hu.2]), abs_sub_comm v u]
    congr 1; ring

/-- For x in [0,1] another point y of [0,1] lies in the same of the 2K pieces. -/
lemma other {K : ℕ} (hK : 1 ≤ K) (x : I) :
    ∃ y : I, y ≠ x ∧ |s (K*y) - s (K*x)| = K * |(y:ℝ)-x| := by
  have K0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have Kp : (0:ℝ) < K := by linarith
  obtain ⟨j,j0,j1,hj⟩ : ∃ j : ℤ, 0 ≤ j ∧ j + 1 ≤ 2*K ∧
      (K*x:ℝ) ∈ Icc ((j:ℝ)/2) ((j+1)/2) := by
    rcases x.2.2.eq_or_lt with h|h
    · exact ⟨2*K-1, by omega, by omega, by rw [h]; push_cast; constructor <;> linarith⟩
    · refine ⟨⌊(2*K*x:ℝ)⌋, Int.floor_nonneg.mpr (by have := x.2.1; positivity), ?_, ?_⟩
      · rw [Int.add_one_le_iff, Int.floor_lt]
        push_cast
        nlinarith
      · have a := Int.floor_le (2*K*x:ℝ)
        have b := Int.lt_floor_add_one (2*K*x:ℝ)
        constructor <;> linarith
  have j0' : (0:ℝ) ≤ j := by exact_mod_cast j0
  have j1' : (j:ℝ)+1 ≤ 2*K := by exact_mod_cast j1
  obtain ⟨v,hv,ne⟩ : ∃ v ∈ Icc ((j:ℝ)/2) ((j+1)/2), v ≠ K*x := by
    by_cases h : (j:ℝ)/2 = K*x
    · exact ⟨(j+1)/2, ⟨by linarith, le_rfl⟩, by rw [← h]; intro k; linarith⟩
    · exact ⟨j/2, ⟨le_rfl, by linarith⟩, h⟩
  have e : (K:ℝ)*(v/K) = v := mul_div_cancel₀ _ Kp.ne'
  refine ⟨⟨v/K, div_nonneg (by linarith [hv.1]) Kp.le,
    (div_le_one Kp).mpr (by linarith [hv.2])⟩, fun h => ne ?_, ?_⟩
  · rw [← h]; exact e.symm
  · change |s (K*(v/K)) - s (K*x)| = K*|v/K - x|
    rw [e, s_piece j hj hv, ← abs_of_pos Kp, ← abs_mul, abs_of_pos Kp, mul_sub, e]

/-- Step 3. The set S n contains no ball: add a steep saw to a polynomial. -/
lemma stepThree (n : ℕ) (f : E) {ε : ℝ} (he : 0 < ε) : ∃ g : E, dist f g ≤ ε ∧ g ∉ S n := by
  obtain ⟨p,hp⟩ := Landau.weierstrass.1 (IccExtend zero_le_one f)
    (f.continuous.Icc_extend').continuousOn (ε/2) (half_pos he)
  obtain ⟨L,hL⟩ : ∃ L : ℝ, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |p.eval y - p.eval x| ≤ L*|y-x| := by
    obtain ⟨L,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0:ℝ) 1) (p.derivative.continuous.continuousOn)
    refine ⟨L, fun x hx y hy => ?_⟩
    exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => p.eval t) (fun t _ => (p.hasDerivAt t).hasDerivWithinAt) h hx hy
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 ((L+n)/ε))
  have K1 : 1 ≤ K := by exact_mod_cast ((le_max_left _ _).trans_lt hK).le
  have steep : L + n < ε*K := by
    have := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hK)
    linarith
  let g : E := ⟨fun x => p.eval (x:ℝ) + ε * s (K*x), by
    exact (p.continuous.comp continuous_subtypeVal).add
      (continuous_const.mul (s_cont.comp (continuous_const.mul continuous_subtypeVal)))⟩
  refine ⟨g, (ContinuousMap.dist_le he.le).mpr fun x => ?_, ?_⟩
  · have a := hp x x.2
    rw [IccExtend_val] at a
    have b : s (K*x) ≤ 1/2 := abs_sub_round _
    have c : 0 ≤ s (K*x) := abs_nonneg _
    rw [Real.dist_eq]
    change |f x - (p.eval (x:ℝ) + ε * s (K*x))| ≤ ε
    rw [← sub_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg he.le c)]
    nlinarith
  · rintro ⟨x,hx⟩
    obtain ⟨y,ne,hy⟩ := other K1 x
    have pos : 0 < |(y:ℝ)-x| := abs_pos.mpr (sub_ne_zero.mpr fun h => ne (Subtype.ext h))
    have a := hx y
    have b := hL x x.2 y y.2
    have e : ε * (s (K*y) - s (K*x)) = (g y - g x) - (p.eval (y:ℝ) - p.eval (x:ℝ)) := by
      change _ = (p.eval (y:ℝ) + ε*s (K*y) - (p.eval (x:ℝ) + ε*s (K*x))) - _
      ring
    have c := abs_sub (g y - g x) (p.eval (y:ℝ) - p.eval (x:ℝ))
    rw [← e, abs_mul, abs_of_pos he, hy] at c
    nlinarith

/-- Step 4, part (b). Baire's theorem in the closed ball around f. -/
lemma stepFour (f : E) {ε : ℝ} (he : 0 < ε) : ∃ g : E, dist f g ≤ ε ∧ ∀ n, g ∉ S n := by
  by_contra! cover
  let B : Set E := Metric.closedBall f ε
  have cl : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := cl.completeSpace_coe
  have : Nonempty B := ⟨⟨f, Metric.mem_closedBall_self he.le⟩⟩
  obtain ⟨n,g,hg⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n => ((↑) : B → E) ⁻¹' S n) (fun n => (stepTwo n).preimage continuous_subtypeVal) (by
      refine eq_univ_of_forall fun h => mem_iUnion.mpr ?_
      exact cover h (by rw [dist_comm]; exact h.2))
  obtain ⟨r',R',H'⟩ := Metric.isOpen_iff.mp isOpen_interior g hg
  let r := min r' ε
  have R : 0 < r := lt_min R' he
  have rε : r ≤ ε := min_le_right _ _
  have H (h : E) (hB : dist h f ≤ ε) (hr : dist h g < r) : h ∈ S n :=
    interior_subset (s := ((↑) : B → E) ⁻¹' S n) (H' (show (⟨h,hB⟩ : B) ∈ Metric.ball g r' from
      hr.trans_le (min_le_left _ _)))
  have gB : ‖f - g‖ ≤ ε := by rw [← dist_eq_norm, dist_comm]; exact g.2
  let c := r/(2*ε)
  have c0 : 0 < c := by positivity
  have cε : c*ε = r/2 := by unfold c; field_simp
  have c1 : c ≤ 1 := by unfold c; rw [div_le_one (by positivity)]; linarith
  let g' : E := g + c • (f - g)
  have d1 : dist g' g ≤ r/2 := by
    rw [dist_eq_norm, show g' - g = c • (f - (g:E)) by simp [g'], norm_smul, Real.norm_eq_abs,
      abs_of_pos c0, ← cε]
    exact mul_le_mul_of_nonneg_left gB c0.le
  have d2 : dist g' f ≤ ε - r/2 := by
    rw [dist_comm, dist_eq_norm, show f - g' = (1-c) • (f - (g:E)) by simp only [g']; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← cε]
    calc (1-c)*‖f - (g:E)‖ ≤ (1-c)*ε := mul_le_mul_of_nonneg_left gB (by linarith)
      _ = _ := by ring
  obtain ⟨h,near,out⟩ := stepThree n g' (ε := r/4) (by linarith)
  rw [dist_comm] at near
  exact out (H h (by linarith [dist_triangle h g' f]) (by linarith [dist_triangle h g' g]))

/-- ana.second-proofs.nowhere.proof, both parts. Banach's proof with Baire's theorem. -/
theorem nowhere :
    (∃ A : ℕ → Set E, (∀ n, IsClosed (A n)) ∧
      (∀ n f r, 0 < r → ¬ Metric.ball f r ⊆ A n) ∧
      ∀ f : E, (∃ x, DiffAt f x) → ∃ n, f ∈ A n) ∧
    ∀ (f : E) (ε : ℝ), 0 < ε → ∃ g : E, dist f g ≤ ε ∧ ∀ x, ¬ DiffAt g x := by
  refine ⟨⟨S, stepTwo, fun n f r hr sub => ?_, fun f ⟨x,hx⟩ => stepOne f x hx⟩, fun f ε he => ?_⟩
  · obtain ⟨g,near,out⟩ := stepThree n f (half_pos hr)
    exact out (sub (by rw [Metric.mem_ball, dist_comm]; linarith))
  · obtain ⟨g,near,out⟩ := stepFour f he
    exact ⟨g, near, fun x hx => (stepOne g x hx).elim out⟩

end Arche.Lessons.SecondProofs.NowhereDifferentiable
