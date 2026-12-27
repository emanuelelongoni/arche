import Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Steps
import Arche.Lessons.ConservationLaws.FalseUnique
import Arche.Lessons.ConservationLaws.EntropyJump
import Arche.Lessons.ConservationLaws.Kruzhkov

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Which

def spread (p : ℝ × ℝ) :=
  if p.1 ≤ -p.2 then -1 else if p.1 ≤ p.2 then p.1/p.2 else 1
def burst (p : ℝ × ℝ) : ℝ :=
  if -(p.2/2) < p.1 ∧ p.1 < 0 then -1 else if 0 < p.1 ∧ p.1 < p.2/2 then 1 else 0

lemma spread_measurable : Measurable spread :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd.neg) measurable_const
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (measurable_fst.div measurable_snd) measurable_const)

lemma spread_mem (p) (hp : p ∈ Upper) : spread p ∈ Icc (-1:ℝ) 1 := by
  have ht : 0 < p.2 := hp
  unfold spread
  split_ifs with h k
  · norm_num
  · rw [mem_Icc,le_div_iff₀ ht,div_le_iff₀ ht]
    constructor <;> linarith
  · norm_num

lemma spread_abs (p) (hp : p ∈ Upper) : |spread p| ≤ 1 := abs_le.mpr (spread_mem p hp)

/- The single-interface argument of ConservationLaws.Pulse, applied at
the two continuous edges of the fan. -/
lemma burgers_convex : StrictConvexOn ℝ univ burgers := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, burgers]
  have h : 0 < a * b * (x - y)^2 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy); positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

/-- Inside an open set `O` that meets one curve, between two pieces `g₁` and `g₂`: if the speed is the
mean of the two values, or the values are equal, and the values do not go up, the entropy inequality holds for the test functions of `O`. -/
lemma curve {g₁ g₂ φ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} {I : Set ℝ} {s : ℝ → ℝ} (hO : IsOpen O)
    (hU : O ⊆ Upper) (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hOI : ∀ p ∈ O, p.2 ∈ I)
    (hcu : ∀ t ∈ I, (s t, t) ∈ O)
    (h₁ : ∀ p ∈ leftOf s O, spread p = g₁ p) (h₂ : ∀ p ∈ rightOf s O, spread p = g₂ p)
    (P₁ : ∀ W, IsOpen W → W ⊆ Upper → (∀ p ∈ W, spread p = g₁ p) → Piece spread g₁ W)
    (P₂ : ∀ W, IsOpen W → W ⊆ Upper → (∀ p ∈ W, spread p = g₂ p) → Piece spread g₂ W)
    (speed : ∀ t ∈ I, HasDerivAt s ((g₁ (s t, t) + g₂ (s t, t)) / 2) t ∨ g₂ (s t, t) = g₁ (s t, t))
    (down : ∀ t ∈ I, g₂ (s t, t) ≤ g₁ (s t, t)) (k : ℝ) (hφ : Test O φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |spread p - k|) (fun p => q burgers (spread p) k) φ := by
  have Q₁ := P₁ _ (isOpen_leftOf hs.continuousOn hO hOI) (leftOf_subset.trans hU) h₁
  have Q₂ := P₂ _ (isOpen_rightOf hs.continuousOn hO hOI) (rightOf_subset.trans hU) h₂
  rw [pair_restrict isOpen_Upper.measurableSet hU hφ]
  refine ((EntropyJump.entropy_jump (um := fun t => g₁ (s t, t)) (up := fun t => g₂ (s t, t))
    burgers_smooth hI hs hO hOI hcu Q₁.contDiffOn Q₂.contDiffOn
    (fun t ht => Q₁.limit (hU (hcu t ht)) rfl) (fun t ht => Q₂.limit (hU (hcu t ht)) rfl) ?_ ?_).2
    burgers_convex).mpr down k φ hφ h0
  · rintro p (hp | hp)
    · exact Q₁.equation p hp
    · exact Q₂.equation p hp
  · intro t ht
    rcases speed t ht with h | h
    · rw [h.deriv]
      simp only [burgers]; ring
    · simp only [h, sub_self, mul_zero]
lemma spread_bound (k : ℝ) : ∃ C, (∀ p ∈ Upper, |(|spread p - k|)| ≤ C) ∧
    ∀ p ∈ Upper, |q burgers (spread p) k| ≤ C := by
  have c : Continuous fun a => q burgers a k :=
    (q_continuous burgers_smooth.continuous).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max (1 + |k|) C, fun p hp => ?_, fun p hp => (hC (spread p) (spread_mem p hp)).trans (le_max_right _ _)⟩
  rw [abs_abs]
  exact ((abs_sub _ _).trans (add_le_add (spread_abs p hp) le_rfl)).trans (le_max_left _ _)

lemma spread_flux_measurable (k : ℝ) : Measurable fun p => q burgers (spread p) k := by
  have c : Continuous fun a => q burgers a k :=
    (q_continuous burgers_smooth.continuous).comp (continuous_id.prodMk continuous_const)
  exact c.measurable.comp spread_measurable

/-- The distance to `k` and its flux pair with the test functions. -/
lemma spread_pairs (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test univ φ) :
    IntegrableOn (fun p => |spread p - k| * dt φ p + q burgers (spread p) k * dx φ p) Upper := by
  obtain ⟨C, bU, bF⟩ := spread_bound k
  obtain ⟨i1, i2⟩ := pair_integrable isOpen_Upper.measurableSet
    (spread_measurable.sub_const k).norm.aestronglyMeasurable (spread_flux_measurable k).aestronglyMeasurable bU bF hφ
  exact i1.add i2

lemma entropy : IsEntropySolution burgers (fun x => if x < 0 then -1 else 1) spread := by
  refine ⟨spread_measurable,⟨1,spread_abs⟩,?_,?_⟩
  · intro k φ hφ h0
    let A := {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < p.2}
    let B := {p : ℝ × ℝ | 0 < p.2 ∧ -p.2 < p.1}
    have oA : IsOpen A := isOpen_Upper.inter (isOpen_lt continuous_fst continuous_snd)
    have oB : IsOpen B := isOpen_Upper.inter (isOpen_lt continuous_snd.neg continuous_fst)
    have c : ∀ c : ℝ, ∀ W, IsOpen W → W ⊆ Upper → (∀ p ∈ W, spread p = c) → Piece spread (fun _ => c) W :=
      fun c W h h' e => Piece.const h h' e
    refine local_global (O := fun i : Bool => if i then A else B) (by intro i; cases i <;> simp [oA,oB])
      ?_ (fun _ h => spread_pairs k h) ?_ hφ h0
    · intro p hp
      have ht : 0 < p.2 := hp
      apply mem_iUnion.mpr
      rcases lt_or_ge p.1 p.2 with h|h
      · exact ⟨true,ht,h⟩
      · exact ⟨false,ht,by linarith⟩
    · intro i ψ hψ hpos
      cases i
      · refine curve (I := Ioi 0) (s := fun t => t) (g₁ := fan) (g₂ := fun _ => 1) oB
          (fun _ h => h.1) isOpen_Ioi contDiffOn_id (fun p hp => hp.1)
          (fun t ht => ⟨ht,neg_lt_self ht⟩) (fun p hp => ?_) (fun p hp => ?_)
          (fun _ => Piece.fan) (c 1)
          (fun t ht => .inr (by simp [fan, (show 0 < t from ht).ne']))
          (fun t ht => by simp [fan,(show 0 < t from ht).ne']) k (hψ.mono inter_subset_left) hpos
        · exact (ite_eq_right hp.1.2.not_ge).trans (ite_eq_left hp.2.le)
        · exact (ite_eq_right hp.1.2.not_ge).trans (ite_eq_right hp.2.not_ge)
      · refine curve (I := Ioi 0) (s := fun t => -t) (g₁ := fun _ => -1) (g₂ := fan) oA
          (fun _ h => h.1) isOpen_Ioi contDiffOn_id.neg (fun p hp => hp.1)
          (fun t ht => ⟨ht,neg_lt_self ht⟩) (fun p hp => ?_) (fun p hp => ?_)
          (c (-1)) (fun _ => Piece.fan)
          (fun t ht => .inr (by simp [fan,(show 0 < t from ht).ne']))
          (fun t ht => by simp [fan,(show 0 < t from ht).ne']) k (hψ.mono inter_subset_left) hpos
        · exact ite_eq_left hp.2.le
        · exact (ite_eq_right hp.2.not_ge).trans (ite_eq_left hp.1.2.le)
  · refine initial_mean (B := 1+1) (c := 2)
      (fun t ht x => (abs_sub _ _).trans (add_le_add (spread_abs _ ht) (by split <;> simp)))
      fun t ht => ⟨Icc (-t) t,measurableSet_Icc,?_,fun x hx => ?_⟩
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · simp only [spread,mem_Icc] at *
      split_ifs <;> grind

lemma not_zero : ¬ burst =ᵐ[volume.restrict Upper] fun _ => 0 := by
  refine FalseUnique.not_ae (O := {p | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < p.2/2}) (isOpen_Upper.inter
    (FalseUnique.o_pos.inter FalseUnique.o_high)) (fun p hp => hp.1)
    ⟨(1/4, 1),by norm_num, by norm_num, by norm_num⟩ fun p hp => ?_
  simp [burst,hp.2.1.not_gt,hp.2.1,hp.2.2]

lemma burst_weak : IsWeakSolution burgers (fun _ => 0) burst := by
  have h : burst =ᵐ[volume.restrict Upper] FalseUnique.three := by
    have xne : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])
    filter_upwards [ae_restrict_of_ae xne,ae_restrict_mem isOpen_Upper.measurableSet] with p hn hp
    have ht : 0 < p.2 := hp
    unfold burst FalseUnique.three
    split_ifs <;> grind
  refine ⟨?_,⟨1,fun p _ => by unfold burst; split_ifs <;> norm_num⟩,fun φ hφ => ?_⟩
  · exact Measurable.ite (FalseUnique.o_low.inter
      (isOpen_lt continuous_fst continuous_const)).measurableSet measurable_const
      (Measurable.ite (FalseUnique.o_pos.inter FalseUnique.o_high).measurableSet
        measurable_const measurable_const)
  · have e := FalseUnique.three_weak.weak φ hφ
    refine Eq.trans ?_ e
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with p hp
    simp only [hp]

open Steps

def RightFuture (s : ℝ → ℝ) (u : ℝ × ℝ → ℝ) := IsEntropySolution burgers s u ∧
    ∀ v, IsEntropySolution burgers s v → v =ᵐ[volume.restrict Upper] u

lemma right {a b : ℝ} {u} (e : IsEntropySolution burgers (start a b) u) :
    RightFuture (start a b) u := by
  refine ⟨e,fun v h => Kruzhkov.unique burgers_smooth ?_ ?_ h e⟩
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  · exact ⟨max |a| |b|,fun x => by unfold start; split <;> simp⟩

theorem certificate :
    ¬ IsEntropySolution burgers (start (-1) 1) (standing (-1) 1) ∧
    RightFuture (start 1 (-1)) (standing 1 (-1)) ∧
    RightFuture (start (-1) 1) spread ∧
    ¬ IsEntropySolution burgers (fun _ => 0) burst ∧
    IsWeakSolution burgers (fun _ => 0) burst ∧
    RightFuture (fun _ => 0) (fun _ => 0) := by
  have z : RightFuture (fun _ => 0) (fun _ => 0) := by
    have H := right ((stationary (a := 0) (b := 0) rfl).mpr le_rfl)
    rw [show standing 0 0 = fun _ => 0 by funext p; simp [standing,start],
      show start 0 0 = fun _ => 0 by funext p; simp [start]] at H
    exact H
  exact ⟨fun e => (by norm_num : ¬(1:ℝ) ≤ -1)
    ((stationary (by norm_num [burgers])).mp e),
    right ((stationary (by norm_num [burgers])).mpr (by norm_num)),
    right entropy,fun h => not_zero (z.2 _ h),burst_weak,z⟩

end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Which
