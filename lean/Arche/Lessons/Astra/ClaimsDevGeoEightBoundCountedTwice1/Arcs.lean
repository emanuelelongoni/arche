import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Arcs
open MeasureTheory Metric Set Filter
noncomputable section
variable {L : ℝ} [hL : Fact (0 < L)] {N : ℕ}

def arc (p : AddCircle L) := closedBall p (1/2)

private lemma lift (t p : AddCircle L) :
    ∃ x : ℝ, (x : AddCircle L) = t-p ∧ |x| = dist t p := by
  let x := AddCircle.equivIco L (-(L/2)) (t-p)
  have ex : (x.val : AddCircle L) = t-p := by simp [x]
  refine ⟨x.val, ex, ?_⟩
  rw [dist_eq_norm, ← ex]
  apply ((AddCircle.norm_coe_eq_abs_iff L hL.out.ne').2 _).symm
  rw [abs_of_pos hL.out]
  obtain ⟨hl, hr⟩ := x.property
  exact abs_le.mpr ⟨hl, by linarith⟩

private lemma lens (hl : 2 ≤ L) (p q : AddCircle L) (h : dist p q < 1) :
    ∃ m : AddCircle L, ball p (1/2) ∩ ball q (1/2) = ball m ((1-dist p q)/2) := by
  obtain ⟨d, ed, hd⟩ := lift p q
  let m := q + (↑(d/2) : AddCircle L)
  have dm : dist m q = dist p q / 2 := by
    rw [dist_eq_norm, show m - q = ↑(d/2) by simp [m],
      (AddCircle.norm_coe_eq_abs_iff L hL.out.ne').2, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), hd]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), hd, abs_of_pos hL.out]
    linarith
  have pm : dist p m = dist p q / 2 := by
    rw [dist_eq_norm, show p - m = m - q by
      have : (↑(d/2) : AddCircle L) + ↑(d/2) = p-q := by
        rw [← AddCircle.coe_add, add_halves, ed]
      unfold m
      rw [eq_sub_iff_add_eq] at this
      rw [← this]; abel, ← dist_eq_norm, dm]
  refine ⟨m, ?_⟩
  ext t
  simp only [mem_inter_iff, mem_ball]
  constructor
  · rintro ⟨htp, htq⟩
    obtain ⟨u, eu, hu⟩ := lift t p
    obtain ⟨v, ev, hv⟩ := lift t q
    have hu' := abs_lt.mp (hu.trans_lt htp)
    have hv' := abs_lt.mp (hv.trans_lt htq)
    have hd' := abs_lt.mp (hd.trans_lt h)
    have e : v-u = d := by
      apply AddCircle.injOn_coe_Ico L (-1)
      · constructor <;> linarith
      · constructor <;> linarith
      · rw [AddCircle.coe_sub, eu, ev, ed]; abel
    have small : |v - d/2| < (1-dist p q)/2 := by
      rw [← hd]
      rcases le_total 0 d with hd0|hd0
      · rw [abs_of_nonneg hd0]; apply abs_lt.mpr; constructor <;> linarith
      · rw [abs_of_nonpos hd0]; apply abs_lt.mpr; constructor <;> linarith
    rw [dist_eq_norm, show t - m = ↑(v-d/2) by rw [AddCircle.coe_sub, ev]; unfold m; abel,
      (AddCircle.norm_coe_eq_abs_iff L hL.out.ne').2]
    · exact small
    rw [abs_of_pos hL.out]
    linarith [dist_nonneg (x := p) (y := q)]
  · intro ht
    constructor
    · linarith [dist_triangle t m p, dist_comm m p]
    · linarith [dist_triangle t m q]

def tent (d : ℝ) := max 0 (1-d)

lemma overlap (hl : 2 ≤ L) (p q : AddCircle L) :
    volume.real (arc p ∩ arc q) = tent (dist p q) := by
  unfold arc tent Measure.real
  rw [measure_congr (ae_eq_set_inter AddCircle.closedBall_ae_eq_ball
    AddCircle.closedBall_ae_eq_ball)]
  by_cases h : dist p q < 1
  · obtain ⟨m, hm⟩ := lens hl p q h
    rw [hm, measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall,
      min_eq_right (by linarith [dist_nonneg (x := p) (y := q)]),
      ENNReal.toReal_ofReal (by linarith), max_eq_right (by linarith)]
    ring
  · have he : ball p (1/2) ∩ ball q (1/2) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hp,hq⟩
      rw [mem_ball, dist_comm] at hp
      rw [mem_ball] at hq
      linarith [dist_triangle p x q]
    rw [he, measure_empty, ENNReal.toReal_zero, max_eq_left (by linarith)]

variable (p : Fin N → AddCircle L)

def count (t : AddCircle L) : ℝ := ∑ i, (arc (p i)).indicator (fun _ => (1:ℝ)) t

def pairs : ℝ := ∑ i, ∑ j, tent (dist (p i) (p j))

def packed : Prop := ∀ i j, i ≠ j → volume.real (arc (p i) ∩ arc (p j)) = 0

private lemma first (hl : 2 ≤ L) :
    Integrable (count p) ∧ (∫ t, count p t) = N := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable ((arc (p i)).indicator (fun _ => (1:ℝ))) :=
    (integrable_const _).indicator measurableSet_closedBall
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  have hv (i : Fin N) : volume.real (arc (p i)) = 1 := by
    simpa [tent] using overlap hl (p i) (p i)
  unfold count
  rw [integral_finsetSum _ hi]
  have hw (i : Fin N) : (∫ t, (arc (p i)).indicator (fun _ => (1:ℝ)) t) = 1 := by
    rw [integral_indicator_const _ (show MeasurableSet (arc (p i)) from measurableSet_closedBall), hv, one_smul]
  simp_rw [hw]
  simp

private lemma second (hl : 2 ≤ L) :
    Integrable (fun t => count p t ^ 2) ∧ (∫ t, count p t ^ 2) = pairs p := by
  let g (i j : Fin N) := (arc (p i) ∩ arc (p j)).indicator (fun _ => (1:ℝ))
  have hg (i j : Fin N) (_ : j ∈ Finset.univ) : Integrable (g i j) :=
    (integrable_const _).indicator (measurableSet_closedBall.inter measurableSet_closedBall)
  have he (t : AddCircle L) : count p t ^ 2 = ∑ i, ∑ j, g i j t := by
    rw [count, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : t ∈ arc (p i) <;> by_cases hj : t ∈ arc (p j) <;> simp [g, hi, hj]
  have hi (i : Fin N) (_ : i ∈ Finset.univ) : Integrable (fun t => ∑ j, g i j t) :=
    integrable_finsetSum _ (hg i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hg i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [integral_indicator_const _ (show MeasurableSet (arc (p i) ∩ arc (p j)) from
    measurableSet_closedBall.inter measurableSet_closedBall),
    smul_eq_mul, mul_one, overlap hl]

private lemma variance (hl : 2 ≤ L) (a : ℝ) :
    Integrable (fun t => (count p t - a)^2) ∧
    (∫ t, (count p t - a)^2) = pairs p - 2*a*N + L*a^2 := by
  obtain ⟨h₁,e₁⟩ := first p hl
  obtain ⟨h₂,e₂⟩ := second p hl
  have h := h₁.const_mul (2*a)
  simp_rw [show ∀ x : ℝ, (x-a)^2 = x^2 - 2*a*x + a^2 from fun x => by ring]
  refine ⟨(h₂.sub h).add (integrable_const _), ?_⟩
  rw [integral_add (show Integrable (fun t => count p t ^ 2 - 2*a*count p t) from h₂.sub h) (integrable_const (a^2)), integral_sub h₂ h,
    e₂, integral_const_mul, e₁, integral_const, smul_eq_mul,
    Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le]

private lemma diagonal (hl : 2 ≤ L) (hp : packed p) : pairs p = N := by
  have e (i : Fin N) : ∑ j, tent (dist (p i) (p j)) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [tent]
    · intro j _ hj
      rw [← overlap hl, hp i j (Ne.symm hj)]
    · simp
  simp [pairs, e]

theorem m1 (hl : 2 ≤ L) :
    (∀ x y : AddCircle L, volume.real (arc x ∩ arc y) = tent (dist x y)) ∧
    pairs p = (∫ t, count p t ^ 2) ∧ (N:ℝ)^2/L ≤ pairs p ∧
    (packed p → pairs p = N ∧ (N:ℝ) ≤ L) := by
  have h : (N:ℝ)^2/L ≤ pairs p := by
    have e := (variance p hl (N/L)).2
    have hpos : 0 < L := hL.out
    have hn : 0 ≤ pairs p - 2*(N/L)*N + L*(N/L)^2 :=
      e ▸ integral_nonneg (fun _ => sq_nonneg _)
    have he : pairs p - 2*(N/L)*N + L*(N/L)^2 = pairs p - (N:ℝ)^2/L := by
      field_simp
      ring
    exact sub_nonneg.mp (he ▸ hn)
  refine ⟨overlap hl, (second p hl).2.symm, h, fun hp => ⟨diagonal p hl hp, ?_⟩⟩
  rw [diagonal p hl hp, div_le_iff₀ hL.out] at h
  nlinarith [hL.out]

private lemma cover (hl : 2 ≤ L) (hp : packed p) (e : (N:ℝ) = L) :
    ∀ t, ∃ i, t ∈ arc (p i) := by
  obtain ⟨hi, hv⟩ := variance p hl 1
  rw [diagonal p hl hp, e] at hv
  have hz : (fun t => (count p t - 1)^2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp (hv.trans (by ring))
  have hd : Dense (⋃ i, arc (p i)) := by
    apply Measure.dense_of_ae (p := fun t => t ∈ ⋃ i, arc (p i)) (μ := volume)
    filter_upwards [hz] with t ht
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    have hc : count p t = 0 := Finset.sum_eq_zero fun i _ => indicator_of_notMem (hn i) _
    change (count p t - 1)^2 = 0 at ht
    norm_num [hc] at ht
  have hc : IsClosed (⋃ i, arc (p i)) := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  intro t
  exact mem_iUnion.mp (show t ∈ ⋃ i, arc (p i) from hc.closure_eq ▸ hd t)

private lemma finitelyMany (hl : 2 ≤ L) (hp : packed p) (e : (N:ℝ) = L) :
    {t | ¬ ∃! i, t ∈ arc (p i)}.Finite := by
  let ends := ⋃ i, {p i + (↑((1:ℝ)/2) : AddCircle L), p i + (↑(-((1:ℝ)/2)) : AddCircle L)}
  have hf : ends.Finite := finite_iUnion fun _ => toFinite _
  apply hf.subset
  intro t ht
  by_contra hn
  have inside (i : Fin N) (hi : t ∈ arc (p i)) : dist t (p i) < 1/2 := by
    refine lt_of_le_of_ne (mem_closedBall.mp hi) ?_
    intro h
    obtain ⟨u, hu, he⟩ := lift t (p i)
    apply hn
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [h] at he
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp he with rfl | rfl
    · exact Or.inl (sub_eq_iff_eq_add'.mp hu.symm)
    · exact Or.inr (sub_eq_iff_eq_add'.mp hu.symm)
  obtain ⟨i, hi⟩ := cover p hl hp e t
  apply ht
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  have hh := hp j i hji
  rw [overlap hl, tent] at hh
  have hle := (le_max_right (0:ℝ) (1-dist (p j) (p i))).trans hh.le
  linarith [inside i hi, inside j hj, dist_triangle (p j) t (p i), dist_comm (p j) t]

local instance : Fact (0 < (6:ℝ)) := ⟨by norm_num⟩

theorem m4 (q : Fin 6 → AddCircle (6:ℝ)) (hq : packed q) :
    {t | ¬ ∃! i, t ∈ arc (q i)}.Finite :=
  finitelyMany q (by norm_num) hq (by norm_num)

end
end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Arcs
