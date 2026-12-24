import Mathlib
import Arche.Lessons.RiemannIntegral.Classes
open Set Filter intervalIntegral
open scoped Topology
namespace Arche.Lessons.RiemannIntegral.Tests
noncomputable section
open Finset Arche.Lessons.RiemannIntegral.Defs
def term (f : ℝ → ℝ) (n : ℕ) := f (n+1)
def area (f : ℝ → ℝ) (n : ℕ) := integral f 1 (n+1)
def gap (f : ℝ → ℝ) (n : ℕ) := (∑ k ∈ Finset.range (n+1), term f k) - area f n

/-- ana.integral.integral-test.proof with index n representing n+1. -/
theorem test {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1)) (pos : ∀ x ≥ 1, 0 ≤ f x) :
    Antitone (gap f) ∧ (∀ n, term f n ≤ gap f n ∧ gap f n ∈ Icc 0 (f 1)) ∧
    (∃ L ∈ Icc 0 (f 1), Tendsto (gap f) atTop (𝓝 L)) ∧
    (Summable (term f) ↔ ∃ M, ∀ n, |area f n| ≤ M) := by
  have int {a b : ℝ} (ha : 1 ≤ a) (hb : a < b) : Integrable f a b := by
    have m : MonotoneOn (fun x => -f x) (Icc a b) := fun _ hx _ hy hxy =>
      neg_le_neg (hf (ha.trans hx.1) (ha.trans hy.1) hxy)
    simpa using (Rules.scale (Classes.increasing hb m) (-1)).1
  have bound {a b : ℝ} (ha : 1 ≤ a) (hb : a < b) :
      f b * (b-a) ≤ integral f a b ∧ integral f a b ≤ f a * (b-a) := by
    obtain ⟨l,r⟩ := enclosure (int ha hb).1 (.one hb)
    have m := sub_nonneg.mpr hb.le
    exact ⟨(mul_le_mul_of_nonneg_right (le_lo (f := f) hb.le
      (fun _ hx => hf (ha.trans hx.1) (ha.trans hb.le) hx.2)) m).trans l,
      r.trans (mul_le_mul_of_nonneg_right (hi_le (f := f) hb.le
        (fun _ hx => hf ha (ha.trans hx.1) hx.1)) m)⟩
  have cell (a : ℝ) (ha : 1 ≤ a) :
      f (a+1) ≤ integral f a (a+1) ∧ integral f a (a+1) ≤ f a := by
    simpa using bound ha (show a < a+1 by linarith)
  have split (a : ℝ) (ha : 1 ≤ a) :
      integral f 1 (a+1) = integral f 1 a + integral f a (a+1) := by
    rcases ha.eq_or_lt with rfl|lt
    · simp
    have i := int le_rfl (show 1 < a+1 by linarith)
    exact (Rules.splitAtPoint lt (by linarith) i.1).2 i
  have nn (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have step (n : ℕ) : gap f (n+1) ≤ gap f n ∧
      gap f n - term f n + term f (n+1) ≤ gap f (n+1) := by
    have e := split _ (nn n)
    obtain ⟨l,r⟩ := cell _ (nn n)
    unfold gap area
    rw [sum_range_succ _ (n+1)]
    simp only [term,Nat.cast_succ]
    constructor <;> linarith
  have anti := antitone_nat_of_succ_le (fun n => (step n).1)
  have start : gap f 0 = f 1 := by simp [gap,area,term]
  have low (n : ℕ) : term f n ≤ gap f n := by
    induction n with
    | zero => simp [start,term]
    | succ n => linarith [(step n).2]
  have pn (n : ℕ) : 0 ≤ term f n := pos _ (nn n)
  have bounds (n : ℕ) : gap f n ∈ Icc 0 (f 1) :=
    ⟨(pn n).trans (low n),(anti (Nat.zero_le n)).trans_eq start⟩
  have lim := tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨n,rfl⟩; exact (bounds n).1⟩
  refine ⟨anti,fun n => ⟨low n,bounds n⟩,⟨_,isClosed_Icc.mem_of_tendsto lim
    (Eventually.of_forall bounds),lim⟩,?_⟩
  constructor
  · intro s
    refine ⟨∑' i, term f i,?_⟩
    intro n
    have na : 0 ≤ area f n := by
      unfold area
      rcases (nn n).eq_or_lt with e|e
      · rw [← e,integral_self]
      exact (mul_nonneg (pos _ e.le) (sub_nonneg.mpr e.le)).trans (bound le_rfl e).1
    rw [abs_of_nonneg na]
    exact (sub_nonneg.mp (bounds n).1).trans (s.sum_le_tsum _ (fun i _ => pn i))
  · rintro ⟨M,hM⟩
    apply summable_of_sum_range_le pn (c := max 0 (M + f 1))
    rintro (_|n)
    · simp
    apply le_trans _ (le_max_right _ _)
    have h := (bounds n).2
    unfold gap at h
    linarith [show area f n ≤ M from le_trans (le_abs_self _) (hM n)]

/-- ana.integral.integral-test.proof, the harmonic specialization. -/
theorem harmonicLimit :
    ∃ L ∈ Icc (0:ℝ) 1, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range (n+1), 1/((k:ℝ)+1)) - Real.log (n+1)) atTop (𝓝 L) := by
  have h : AntitoneOn (fun x : ℝ => 1/x) (Ici 1) :=
    fun x hx _ _ hxy => one_div_le_one_div_of_le (lt_of_lt_of_le one_pos hx) hxy
  obtain ⟨L,hL,lim⟩ := (test h (fun x hx => by exact one_div_nonneg.mpr (by linarith))).2.2.1
  refine ⟨L,by simpa using hL,lim.congr' (Eventually.of_forall fun n => ?_)⟩
  have le : 1 ≤ (n:ℝ)+1 := by simp
  have nz : ∀ t ∈ uIcc (1:ℝ) (n+1), t ≠ 0 := by
    rw [uIcc_of_le le]; exact fun t ht => ne_of_gt (one_pos.trans_le ht.1)
  have e := integral_eq_sub_of_hasDerivAt (fun t ht => Real.hasDerivAt_log (nz t ht))
    (continuousOn_id.inv₀ nz).intervalIntegrable
  have c : ContinuousOn (fun t : ℝ => 1/t) (Icc 1 (n+1)) :=
    continuousOn_const.div continuousOn_id (fun _ ht => ne_of_gt (one_pos.trans_le ht.1))
  unfold gap area
  rw [Classes.bridge le c]
  simp [term,e]
end
open Real
noncomputable def num (x : ℝ) := x^4*(1-x)^4
noncomputable def ratio (x : ℝ) := num x / (1+x^2)

lemma division (x : ℝ) : ratio x = x^6-4*x^5+5*x^4-4*x^2+4-4/(1+x^2) := by
  have expand : num x = x^8-4*x^7+6*x^6-4*x^5+x^4 := by unfold num; ring
  rw [ratio,expand]
  field_simp
  ring

lemma ir : (∫ x in (0:ℝ)..1, ratio x) = 22/7 - π := by
  let F := fun x : ℝ => x^7/7 - 4*x^6/6 + 5*x^5/5 - 4*x^3/3 + 4*x - 4*arctan x
  have d (x : ℝ) : HasDerivAt F (ratio x) x := by
    have h := hasDerivAt_id' x
    have p := ((h.pow 7).div_const 7).sub (((h.pow 6).const_mul 4).div_const 6)
    have q := (p.add (((h.pow 5).const_mul 5).div_const 5)).sub (((h.pow 3).const_mul 4).div_const 3)
    rw [division]
    convert (q.add (h.const_mul 4)).sub ((hasDerivAt_arctan x).const_mul 4) using 1
    norm_num
    ring
  have c : Continuous ratio := by unfold ratio num; fun_prop (disch := intro x; positivity)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable _ _)]
  norm_num [F,arctan_one]
  ring

lemma inum : (∫ x in (0:ℝ)..1, num x) = 1/630 := by
  let F := fun x : ℝ => x^9/9 - 4*x^8/8 + 6*x^7/7 - 4*x^6/6 + x^5/5
  have d (x : ℝ) : HasDerivAt F (num x) x := by
    have h := hasDerivAt_id' x
    have p := ((h.pow 9).div_const 9).sub (((h.pow 8).const_mul 4).div_const 8)
    have q := (p.add (((h.pow 7).const_mul 6).div_const 7)).sub (((h.pow 6).const_mul 4).div_const 6)
    convert q.add ((h.pow 5).div_const 5) using 1
    norm_num [num]
    ring
  have c : Continuous num := by unfold num; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable _ _)]
  norm_num [F]

/-- ana.integral.eg-twenty-two-sevenths -/
theorem piBounds :
    (∫ x in (0:ℝ)..1, ratio x) = 22/7 - π ∧ (∫ x in (0:ℝ)..1, num x) = 1/630 ∧
    π < 22/7 ∧ 22/7-1/630 ≤ π ∧ π ≤ 22/7-1/1260 ∧ 3.1412 < π ∧ π < 3.1421 := by
  have i : IntervalIntegrable ratio MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by unfold ratio num; fun_prop (disch := intro x; positivity)) _ _
  have j : IntervalIntegrable num MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by unfold num; fun_prop) _ _
  have p := intervalIntegral_pos_of_pos_on i (fun x hx => by
    have := hx.1
    have := sub_pos.mpr hx.2
    unfold ratio num
    positivity) zero_lt_one
  have low := integral_mono_on zero_le_one (j.const_mul (1/2:ℝ)) i (fun x hx => by
    change 1/2 * num x ≤ num x / (1+x^2)
    rw [le_div_iff₀ (by positivity)]
    have b : 1+x^2 ≤ 2 := by nlinarith [hx.1,hx.2]
    have n : 0 ≤ num x := by unfold num; positivity
    nlinarith)
  have high := integral_mono_on zero_le_one i j (fun x _ => by
    unfold ratio
    exact div_le_self (by unfold num; positivity) (by nlinarith [sq_nonneg x]))
  rw [integral_const_mul,inum,ir] at low
  rw [inum,ir] at high
  rw [ir] at p
  exact ⟨ir,inum,by linarith,by linarith,by linarith,by linarith,by linarith⟩
end Arche.Lessons.RiemannIntegral.Tests
