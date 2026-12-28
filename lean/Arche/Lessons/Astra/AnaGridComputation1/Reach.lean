import Mathlib
namespace Arche.Lessons.Astra.AnaGridComputation1.Reach
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped ContDiff

def step (p q : ℕ) (a : ℤ → ℝ) (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  ∑ m ∈ Finset.Icc (-(p : ℤ)) (q : ℤ), a m * v (x - m*h)

lemma localize (p q : ℕ) (a : ℤ → ℝ) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (f g : ℝ → ℝ) (x : ℝ)
    (eg : EqOn f g (Icc (x - q*(n*h)) (x + p*(n*h)))) :
    (step p q a h)^[n] f x = (step p q a h)^[n] g x := by
  induction n generalizing x with
  | zero => exact eg (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hm
    have l : -(p : ℝ) ≤ m := by exact_mod_cast hl
    have r : (m : ℝ) ≤ q := by exact_mod_cast hr
    congr 1
    apply ih
    intro y hy
    apply eg
    simp only [mem_Icc, Nat.cast_succ] at hy ⊢
    constructor
    · linarith [mul_le_mul_of_nonneg_right r hh.le]
    · linarith [mul_le_mul_of_nonneg_right l hh.le]

lemma bump (s : Set ℝ) (hs : IsClosed s) (y : ℝ) (hy : y ∉ s) :
    ∃ f : ℝ → ℝ, EqOn f 0 s ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
      0 ≤ f ∧ f y = 1 := by
  obtain ⟨f,ht,hc,hd,hr,e⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (hs.isOpen_compl.mem_nhds (show y ∈ sᶜ from hy))
  refine ⟨f, ?_, hc, hd, fun z => (hr (mem_range_self z)).1, e⟩
  intro z hz
  exact show f z = 0 from by_contra fun ne => ht (subset_tsupport f ne) hz

lemma vanish (p q : ℕ) (a : ℤ → ℝ) (h : ℝ) (n : ℕ) :
    (step p q a h)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; ext; simp [step]

theorem certificate (p q : ℕ) (a : ℝ → ℤ → ℝ) (L c : ℝ) (hl : 0 < L) :
    (∀ h : ℝ, 0 < h → ∀ (n : ℕ) (x : ℝ) (f g : ℝ → ℝ),
      EqOn f g (Icc (x - q/L*(n*(L*h))) (x + p/L*(n*(L*h)))) →
      (step p q (a h) h)^[n] f x = (step p q (a h) h)^[n] g x) ∧
    (∀ x t : ℝ, 0 < t →
      (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        Tendsto (fun n : ℕ => let h := t/(n*L); (step p q (a h) h)^[n] f x)
          atTop (𝓝 (f (x-c*t)))) → -(p : ℝ) ≤ c*L ∧ c*L ≤ q) := by
  constructor
  · intro h hh n x f g e
    apply localize p q _ h hh
    rw [show (q:ℝ)/L*(n*(L*h)) = q*(n*h) by field_simp,
      show (p:ℝ)/L*(n*(L*h)) = p*(n*h) by field_simp] at e
    exact e
  intro x t ht conv
  have mem : x-c*t ∈ Icc (x - q*(t/L)) (x + p*(t/L)) := by
    by_contra bad
    obtain ⟨f,e,hc,hd,_,one⟩ := bump _ isClosed_Icc _ bad
    have lim := conv f hd hc
    rw [one] at lim
    have ev := lim.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    obtain ⟨n,hn,hpos⟩ := ((eventually_gt_atTop 0).and ev).exists
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have v := localize p q (a (t/(n*L))) (t/(n*L)) (by positivity) n f 0 x
      (by rw [show (n:ℝ)*(t/(n*L)) = t/L by field_simp]; exact e)
    rw [vanish] at v
    exact (ne_of_gt hpos) v
  obtain ⟨l,r⟩ := mem
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith [mul_le_mul_of_nonneg_right (show -(p : ℝ)*(t/L) ≤ c*t by linarith) hl.le,
      show (p:ℝ)*(t/L)*L = p*t by field_simp]
  · apply le_of_mul_le_mul_right _ ht
    linarith [mul_le_mul_of_nonneg_right (show c*t ≤ q*(t/L) by linarith) hl.le,
      show (q:ℝ)*(t/L)*L = q*t by field_simp]

end
end Arche.Lessons.Astra.AnaGridComputation1.Reach
