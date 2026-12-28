import Mathlib

namespace Arche.Lessons.Astra.ClaimsExchange1.Slices
open Set Filter MeasureTheory
noncomputable section

abbrev Rect (a b c d : ℝ) := Icc a b ×ˢ Icc c d

/-- A finite tree of rectangular cuts. Each leaf has oscillation < ε. -/
inductive Cut (f : ℝ → ℝ → ℝ) (ε : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop where
| small {a b c d} (ab : a ≤ b) (cd : c ≤ d)
    (osc : ∀ p ∈ Rect a b c d, ∀ q ∈ Rect a b c d,
      dist (Function.uncurry f p) (Function.uncurry f q) < ε) : Cut f ε a b c d
| vert {a b c d m} : Cut f ε a m c d → Cut f ε m b c d → Cut f ε a b c d
| horiz {a b c d m} : Cut f ε a b c m → Cut f ε a b m d → Cut f ε a b c d

variable {f : ℝ → ℝ → ℝ} {ε a b c d : ℝ}


/-- Quartering. A uniform continuity radius on the closed rectangle
bounds the number of cuts needed on every branch at once. -/
lemma spread (ab : a ≤ b) (cd : c ≤ d) (hf : ContinuousOn (Function.uncurry f) (Rect a b c d))
    (he : 0 < ε) : Cut f ε a b c d := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) ε he
  have step (n : ℕ) : ∀ u v w z : ℝ, a ≤ u → u ≤ v → v ≤ b → c ≤ w → w ≤ z → z ≤ d →
      v-u < 2^n*δ → z-w < 2^n*δ → Cut f ε u v w z := by
    induction n with
    | zero =>
      intro u v w z au uv vb cw wz zd hu hw
      simp only [pow_zero,one_mul] at hu hw
      have inc : Rect u v w z ⊆ Rect a b c d :=
        Set.prod_mono (Icc_subset_Icc au vb) (Icc_subset_Icc cw zd)
      refine .small uv wz ?_
      rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy
      apply h _ (inc hx) _ (inc hy)
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
      obtain ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩ := hx
      obtain ⟨⟨x3,x4⟩,⟨y3,y4⟩⟩ := hy
      dsimp at *
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
    | succ n ih =>
      intro u v w z au uv vb cw wz zd hu hw
      rw [pow_succ] at hu hw
      refine .vert (m := (u+v)/2) (.horiz (m := (w+z)/2) ?_ ?_) (.horiz (m := (w+z)/2) ?_ ?_)
      all_goals apply ih <;> linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (b-a) (d-c) / δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ,max_lt_iff] at hn
  exact step n a b c d le_rfl ab le_rfl le_rfl cd le_rfl hn.1 hn.2

lemma ordered (q : Cut f ε a b c d) : a ≤ b ∧ c ≤ d := by
  induction q with
  | small h k _ => exact ⟨h,k⟩
  | vert _ _ h k => exact ⟨h.1.trans k.1,h.2⟩
  | horiz _ _ h k => exact ⟨h.1,h.2.trans k.2⟩

def J (f : ℝ → ℝ → ℝ) (a b c d : ℝ) := ∫ x in a..b, ∫ y in c..d, f x y

lemma flip (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (Function.swap f)) :=
  hf.comp (show Continuous (Prod.swap : ℝ × ℝ → _) from continuous_swap)

lemma inner_cont (hf : Continuous (Function.uncurry f)) (cd : c ≤ d) :
    Continuous fun x => ∫ y in c..d, f x y := by
  simp_rw [intervalIntegral.integral_of_le cd, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

lemma split_left (hf : Continuous (Function.uncurry f)) (a b m : ℝ) (cd : c ≤ d) :
    J f a b c d = J f a m c d + J f m b c d :=
  (intervalIntegral.integral_add_adjacent_intervals ((inner_cont hf cd).intervalIntegrable _ _)
    ((inner_cont hf cd).intervalIntegrable _ _)).symm

lemma split_right (hf : Continuous (Function.uncurry f)) (a b : ℝ) {m : ℝ}
    (cm : c ≤ m) (md : m ≤ d) :
    J f a b c d = J f a b c m + J f a b m d := by
  have eq (x : ℝ) : (∫ y in c..d, f x y) = (∫ y in c..m, f x y) + ∫ y in m..d, f x y := by
    have hx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hx.intervalIntegrable _ _) (hx.intervalIntegrable _ _)).symm
  unfold J
  simp_rw [eq]
  exact intervalIntegral.integral_add ((inner_cont hf cm).intervalIntegrable _ _)
    ((inner_cont hf md).intervalIntegrable _ _)

lemma between (hf : Continuous (Function.uncurry f)) (ab : a ≤ b) (cd : c ≤ d)
    {u v : ℝ} (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, f x y ∈ Icc u v) :
    J f a b c d ∈ Icc ((b-a)*(d-c)*u) ((b-a)*(d-c)*v) := by
  have rect (r : ℝ) : (b-a)*(d-c)*r = ∫ _ in a..b, ∫ _ in c..d, r := by
    rw [intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    ring
  have hx (x : ℝ) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  rw [rect u,rect v]
  constructor
  · apply intervalIntegral.integral_mono_on ab (continuous_const.intervalIntegrable _ _)
      ((inner_cont hf cd).intervalIntegrable _ _)
    intro x xh
    exact intervalIntegral.integral_mono_on cd (continuous_const.intervalIntegrable _ _)
      ((hx x).intervalIntegrable _ _) (fun y yh => (h x xh y yh).1)
  · apply intervalIntegral.integral_mono_on ab ((inner_cont hf cd).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro x xh
    exact intervalIntegral.integral_mono_on cd ((hx x).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun y yh => (h x xh y yh).2)

/-- Bound the discrepancy on a leaf and add up along the cutting tree. -/
lemma gap (hf : Continuous (Function.uncurry f)) (q : Cut f ε a b c d) :
    |J f a b c d - J (Function.swap f) c d a b| ≤ (b-a)*(d-c)*ε := by
  induction q with
  | @small a b c d ab cd osc =>
    have ne : (Rect a b c d).Nonempty :=
      ⟨(a,c),⟨le_rfl,ab⟩,⟨le_rfl,cd⟩⟩
    obtain ⟨p,hp,lo⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ne hf.continuousOn
    let u := Function.uncurry f p
    have h (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc c d) : f x y ∈ Icc u (u+ε) := by
      have e := osc (x,y) ⟨hx,hy⟩ p hp
      rw [Real.dist_eq,abs_lt] at e
      exact ⟨lo (show (x,y) ∈ Rect a b c d from ⟨hx,hy⟩),by
        change Function.uncurry f (x,y) ≤ Function.uncurry f p + ε
        linarith [e.2]⟩
    obtain ⟨i,j⟩ := between hf ab cd h
    obtain ⟨k,l⟩ := between (flip hf) cd ab (fun y hy x hx => h x hx y hy)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | @vert a b c d m t s l r =>
    rw [split_left hf a b m (ordered t).2,split_right (flip hf) c d (ordered t).1 (ordered s).1]
    obtain ⟨l₁,l₂⟩ := abs_le.mp l
    obtain ⟨r₁,r₂⟩ := abs_le.mp r
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | @horiz a b c d m t s l r =>
    rw [split_left (flip hf) c d m (ordered t).1,split_right hf a b (ordered t).2 (ordered s).2]
    obtain ⟨l₁,l₂⟩ := abs_le.mp l
    obtain ⟨r₁,r₂⟩ := abs_le.mp r
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma exchange (ab : a ≤ b) (cd : c ≤ d) (hf : Continuous (Function.uncurry f)) :
    J f a b c d = J (Function.swap f) c d a b := by
  by_contra ne
  let r := |J f a b c d - J (Function.swap f) c d a b|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr ne)
  let A := (b-a)*(d-c)
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)
  have he : 0 < r/(A+1) := by positivity
  have h : r ≤ A*(r/(A+1)) := gap hf (spread ab cd hf.continuousOn he)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith

lemma agree {g : ℝ → ℝ → ℝ} (ab : a ≤ b) (cd : c ≤ d)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, f x y = g x y) : J f a b c d = J g a b c d := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ab]
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le cd]
  exact h x hx

/-- Only continuity on the closed rectangle is needed. Clamp inputs
outside before appealing to continuity of the one-variable integrals. -/
theorem certificate (f : ℝ → ℝ → ℝ) (a b c d : ℝ) (ab : a ≤ b) (cd : c ≤ d)
    (hf : ContinuousOn (Function.uncurry f) (Rect a b c d)) :
    (∀ ε > 0, Cut f ε a b c d) ∧
      (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  refine ⟨fun _ h => spread ab cd hf h,?_⟩
  let g := fun x y => f (max a (min x b)) (max c (min y d))
  have cg : Continuous (Function.uncurry g) := by
    exact hf.comp_continuous (f := fun p : ℝ × ℝ => (max a (min p.1 b),max c (min p.2 d)))
      (by fun_prop) (fun _ => ⟨⟨le_max_left _ _,max_le ab (min_le_right _ _)⟩,
        ⟨le_max_left _ _,max_le cd (min_le_right _ _)⟩⟩)
  have e (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc c d) : f x y = g x y := by
    simp only [g,min_eq_left hx.2,min_eq_left hy.2,max_eq_right hx.1,max_eq_right hy.1]
  change J f a b c d = J (Function.swap f) c d a b
  rw [agree ab cd e,exchange ab cd cg]
  exact (agree (f := Function.swap f) (g := Function.swap g) cd ab
    (fun y hy x hx => e x hx y hy)).symm

end
end Arche.Lessons.Astra.ClaimsExchange1.Slices
