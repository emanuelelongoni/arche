import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Intervals

noncomputable section

open Set Filter Topology

variable {a b c : ℝ} {f : ℝ → ℝ}

/-- The two closed level sets attain their respective extremal points.
A strict inequality there would allow us to move farther. -/
theorem greatest (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ c) (hb : c ≤ f b) :
    IsGreatest {x ∈ Icc a b | f x = c} (sSup {x ∈ Icc a b | f x ≤ c}) ∧
    IsLeast {x ∈ Icc a b | f x = c} (sInf {x ∈ Icc a b | c ≤ f x}) := by
  let S := {x ∈ Icc a b | f x ≤ c}
  let T := {x ∈ Icc a b | c ≤ f x}
  have cs : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ct : IsClosed T := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have bs : BddAbove S := ⟨b,fun _ h => h.1.2⟩
  have bt : BddBelow T := ⟨a,fun _ h => h.1.1⟩
  have hs := cs.csSup_mem ⟨a,⟨le_rfl,hab.le⟩,ha⟩ bs
  have ht := ct.csInf_mem ⟨b,⟨hab.le,le_rfl⟩,hb⟩ bt
  refine ⟨⟨⟨hs.1,le_antisymm hs.2 ?_⟩,fun x hx => le_csSup bs ⟨hx.1,hx.2.le⟩⟩,
    ⟨⟨ht.1,le_antisymm ?_ ht.2⟩,fun x hx => csInf_le bt ⟨hx.1,hx.2.ge⟩⟩⟩
  · by_contra! h
    have sb := hs.1.2.lt_of_ne (by intro e; rw [e] at h; exact h.not_ge hb)
    obtain ⟨δ,p,d⟩ := Metric.continuousWithinAt_iff.mp (hf _ hs.1) (c-f (sSup S)) (by linarith)
    obtain ⟨y,sy,yb⟩ := exists_between (lt_min sb (show sSup S < sSup S + δ by linarith))
    rw [lt_min_iff] at yb
    have yi : y ∈ Icc a b := ⟨hs.1.1.trans sy.le,yb.1.le⟩
    have e := d yi (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at e
    exact sy.not_ge (le_csSup bs ⟨yi, by linarith⟩)
  · by_contra! h
    have at' := ht.1.1.lt_of_ne (by intro e; rw [← e] at h; exact h.not_ge ha)
    obtain ⟨δ,p,d⟩ := Metric.continuousWithinAt_iff.mp (hf _ ht.1) (f (sInf T)-c) (by linarith)
    obtain ⟨y,ay,yt⟩ := exists_between (max_lt at' (show sInf T - δ < sInf T by linarith))
    rw [max_lt_iff] at ay
    have yi : y ∈ Icc a b := ⟨ay.1.le,yt.le.trans ht.1.2⟩
    have e := d yi (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at e
    exact yt.not_ge (csInf_le bt ⟨yi,by linarith⟩)
/-- The right interval wins ties, including an exact midpoint hit. -/
def halve (f : ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let m := (q.1 + q.2) / 2
  if f m ≤ c then (m,q.2) else (q.1,m)

def stages (a b : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 => halve f c (stages a b f c n)

/-- In addition to locating the sole common point, both endpoint
sequences converge to it and bracket the requested value throughout. -/
theorem halving (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ c) (hb : c ≤ f b) :
    let l := fun n => (stages a b f c n).1
    let r := fun n => (stages a b f c n).2
    let I := fun n => Icc (l n) (r n)
    (∀ n, I (n+1) ⊆ I n) ∧
    (∀ n, r n - l n = (b-a)/2^n ∧ f (l n) ≤ c ∧ c ≤ f (r n)) ∧
    ∃ x, (⋂ n, I n) = {x} ∧ f x = c ∧
      Tendsto l atTop (𝓝 x) ∧ Tendsto r atTop (𝓝 x) ∧
      ∀ y ∈ I 10, dist y x < (b-a)/1000 := by
  intro l r I
  have inv (n : ℕ) : a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b ∧
      r n - l n = (b-a)/2^n ∧ f (l n) ≤ c ∧ c ≤ f (r n) := by
    induction n with
    | zero => exact ⟨le_rfl,hab.le,le_rfl,by simp [l,r,stages],ha,hb⟩
    | succ n ih =>
      unfold l r at ih ⊢
      rw [stages,pow_succ,show (b-a)/(2^n*2) = ((b-a)/2^n)/2 by ring,← ih.2.2.2.1]
      simp only [halve]
      split <;> simp only <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have nest (n : ℕ) : I (n+1) ⊆ I n := by
    have le := (inv n).2.1
    apply Icc_subset_Icc
    all_goals
      simp only [l,r] at le ⊢
      rw [stages]
      simp only [halve]
      split <;> simp only <;> linarith
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I
    nest (fun n => nonempty_Icc.mpr (inv n).2.1) isCompact_Icc (fun _ => isClosed_Icc)
  have inside (n) : l n ≤ x ∧ x ≤ r n := mem_iInter.mp hx n
  have width : Tendsto (fun n : ℕ => r n - l n) atTop (𝓝 0) := by
    simp_rw [fun n => (inv n).2.2.2.1]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have bound (n) (y) (hy : y ∈ I n) : dist y x ≤ r n - l n := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [inside n,hy.1,hy.2]
  have limit (u : ℕ → ℝ) (hu : ∀ n, u n ∈ I n) :
      Tendsto u atTop (𝓝[Icc a b] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
      ⟨(inv n).1.trans (hu n).1,(hu n).2.trans (inv n).2.2.1⟩⟩
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds width
      (fun _ => dist_nonneg) (fun n => bound n _ (hu n))
  have L := limit l (fun n => left_mem_Icc.mpr (inv n).2.1)
  have R := limit r (fun n => right_mem_Icc.mpr (inv n).2.1)
  have cont := (hf x (inside 0)).tendsto
  refine ⟨nest,fun n => (inv n).2.2.2,x,?_,?_,L.mono_right nhdsWithin_le_nhds,
    R.mono_right nhdsWithin_le_nhds,?_⟩
  · apply Set.Subset.antisymm _ (singleton_subset_iff.mpr hx)
    intro y hy
    exact mem_singleton_iff.mpr (dist_le_zero.mp (ge_of_tendsto width
      (Eventually.of_forall fun n => bound n y (mem_iInter.mp hy n))))
  · exact le_antisymm
      (le_of_tendsto (cont.comp L) (Eventually.of_forall fun n => (inv n).2.2.2.2.1))
      (ge_of_tendsto (cont.comp R) (Eventually.of_forall fun n => (inv n).2.2.2.2.2))
  · intro y hy
    refine (bound 10 y hy).trans_lt ?_
    rw [(inv 10).2.2.2.1]
    norm_num
    linarith

end
end Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Intervals

