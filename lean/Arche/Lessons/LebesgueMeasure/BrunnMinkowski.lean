import Mathlib

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.BrunnMinkowski

open scoped Pointwise
variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n → ℝ

private lemma productRoot (a : Space n) (ha : ∀ i, 0 < a i) (w : ℝ)
    (s : Finset (Fin n)) : (∏ i ∈ s, a i) ^ w = ∏ i ∈ s, a i ^ w := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (ha i).le (Finset.prod_nonneg fun j _ => (ha j).le),ih]

private lemma sides (hn : 0 < n) (a b : Space n) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    (∏ i, a i) ^ (1/(n:ℝ)) + (∏ i, b i) ^ (1/(n:ℝ)) ≤
      (∏ i, (a i + b i)) ^ (1/(n:ℝ)) := by
  let w := 1/(n:ℝ)
  let d := fun i => a i + b i
  have hd (i) : 0 < d i := add_pos (ha i) (hb i)
  have sw : ∑ _ : Fin n, w = 1 := by
    simp [w,hn.ne']
  have mean (x : Space n) (hx : ∀ i, 0 < x i) :
      (∏ i, x i) ^ w / (∏ i, d i) ^ w ≤ ∑ i, w * (x i / d i) := by
    have e := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w)
      (fun i => x i / d i) (fun _ _ => by unfold w; positivity) sw
      (fun i _ => (div_pos (hx i) (hd i)).le)
    rw [← Real.div_rpow (Finset.prod_nonneg fun i _ => (hx i).le)
      (Finset.prod_nonneg fun i _ => (hd i).le), ← Finset.prod_div_distrib,
      productRoot _ (fun i => div_pos (hx i) (hd i))]
    exact e
  have e := add_le_add (mean a ha) (mean b hb)
  rw [← add_div,← Finset.sum_add_distrib] at e
  have one : ∑ i, (w * (a i / d i) + w * (b i / d i)) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) sw
    intro i _
    rw [← mul_add,← add_div,show a i + b i = d i from rfl,div_self (hd i).ne',mul_one]
  rw [one,div_le_one (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hd i) _)] at e
  exact e

/-- ana.lebesgue.brunn-minkowski.proof, step 1. Add the coordinate intervals
and apply AM–GM to the two families of side ratios. -/
theorem boxes (hn : 0 < n) {a b c d : Space n} (ha : ∀ i, a i < b i)
    (hc : ∀ i, c i < d i) :
    volume.real (Icc a b) ^ (1/(n:ℝ)) + volume.real (Icc c d) ^ (1/(n:ℝ)) ≤
      volume.real (Icc a b + Icc c d) ^ (1/(n:ℝ)) := by
  have ab : a ≤ b := fun i => (ha i).le
  have cd : c ≤ d := fun i => (hc i).le
  have sum : Icc a b + Icc c d = Icc (a+c) (b+d) := by
    refine Subset.antisymm (Icc_add_Icc_subset a b c d) ?_
    intro z hz
    have h (i) : z i ∈ Icc (a i) (b i) + Icc (c i) (d i) := by
      rw [Icc_add_Icc (ab i) (cd i)]
      exact ⟨hz.1 i,hz.2 i⟩
    choose x hx y hy he using h
    exact ⟨x,⟨fun i => (hx i).1,fun i => (hx i).2⟩,
      y,⟨fun i => (hy i).1,fun i => (hy i).2⟩,funext he⟩
  rw [sum,measureReal_def,measureReal_def,measureReal_def,
    Real.volume_Icc_pi_toReal ab, Real.volume_Icc_pi_toReal cd,
    Real.volume_Icc_pi_toReal (add_le_add ab cd)]
  simp only [Pi.add_apply,add_sub_add_comm]
  exact sides hn (fun i => b i - a i) (fun i => d i - c i)
    (fun i => sub_pos.mpr (ha i)) (fun i => sub_pos.mpr (hc i))

/-- ana.lebesgue.brunn-minkowski.proof, step 3. Identify the intersection of
the sums by extracting a subsequence of pairs from the first compact product. -/
theorem sumIntersection {A B : ℕ → Set (Space n)}
    (ca : ∀ k, IsCompact (A k)) (cb : ∀ k, IsCompact (B k))
    (ma : Antitone A) (mb : Antitone B) :
    (⋂ k, A k + B k) = (⋂ k, A k) + (⋂ k, B k) := by
  ext z
  constructor
  · intro h
    choose a ha b hb e using mem_iInter.mp h
    obtain ⟨p,_,φ,hφ,t⟩ := ((ca 0).prod (cb 0)).tendsto_subseq
      (x := fun k => (a k,b k)) (fun k => ⟨ma (Nat.zero_le k) (ha k),mb (Nat.zero_le k) (hb k)⟩)
    refine ⟨p.1,mem_iInter.mpr fun k => ?_,p.2,mem_iInter.mpr fun k => ?_,?_⟩
    · apply (ca k).isClosed.mem_of_tendsto t.fst_nhds
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
      exact ma hi (ha _)
    · apply (cb k).isClosed.mem_of_tendsto t.snd_nhds
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
      exact mb hi (hb _)
    · exact tendsto_nhds_unique (t.fst_nhds.add t.snd_nhds)
        (tendsto_const_nhds.congr fun i => (e (φ i)).symm)
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_iInter.mpr fun k => ⟨a,mem_iInter.mp ha k,b,mem_iInter.mp hb k,rfl⟩

/-- ana.lebesgue.brunn-minkowski.proof, step 3. Continuity from above for
the volume of sums of decreasing compact approximations. -/
theorem sumVolumeLimit {A B : ℕ → Set (Space n)}
    (ca : ∀ k, IsCompact (A k)) (cb : ∀ k, IsCompact (B k))
    (ma : Antitone A) (mb : Antitone B) :
    Tendsto (fun k => volume.real (A k + B k)) atTop
      (𝓝 (volume.real ((⋂ k, A k) + (⋂ k, B k)))) := by
  rw [← sumIntersection ca cb ma mb]
  have c (k) := (ca k).add (cb k)
  have m : Antitone (fun k => A k + B k) := by
    intro i j h
    rintro z ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,ma h hx,y,mb h hy,rfl⟩
  have t := tendsto_measure_iInter_atTop (μ := volume)
    (fun k => (c k).measurableSet.nullMeasurableSet) m ⟨0,(c 0).measure_lt_top.ne⟩
  have fin : volume (⋂ k, A k + B k) < ⊤ :=
    (measure_mono (iInter_subset _ 0)).trans_lt (c 0).measure_lt_top
  exact (ENNReal.tendsto_toReal fin.ne).comp t

end Arche.Lessons.LebesgueMeasure.BrunnMinkowski
