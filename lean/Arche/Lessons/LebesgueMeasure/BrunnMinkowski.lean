import Arche.Lessons.LebesgueMeasure.BoxUnions
import Arche.Lessons.LebesgueMeasure.DyadicCubes
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.BrunnMinkowski

open scoped Pointwise
open BoxUnions DyadicCubes
variable {n : ℕ}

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

private lemma volumeLimit {A : ℕ → Set (Space n)} (ca : ∀ k, IsCompact (A k)) (ma : Antitone A) :
    Tendsto (fun k => volume.real (A k)) atTop (𝓝 (volume.real (⋂ k, A k))) := by
  have t := tendsto_measure_iInter_atTop (μ := volume)
    (fun k => (ca k).measurableSet.nullMeasurableSet) ma ⟨0,(ca 0).measure_lt_top.ne⟩
  have fin : volume (⋂ k, A k) < ⊤ :=
    (measure_mono (iInter_subset _ 0)).trans_lt (ca 0).measure_lt_top
  exact (ENNReal.tendsto_toReal fin.ne).comp t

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
  exact volumeLimit c m

/-- The inequality of Brunn and Minkowski for two sets. -/
def Holds (A B : Set (Space n)) : Prop :=
  volume.real A ^ (1/(n:ℝ)) + volume.real B ^ (1/(n:ℝ)) ≤ volume.real (A + B) ^ (1/(n:ℝ))

/-- Two parts in the ratio `θ` of both volumes contribute the share `θ`. -/
private lemma share (hn : 0 < n) {θ a b v : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (h : (θ*a) ^ (1/(n:ℝ)) + (θ*b) ^ (1/(n:ℝ)) ≤ v ^ (1/(n:ℝ))) :
    θ * (a ^ (1/(n:ℝ)) + b ^ (1/(n:ℝ))) ^ n ≤ v := by
  have root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/(n:ℝ))) ^ n = x := by
    rw [one_div,Real.rpow_inv_natCast_pow hx hn.ne']
  rw [Real.mul_rpow hθ ha,Real.mul_rpow hθ hb,← mul_add] at h
  have e := pow_le_pow_left₀ (by positivity) h n
  rwa [mul_pow,root hθ,root hv] at e

/-- ana.lebesgue.brunn-minkowski.proof, step 2, the cut. The first body has at
least two boxes; cut both bodies in the same ratio and add the two inequalities. -/
theorem cut (hn : 0 < n) {S T : Family n} (gs : Good S) (gt : Good T) (nt : T.Nonempty)
    (two : 2 ≤ S.card)
    (ih : ∀ S' T' : Family n, Good S' → Good T' → S'.Nonempty → T'.Nonempty →
      S'.card + T'.card < S.card + T.card → Holds (body S') (body T')) :
    Holds (body S) (body T) := by
  obtain ⟨i,c,nu,nl,cu,cl⟩ := cutting gs two
  have pu := volumePos (upperGood i c gs) nu
  have pl := volumePos (lowerGood i c gs) nl
  have sum := cutVolume i c S
  have pt := volumePos gt nt
  set a := volume.real (body S)
  set b := volume.real (body T)
  set a₁ := volume.real (body (upper i c S))
  set a₂ := volume.real (body (lower i c S))
  have pa : 0 < a := by linarith
  let θ := a₁ / a
  have θ0 : 0 < θ := div_pos pu pa
  have θ1 : θ < 1 := (div_lt_one pa).mpr (by linarith)
  have ea₁ : a₁ = θ * a := (div_mul_cancel₀ _ pa.ne').symm
  have ea₂ : a₂ = (1-θ) * a := by linarith
  obtain ⟨d,hd⟩ := ratio i (compactBody T) θ0.le θ1.le
  rw [← upperVolume] at hd
  have hd' : volume.real (body (lower i d T)) = (1-θ) * b := by
    have := cutVolume i d T
    linarith
  have ne {F : Family n} (h : 0 < volume.real (body F)) : F.Nonempty := by
    by_contra e
    simp [Finset.not_nonempty_iff_eq_empty.mp e,body] at h
  have u := ih _ _ (upperGood i c gs) (upperGood i d gt) nu (ne (hd ▸ mul_pos θ0 pt))
    (add_lt_add_of_lt_of_le cu (upperCard i d T))
  have l := ih _ _ (lowerGood i c gs) (lowerGood i d gt) nl
    (ne (hd' ▸ mul_pos (sub_pos.mpr θ1) pt)) (add_lt_add_of_lt_of_le cl (lowerCard i d T))
  unfold Holds at u l
  rw [hd,show volume.real (body (upper i c S)) = θ * a from ea₁] at u
  rw [hd',show volume.real (body (lower i c S)) = (1-θ) * a from ea₂] at l
  have u := share hn θ0.le pa.le pt.le measureReal_nonneg u
  have l := share hn (sub_pos.mpr θ1).le pa.le pt.le measureReal_nonneg l
  -- The two sums lie on different sides of the hyperplane `x i = c + d`.
  have kp := (compactBody (upper i c S)).add (compactBody (upper i d T))
  have km := (compactBody (lower i c S)).add (compactBody (lower i d T))
  have add := sidesAdd (i := i) (c := c+d) kp km
    (by rintro _ ⟨x,hx,y,hy,rfl⟩
        have hx : c ≤ x i := (upperSubset i c S hx).2
        have hy : d ≤ y i := (upperSubset i d T hy).2
        exact add_le_add hx hy)
    (by rintro _ ⟨x,hx,y,hy,rfl⟩
        have hx : x i ≤ c := (lowerSubset i c S hx).2
        have hy : y i ≤ d := (lowerSubset i d T hy).2
        exact add_le_add hx hy)
  have inside : (body (upper i c S) + body (upper i d T)) ∪
      (body (lower i c S) + body (lower i d T)) ⊆ body S + body T :=
    union_subset
      (add_subset_add (fun _ h => (upperSubset i c S h).1) fun _ h => (upperSubset i d T h).1)
      (add_subset_add (fun _ h => (lowerSubset i c S h).1) fun _ h => (lowerSubset i d T h).1)
  have mono := measureReal_mono (μ := volume) inside
    ((compactBody S).add (compactBody T)).measure_lt_top.ne
  have total : (a ^ (1/(n:ℝ)) + b ^ (1/(n:ℝ))) ^ n ≤ volume.real (body S + body T) := by
    linarith
  have final := Real.rpow_le_rpow (by positivity) total (z := 1/(n:ℝ)) (by positivity)
  rwa [one_div,Real.pow_rpow_inv_natCast (by positivity) hn.ne',← one_div] at final

/-- ana.lebesgue.brunn-minkowski.proof, step 2. Induction on the number of all
boxes; if the first body is one box and the second is not, exchange them. -/
theorem unions (hn : 0 < n) (N : ℕ) : ∀ S T : Family n, Good S → Good T → S.Nonempty →
    T.Nonempty → S.card + T.card = N → Holds (body S) (body T) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S T gs gt ns nt e
    by_cases two : 2 ≤ S.card
    · exact cut hn gs gt nt two fun S' T' g g' h h' lt => ih _ (e ▸ lt) S' T' g g' h h' rfl
    by_cases two' : 2 ≤ T.card
    · have := cut hn gt gs ns two' fun S' T' g g' h h' lt =>
        ih _ (by omega) S' T' g g' h h' rfl
      unfold Holds at this ⊢
      rwa [add_comm (body S),add_comm (_ ^ _)]
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) ns.card_pos)
    obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) nt.card_pos)
    simpa [Holds,body] using boxes hn (gs.1 p (by simp)) (gt.1 q (by simp))

/-- ana.lebesgue.brunn-minkowski.proof. The inequality of Brunn and Minkowski
for nonempty compact sets in every dimension `n ≥ 1`, by approximation with
dyadic cubes. -/
theorem brunnMinkowski (hn : 1 ≤ n) {A B : Set (Space n)} (ca : IsCompact A) (cb : IsCompact B)
    (na : A.Nonempty) (nb : B.Nonempty) :
    volume.real A ^ (1/(n:ℝ)) + volume.real B ^ (1/(n:ℝ)) ≤
      volume.real (A + B) ^ (1/(n:ℝ)) := by
  have w : 0 ≤ 1/(n:ℝ) := by positivity
  have la := volumeLimit (fun k => compactBody (grid ca k)) (gridAntitone ca)
  have lb := volumeLimit (fun k => compactBody (grid cb k)) (gridAntitone cb)
  have lab := sumVolumeLimit (fun k => compactBody (grid ca k)) (fun k => compactBody (grid cb k))
    (gridAntitone ca) (gridAntitone cb)
  rw [gridInter ca] at la lab
  rw [gridInter cb] at lb lab
  exact le_of_tendsto_of_tendsto' ((la.rpow_const (Or.inr w)).add (lb.rpow_const (Or.inr w)))
    (lab.rpow_const (Or.inr w)) fun k => unions hn _ _ _ (gridGood ca k) (gridGood cb k)
      (gridNonempty ca na k) (gridNonempty cb nb k) rfl

end Arche.Lessons.LebesgueMeasure.BrunnMinkowski
