import Arche.Lessons.Fractals.Mass
import Arche.Lessons.Fractals.Words
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals.Words
namespace Arche.Lessons.Fractals.SelfSimilar
noncomputable section

section attractor
variable {X I : Type*} [MetricSpace X] [ProperSpace X] [Fintype I] [Nonempty I]

def copies (S : I → X → X) (A : Set X) := ⋃ i, S i '' A

/-- ana.fractals.self-similar.proof, step 1. The nested construction and uniqueness. -/
theorem attractor (S : I → X → X) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y)
    (V : Set X) (hv : V.Nonempty) (hb : Bornology.IsBounded V)
    (hin : ∀ i, MapsTo (S i) V V) :
    ∃ K : Set X, K = ⋂ n, (copies S)^[n] (closure V) ∧ K ⊆ closure V ∧
      IsCompact K ∧ K.Nonempty ∧ K = copies S K ∧
      ∀ L, IsCompact L → L.Nonempty → L = copies S L → K = L := by
  have cont (i : I) : Continuous (S i) := by
    have h : LipschitzWith ⟨r i, (hr i).le⟩ (S i) :=
      LipschitzWith.of_dist_le_mul fun x y => (hs i x y).le
    exact h.continuous
  have inj (i : I) : Function.Injective (S i) := by
    intro x y he
    have e := hs i x y
    rw [he, dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (hr i).ne')
  have mono : Monotone (copies S) := fun _ _ h => iUnion_mono fun _ => image_mono h
  let A (n : ℕ) := (copies S)^[n] (closure V)
  have succ (n) : A (n+1) = copies S (A n) := Function.iterate_succ_apply' _ _ _
  have dec : Antitone A := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero =>
      rw [succ]
      exact iUnion_subset fun i => ((hin i).closure (cont i)).image_subset
    | succ n ih => rw [succ n] at ih; rw [succ (n+1), succ n]; exact mono ih
  have compact (n) : IsCompact (A n) := by
    induction n with
    | zero => exact hb.isCompact_closure
    | succ n ih => rw [succ]; exact isCompact_iUnion fun i => ih.image (cont i)
  have ne (n) : (A n).Nonempty := by
    induction n with
    | zero => exact hv.mono subset_closure
    | succ n ih =>
      rw [succ]
      exact (ih.image (S (Classical.arbitrary I))).mono (subset_iUnion _ _)
  let K := ⋂ n, A n
  have sub (n) : K ⊆ A n := iInter_subset A n
  have ck := (compact 0).of_isClosed_subset (isClosed_iInter fun n => (compact n).isClosed) (sub 0)
  have nk : K.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A (fun n => dec n.le_succ) ne (compact 0) fun n => (compact n).isClosed
  have fixK : K = copies S K := by
    apply Subset.antisymm
    · intro x hx
      have atLevel (n) : ∃ i, x ∈ S i '' A n := by
        have h := sub (n+1) hx
        rw [succ] at h
        exact mem_iUnion.mp h
      choose f hf using atLevel
      obtain ⟨i, hfi⟩ := Finite.exists_infinite_fiber f
      have hi : Set.Infinite (f ⁻¹' {i}) := Set.infinite_coe_iff.mp hfi
      obtain ⟨m, hm, _⟩ := hi.exists_gt 0
      have mem (n) (hn : f n = i) : x ∈ S i '' A n := hn ▸ hf n
      obtain ⟨y, _, ey⟩ := mem m hm
      refine mem_iUnion.mpr ⟨i, y, mem_iInter.mpr fun n => ?_, ey⟩
      obtain ⟨k, hk, hnk⟩ := hi.exists_gt n
      obtain ⟨z, hz, ez⟩ := mem k hk
      rw [inj i (ey.trans ez.symm)]
      exact dec hnk.le hz
    · refine subset_iInter fun n => (show copies S K ⊆ A (n+1) from ?_).trans (dec n.le_succ)
      rw [succ]
      exact mono (sub n)
  refine ⟨K, rfl, sub 0, ck, nk, fixK, ?_⟩
  intro L cl nl fixL
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have bound (B C : Set X) (fb : B = copies S B) (nc : C.Nonempty)
      (cc : IsCompact C) (fc : C = copies S C) (fin : hausdorffEDist B C ≠ ⊤) :
      ∀ x ∈ B, ∃ y ∈ C, dist x y ≤ r j * hausdorffDist B C := by
    intro x hx
    rw [fb] at hx
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb', e⟩ := cc.exists_infDist_eq_dist nc a
    refine ⟨S i b, ?_, ?_⟩
    · rw [fc]; exact mem_iUnion.mpr ⟨i, b, hb', rfl⟩
    rw [hs, ← e]
    exact mul_le_mul (hj i (Finset.mem_univ _)) (infDist_le_hausdorffDist_of_mem ha fin)
      infDist_nonneg (hr j).le
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded nk nl ck.isBounded cl.isBounded
  have rev := bound L K fixL nk ck fixK (by rwa [hausdorffEDist_comm])
  rw [hausdorffDist_comm] at rev
  have h := hausdorffDist_le_of_mem_dist (mul_nonneg (hr j).le hausdorffDist_nonneg)
    (bound K L fixK nl cl fixL fin) rev
  apply (ck.isClosed.hausdorffDist_zero_iff_eq cl.isClosed fin).mp
  exact le_antisymm (le_of_not_gt fun hp => (mul_lt_of_lt_one_left hp (hc j)).not_ge h)
    hausdorffDist_nonneg

end attractor

/-! ### Words in the maps -/

section words
variable {X I : Type*} [MetricSpace X] [Fintype I]
variable {S : I → X → X} {r : I → ℝ}

/-- `S_w`; the last letter of the word is the head of the list. -/
def wmap (S : I → X → X) : List I → X → X
  | [] => id
  | i :: w => wmap S w ∘ S i

/-- `r_w`. -/
def wr (r : I → ℝ) : List I → ℝ
  | [] => 1
  | i :: w => wr r w * r i

omit [Fintype I] in
lemma wr_pos (hr : ∀ i, 0 < r i) (w : List I) : 0 < wr r w := by
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact mul_pos ih (hr i)

omit [Fintype I] in
lemma wr_le (hr : ∀ i, 0 < r i) {q : ℝ} (hq : ∀ i, r i ≤ q) (w : List I) :
    wr r w ≤ q ^ w.length := by
  induction w with
  | nil => simp [wr]
  | cons i w ih =>
    rw [wr, List.length_cons, pow_succ]
    exact mul_le_mul ih (hq i) (hr i).le (pow_nonneg ((hr i).le.trans (hq i)) _)

omit [Fintype I] in
lemma wmap_dist (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y) (w : List I) (x y : X) :
    dist (wmap S w x) (wmap S w y) = wr r w * dist x y := by
  induction w generalizing x y with
  | nil => simp [wmap, wr]
  | cons i w ih => simp only [wmap, wr, Function.comp_apply, ih, hs, mul_assoc]

omit [Fintype I] [MetricSpace X] in
lemma wmap_mapsTo {A : Set X} (h : ∀ i, MapsTo (S i) A A) (w : List I) :
    MapsTo (wmap S w) A A := by
  induction w with
  | nil => exact mapsTo_id A
  | cons i w ih => exact ih.comp (h i)

omit [Fintype I] [MetricSpace X] in
lemma wmap_append (w : List I) (i : I) : wmap S (w ++ [i]) = S i ∘ wmap S w := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.cons_append, wmap, ih, wmap]; rfl

omit [MetricSpace X] in
/-- `K` is the union of the `S_w(K)` over all words of the length `n`. -/
lemma pieces {K : Set X} (fix : K = copies S K) (n : ℕ) : K ⊆ ⋃ w : words I n, wmap S w '' K := by
  induction n with
  | zero => intro x hx; exact mem_iUnion.mpr ⟨⟨[], by simp [words]⟩, x, hx, rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨⟨w, hw⟩, y, hy, rfl⟩ := mem_iUnion.mp (ih hx)
    rw [fix] at hy
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨i :: w, mem_words.mpr (by simp [mem_words.mp hw])⟩, z, hz, rfl⟩

/-- `∑ r_w ^ s = (∑ r_i ^ s) ^ n = 1` over the words of the length `n`. -/
lemma sum_wr (hr : ∀ i, 0 < r i) {s : ℝ} (hsum : ∑ i, r i ^ s = 1) (w : List I) :
    ∑ i, wr r (i :: w) ^ s = wr r w ^ s := by
  simp only [wr]
  rw [← mul_one (wr r w ^ s), ← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Real.mul_rpow (wr_pos hr w).le (hr i).le

lemma sum_level (hr : ∀ i, 0 < r i) {s : ℝ} (hsum : ∑ i, r i ^ s = 1) (n : ℕ) :
    ∑ w ∈ words I n, wr r w ^ s = 1 := by
  induction n with
  | zero => simp [words, wr]
  | succ n ih => rw [sum_words, ← ih]; exact Finset.sum_congr rfl fun w _ => sum_wr hr hsum w

omit [Fintype I] [MetricSpace X] in
/-- If no word is the beginning of the other one, the images of `V` are disjoint. -/
lemma disjoint_images {V : Set X} (hin : ∀ i, MapsTo (S i) V V)
    (inj : ∀ i, Function.Injective (S i))
    (dis : ∀ i j, i ≠ j → Disjoint (S i '' V) (S j '' V)) (w v : List I)
    (h1 : ¬ w <:+ v) (h2 : ¬ v <:+ w) : Disjoint (wmap S w '' V) (wmap S v '' V) := by
  induction w using List.reverseRecOn generalizing v with
  | nil => exact (h1 (List.nil_suffix)).elim
  | append_singleton w i ih =>
    rcases List.eq_nil_or_concat v with rfl | ⟨u, j, rfl⟩
    · exact (h2 (List.nil_suffix)).elim
    rw [List.concat_eq_append] at *
    rw [wmap_append, wmap_append, image_comp, image_comp]
    by_cases hij : i = j
    · subst hij
      refine (disjoint_image_iff (inj i)).mpr (ih u ?_ ?_)
      · rintro ⟨t, rfl⟩; exact h1 ⟨t, by simp⟩
      · rintro ⟨t, rfl⟩; exact h2 ⟨t, by simp⟩
    · exact (dis i j hij).mono (image_mono (wmap_mapsTo hin w).image_subset)
        (image_mono (wmap_mapsTo hin u).image_subset)

/-- The words at which the ratio falls to `ρ` for the first time. -/
def stop (r : I → ℝ) (ρ : ℝ) (w : List I) : Prop := wr r w ≤ ρ ∧ ∃ i u, w = i :: u ∧ ρ < wr r u

omit [Fintype I] in
lemma shorter (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1) (p w : List I) :
    wr r (p ++ w) ≤ wr r w := by
  induction p with
  | nil => exact le_rfl
  | cons i p ih => exact (mul_le_of_le_one_right (wr_pos hr _).le (hc i).le).trans ih

omit [Fintype I] in
lemma stop_incomparable (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1) {ρ : ℝ} {w v : List I}
    (hw : stop r ρ w) (hv : stop r ρ v) (hne : w ≠ v) : ¬ w <:+ v := by
  intro h
  obtain ⟨_, j, t, rfl, ht⟩ := hv
  rcases List.suffix_cons_iff.mp h with h | ⟨p, rfl⟩
  · exact hne h
  exact ((shorter hr hc p w).trans hw.1).not_gt ht

lemma stop_finite (hr : ∀ i, 0 < r i) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (hq : ∀ i, r i ≤ q)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ W : Finset (List I), ∀ w, w ∈ W ↔ stop r ρ w := by
  classical
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ h1
  refine ⟨((Finset.range (N+1)).biUnion (words I)).filter (stop r ρ), fun w => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_words,
    exists_eq_right', and_iff_right_iff_imp]
  rintro ⟨_, i, u, rfl, hu⟩
  by_contra! h
  have hl : N ≤ u.length := by simp at h; omega
  exact (hu.trans_le ((wr_le hr hq u).trans (pow_le_pow_of_le_one h0 h1.le hl))).not_gt hN

omit [Fintype I] in
/-- Each infinite word begins with such a word. -/
lemma stop_exists (hr : ∀ i, 0 < r i) {q : ℝ} (h1 : q < 1) (hq : ∀ i, r i ≤ q)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (a : ℕ → I) : ∃ n, stop r ρ (pre a n) := by
  classical
  have ex : ∃ n, wr r (pre a n) ≤ ρ := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ h1
    exact ⟨N, (wr_le hr hq _).trans (by rw [length_pre]; exact hN.le)⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | m
  · have := Nat.find_spec ex
    rw [h] at this
    exact (this.not_gt hρ1).elim
  · exact ⟨a m, pre a m, rfl, lt_of_not_ge (Nat.find_min ex (by omega))⟩

end words

/-! ### Steps 2 to 5 -/

section dimension
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [Nonempty I]
variable {S : I → E → E} {r : I → ℝ}

lemma ratio_bound (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, r i ≤ q := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  exact ⟨r j, (hr j).le, hc j, fun i => hj i (Finset.mem_univ i)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Step 2. `H^s(K) ≤ |K|^s`. -/
theorem upper [NormedSpace ℝ E] (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y)
    {K : Set E} (hK : IsCompact K) (fix : K = copies S K) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i, r i ^ s = 1) : μH[s] K ≤ ediam K ^ s := by
  obtain ⟨q, q0, q1, hq⟩ := ratio_bound hr hc
  have fin : ediam K ≠ ∞ := hK.isBounded.ediam_ne_top
  have small (w : List I) : ediam (wmap S w '' K) ≤ ENNReal.ofReal (wr r w) * ediam K := by
    refine ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, wmap_dist hs, ENNReal.ofReal_mul (wr_pos hr w).le, ← edist_dist]
    gcongr; exact edist_le_ediam_of_mem hx hy
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (q ^ n) * ediam K) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1)
    rw [ENNReal.ofReal_zero] at this
    simpa using ENNReal.Tendsto.mul_const this (.inr fin)
  have h := hausdorffMeasure_le_liminf_sum s K _ lim
    (fun n (w : words I n) => wmap S w '' K)
    (.of_forall fun n w => (small w).trans (by
      gcongr; exact (wr_le hr hq _).trans_eq (by rw [mem_words.mp w.2])))
    (.of_forall fun n => pieces fix n)
  refine h.trans (liminf_le_of_le (h := fun b hb => ?_))
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ?_
  calc ∑ w : words I n, ediam (wmap S w '' K) ^ s
      ≤ ∑ w : words I n, ENNReal.ofReal (wr r w ^ s) * ediam K ^ s := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← ENNReal.ofReal_rpow_of_pos (wr_pos hr _), ← ENNReal.mul_rpow_of_nonneg _ _ hs0]
        gcongr; exact small w
    _ = ENNReal.ofReal (∑ w ∈ words I n, wr r w ^ s) * ediam K ^ s := by
        rw [← Finset.sum_mul, Finset.sum_coe_sort (words I n) fun w => ENNReal.ofReal (wr r w ^ s),
          ENNReal.ofReal_sum_of_nonneg fun w _ => Real.rpow_nonneg (wr_pos hr w).le s]
    _ = _ := by rw [sum_level hr hsum]; simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Step 3. The measure on `K`. -/
theorem mass_measure [NormedSpace ℝ E] [ProperSpace E] (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y)
    {V : Set E} (hv : V.Nonempty) (hb : Bornology.IsBounded V) (hin : ∀ i, MapsTo (S i) V V)
    {K : Set E} (hK : IsCompact K) (nK : K.Nonempty) (fix : K = copies S K) {s : ℝ}
    (hsum : ∑ i, r i ^ s = 1) :
    ∃ μ : Measure E, μ K = 1 ∧ μ Kᶜ = 0 ∧
      ∀ W : Finset (List I), (∀ a : ℕ → I, ∃ n, pre a n ∈ W) → ∀ U : Set E, MeasurableSet U →
        ∀ T : Finset (List I), (∀ w ∈ W, (wmap S w '' closure V ∩ U).Nonempty → w ∈ T) →
          μ U ≤ ∑ w ∈ T, ENNReal.ofReal (wr r w ^ s) := by
  obtain ⟨q, q0, q1, hq⟩ := ratio_bound hr hc
  letI : MeasurableSpace I := ⊤
  haveI : DiscreteMeasurableSpace I := ⟨fun _ => trivial⟩
  have cont (i : I) : Continuous (S i) := by
    have h : LipschitzWith ⟨r i, (hr i).le⟩ (S i) :=
      LipschitzWith.of_dist_le_mul fun x y => (hs i x y).le
    exact h.continuous
  have wcont (w : List I) : Continuous (wmap S w) := by
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact ih.comp (cont i)
  have cin (i) : MapsTo (S i) (closure V) (closure V) := (hin i).closure (cont i)
  have cV : IsCompact (closure V) := hb.isCompact_closure
  -- the point that lies in `S_{i₁} ⋯ S_{iₙ} (closure V)` for all `n`
  have ex (a : ℕ → I) : ∃ x, ∀ n, x ∈ wmap S (pre a n) '' closure V := by
    have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => wmap S (pre a n) '' closure V)
      (fun n => by
        change wmap S (a n :: pre a n) '' closure V ⊆ _
        rw [wmap, image_comp]
        exact image_mono (cin (a n)).image_subset)
      (fun n => (hv.mono subset_closure).image _) (cV.image (wcont _))
      (fun n => (cV.image (wcont _)).isClosed)
    exact ⟨this.some, fun n => mem_iInter.mp this.some_mem n⟩
  choose pt hpt using ex
  obtain ⟨k, hk⟩ := nK
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ closure V, dist x k ≤ B := by
    obtain ⟨B, hB⟩ := cV.isBounded.subset_closedBall k
    exact ⟨B, fun x hx => hB hx⟩
  have lim (a : ℕ → I) : Tendsto (fun n => wmap S (pre a n) k) atTop (𝓝 (pt a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => q ^ n * B) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const B
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
    obtain ⟨x, hx, e⟩ := hpt a n
    rw [← e, dist_comm, wmap_dist hs]
    exact mul_le_mul ((wr_le hr hq _).trans_eq (by rw [length_pre])) (hB x hx) dist_nonneg
      (pow_nonneg q0 n)
  have ptK (a : ℕ → I) : pt a ∈ K := by
    refine hK.isClosed.mem_of_tendsto (lim a) (.of_forall fun n => ?_)
    exact wmap_mapsTo (fun i x hx => by rw [fix]; exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩) _ hk
  have mpt : Measurable pt := by
    refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr lim)
    intro U _
    exact measurable_pre n (((fun w => wmap S w k)) ⁻¹' U)
  -- the letters are independent, with the probabilities `r_i ^ s`
  obtain ⟨P, _, total, cyl⟩ := exists_measure (D := I) (fun w => ENNReal.ofReal (wr r w ^ s))
    (fun w => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (wr_pos hr _).le s,
        sum_wr hr hsum]) ENNReal.ofReal_ne_top
  have total : P univ = 1 := by simpa [wr] using total
  refine ⟨P.map pt, ?_, ?_, ?_⟩
  · rw [Measure.map_apply mpt hK.measurableSet, show pt ⁻¹' K = univ from eq_univ_of_forall ptK,
      total]
  · rw [Measure.map_apply mpt hK.measurableSet.compl,
      show pt ⁻¹' Kᶜ = ∅ from eq_empty_of_forall_notMem fun a ha => ha (ptK a), measure_empty]
  · intro W hW U hU T hT
    rw [Measure.map_apply mpt hU]
    have sub : pt ⁻¹' U ⊆ ⋃ w ∈ T, {a | pre a w.length = w} := by
      intro a ha
      obtain ⟨n, hn⟩ := hW a
      refine mem_iUnion₂.mpr ⟨pre a n, hT _ hn ⟨pt a, hpt a n, ha⟩, ?_⟩
      simp
    refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun w _ => cyl w

omit [MeasurableSpace E] [BorelSpace E] in
/-- A similarity of a Euclidean space is surjective, so the image of a ball is a ball. -/
lemma similarity_ball {f : E → E} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (x : E) (a : ℝ) :
    ball (f x) (c * a) ⊆ f '' ball x a := by
  have iso : Isometry fun x => c⁻¹ • f x := Isometry.of_dist_eq fun x y => by
    rw [dist_smul₀, hf, Real.norm_of_nonneg (by positivity), inv_mul_cancel_left₀ hc.ne']
  let g := iso.affineIsometryOfStrictConvexSpace
  have sur : Function.Surjective g := by
    have h : Function.Surjective g.toAffineMap := by
      rw [← AffineMap.linear_surjective_iff]
      exact LinearMap.surjective_of_injective g.linearIsometry.injective
    exact h
  intro y hy
  obtain ⟨z, hz⟩ := sur (c⁻¹ • y)
  have e : f z = y := by
    have : c⁻¹ • f z = c⁻¹ • y := hz
    exact smul_right_injective E (inv_ne_zero hc.ne') this
  refine ⟨z, ?_, e⟩
  rw [mem_ball, ← e, hf] at hy
  exact lt_of_mul_lt_mul_left hy hc.le

/-- Step 4. Few pieces of the size `ρ` meet a set `U` of the size `ρ`. -/
theorem few (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y)
    {V : Set E} (ho : IsOpen V) (hin : ∀ i, MapsTo (S i) V V)
    (dis : ∀ i j, i ≠ j → Disjoint (S i '' V) (S j '' V))
    {x y : E} {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hxa : ball x a ⊆ V) (hyb : V ⊆ ball y b)
    (hm : 0 < m) (hmr : ∀ i, m ≤ r i) {ρ : ℝ} (hρ : 0 < ρ) {U : Set E}
    (hU : ediam U ≤ ENNReal.ofReal ρ) (T : Finset (List I))
    (hT : ∀ w ∈ T, stop r ρ w ∧ (wmap S w '' closure V ∩ U).Nonempty) :
    (T.card : ℝ) ≤ ((1 + 2 * b) / (a * m)) ^ Module.finrank ℝ E := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨w₀, h₀⟩
  · simp; positivity
  obtain ⟨u, _, hu⟩ := (hT w₀ h₀).2
  have inj (i : I) : Function.Injective (S i) := fun x y he => by
    have e := hs i x y
    rw [he, dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (hr i).ne')
  have inside (w) (hw : w ∈ T) : wmap S w '' V ⊆ closedBall u ((1 + 2 * b) * ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hst, _⟩, _, ⟨c, hcV, rfl⟩, hcU⟩ := hT w hw
    have d1 : dist (wmap S w c) u ≤ ρ := by
      have := (edist_le_ediam_of_mem hcU hu).trans hU
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hρ.le] at this
    have d2 : dist z c ≤ 2 * b := by
      have h1 := mem_ball.mp (hyb hz)
      have h2 : dist c y ≤ b := closure_ball_subset_closedBall (closure_mono hyb hcV)
      linarith [dist_triangle_right z c y]
    have d3 : dist (wmap S w z) (wmap S w c) ≤ ρ * (2 * b) := by
      rw [wmap_dist hs]
      exact mul_le_mul hst d2 dist_nonneg hρ.le
    exact mem_closedBall.mpr (by linarith [dist_triangle (wmap S w z) (wmap S w c) u])
  have contains (w) (hw : w ∈ T) : ball (wmap S w x) (a * m * ρ) ⊆ wmap S w '' V := by
    obtain ⟨⟨_, i, v, rfl, hv⟩, _⟩ := hT w hw
    have low : m * ρ ≤ wr r (i :: v) := by
      rw [wr, mul_comm m]; exact mul_le_mul hv.le (hmr i) hm.le (wr_pos hr v).le
    refine (ball_subset_ball ?_).trans ((similarity_ball (wr_pos hr _)
      (wmap_dist hs (i :: v)) x a).trans (image_mono hxa))
    nlinarith
  have disj : (T : Set (List I)).PairwiseDisjoint fun w => ball (wmap S w x) (a * m * ρ) := by
    intro w hw v hv hne
    exact (disjoint_images hin inj dis w v
      (stop_incomparable hr hc (hT w hw).1 (hT v hv).1 hne)
      (stop_incomparable hr hc (hT v hv).1 (hT w hw).1 hne.symm)).mono (contains w hw) (contains v hv)
  -- compare volumes
  let v : ℝ≥0∞ := volume (ball (0 : E) 1)
  have v0 : v ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have v1 : v ≠ ∞ := measure_ball_lt_top.ne
  have amρ : 0 < a * m * ρ := by positivity
  have R : 0 < (1 + 2 * b) * ρ := by positivity
  have vol : (T.card : ℝ≥0∞) * (ENNReal.ofReal ((a * m * ρ) ^ Module.finrank ℝ E) * v) ≤
      ENNReal.ofReal (((1 + 2 * b) * ρ) ^ Module.finrank ℝ E) * v := by
    calc _ = ∑ w ∈ T, volume (ball (wmap S w x) (a * m * ρ)) := by
          simp only [Measure.addHaar_ball_of_pos volume _ amρ, Finset.sum_const, nsmul_eq_mul, v]
      _ = volume (⋃ w ∈ T, ball (wmap S w x) (a * m * ρ)) :=
          (measure_biUnion_finset disj fun _ _ => measurableSet_ball).symm
      _ ≤ volume (closedBall u ((1 + 2 * b) * ρ)) :=
          measure_mono (iUnion₂_subset fun w hw => (contains w hw).trans (inside w hw))
      _ = _ := Measure.addHaar_closedBall volume _ R.le
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left v0 v1, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at vol
  rw [div_pow, le_div_iff₀ (by positivity)]
  rw [mul_pow _ ρ, mul_pow _ ρ, ← mul_assoc] at vol
  exact le_of_mul_le_mul_right vol (by positivity)

/-- Step 5. `H^s(K) > 0`. -/
theorem lower (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y)
    {V : Set E} (ho : IsOpen V) (hv : V.Nonempty) (hb : Bornology.IsBounded V)
    (hin : ∀ i, MapsTo (S i) V V) (dis : ∀ i j, i ≠ j → Disjoint (S i '' V) (S j '' V))
    {K : Set E} (hK : IsCompact K) (nK : K.Nonempty) (fix : K = copies S K) {s : ℝ≥0}
    (hs0 : 0 < s) (hsum : ∑ i, r i ^ (s : ℝ) = 1) : 0 < μH[s] K := by
  classical
  obtain ⟨μ, m1, _, hμ⟩ := mass_measure hr hc hs hv hb hin hK nK fix hsum
  obtain ⟨q, q0, q1, hq⟩ := ratio_bound hr hc
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨x, hx⟩ := hv
  obtain ⟨a, ha, hxa⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨b, hb0, hyb⟩ := hb.subset_ball_lt 0 x
  let Q : ℝ := ((1 + 2 * b) / (a * r j)) ^ Module.finrank ℝ E
  have Q0 : 0 < Q := by have := hr j; positivity
  have bound (U : Set E) (hU : IsClosed U) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
      (hd : ediam U ≤ ENNReal.ofReal ρ) : μ U ≤ ENNReal.ofReal (Q * ρ ^ (s : ℝ)) := by
    obtain ⟨W, hW⟩ := stop_finite hr q0 q1 hq h0
    let T := W.filter fun w => (wmap S w '' closure V ∩ U).Nonempty
    refine (hμ W (fun a => ?_) U hU.measurableSet T fun w hw h => Finset.mem_filter.mpr ⟨hw, h⟩).trans ?_
    · obtain ⟨n, hn⟩ := stop_exists hr q1 hq h0 h1 a
      exact ⟨n, (hW _).mpr hn⟩
    have hT : ∀ w ∈ T, stop r ρ w ∧ (wmap S w '' closure V ∩ U).Nonempty := fun w hw =>
      ⟨(hW w).mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => Real.rpow_nonneg (wr_pos hr w).le _]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ w ∈ T, wr r w ^ (s : ℝ) ≤ ∑ _w ∈ T, ρ ^ (s : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          exact Real.rpow_le_rpow (wr_pos hr w).le (hT w hw).1.1 s.coe_nonneg
      _ = T.card * ρ ^ (s : ℝ) := by simp
      _ ≤ Q * ρ ^ (s : ℝ) := by
          gcongr
          exact few hr hc hs ho hin dis ha hb0 hxa hyb (hr j)
            (fun i => hj i (Finset.mem_univ i)) h0 hd T hT
  have growth : ∀ U : Set E, IsClosed U → ediam U ≤ ((1/2 : ℝ≥0) : ℝ≥0∞) →
      μ U ≤ (Q.toNNReal : ℝ≥0∞) * ediam U ^ (s : ℝ) := by
    intro U hU hd
    have s0 : (0 : ℝ) < s := by exact_mod_cast hs0
    rcases eq_or_ne (ediam U) 0 with h0 | h0
    · -- a point
      have lim : Tendsto (fun ρ : ℝ => ENNReal.ofReal (Q * ρ ^ (s : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have h : Tendsto (fun ρ : ℝ => Q * ρ ^ (s : ℝ)) (𝓝 0) (𝓝 (Q * 0 ^ (s : ℝ))) :=
          ((Real.continuousAt_rpow_const 0 (s : ℝ) (.inr s0.le)).tendsto).const_mul Q
        rw [Real.zero_rpow s0.ne', mul_zero] at h
        have := ENNReal.tendsto_ofReal (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        rwa [ENNReal.ofReal_zero] at this
      have : μ U ≤ 0 := by
        refine ge_of_tendsto lim ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ρ h h'
        exact bound U hU h h' (by rw [h0]; exact zero_le)
      exact this.trans zero_le
    · have fin : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
      have e : ediam U = ENNReal.ofReal (diam U) := (ENNReal.ofReal_toReal fin).symm
      have pos : 0 < diam U := ENNReal.toReal_pos h0 fin
      have lt : diam U < 1 := by
        have := ENNReal.toReal_mono ENNReal.coe_ne_top hd
        have : diam U ≤ 1/2 := by simpa [diam] using this
        linarith
      refine (bound U hU pos lt e.le).trans_eq ?_
      rw [ENNReal.ofReal_mul Q0.le, ← ENNReal.ofReal_rpow_of_pos pos, ← e]
      rfl
  have h := Mass.mass μ hK.measurableSet (by simp [m1]) (by simp [m1]) s Q.toNNReal
    (Real.toNNReal_pos.mpr Q0) (1/2) (by norm_num) growth
  exact h.2.1.trans_le h.1

omit [Nonempty I] in
/-- There is exactly one `s` with `∑ r_i ^ s = 1`, and it is positive. -/
theorem exponent [Nontrivial I] (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1) :
    ∃! s : ℝ, ∑ i, r i ^ s = 1 := by
  have anti : StrictAnti fun s : ℝ => ∑ i, r i ^ s := fun s t hst =>
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      Real.rpow_lt_rpow_of_exponent_gt (hr i) (hc i) hst
  have cont : Continuous fun s : ℝ => ∑ i, r i ^ s :=
    continuous_finsetSum _ fun i _ => Real.continuous_const_rpow (hr i).ne'
  have lim : Tendsto (fun s : ℝ => ∑ i, r i ^ s) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_rpow_atTop_of_base_lt_one (r i) (by linarith [hr i]) (hc i)
  obtain ⟨t, ht, t0⟩ := ((lim.eventually (Iio_mem_nhds one_pos)).and (eventually_ge_atTop 0)).exists
  have big : (1 : ℝ) ≤ ∑ i, r i ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact_mod_cast Fintype.card_pos
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' t0 cont.continuousOn ⟨le_of_lt ht, big⟩
  exact ⟨s, hs, fun t ht => anti.injective (ht.trans hs.symm)⟩

omit [Nonempty I] in
lemma exponent_pos [Nontrivial I] (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1) {s : ℝ}
    (h : ∑ i, r i ^ s = 1) : 0 < s := by
  by_contra! hs
  have : (Fintype.card I : ℝ) ≤ ∑ i, r i ^ s := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => r i ^ s) 1 fun i _ =>
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hr i) (hc i).le hs
    simpa using this
  rw [h] at this
  exact absurd (Fintype.one_lt_card (α := I)) (by exact_mod_cast this.not_gt)

/-- ana.fractals.self-similar.proof. -/
theorem selfSimilar [Nontrivial I] (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (hs : ∀ i x y, dist (S i x) (S i y) = r i * dist x y)
    (V : Set E) (ho : IsOpen V) (hv : V.Nonempty) (hb : Bornology.IsBounded V)
    (hin : ∀ i, MapsTo (S i) V V) (dis : ∀ i j, i ≠ j → Disjoint (S i '' V) (S j '' V)) :
    (∃! K : Set E, IsCompact K ∧ K.Nonempty ∧ K = copies S K) ∧
    (∃! s : ℝ, ∑ i, r i ^ s = 1) ∧
    ∀ K : Set E, IsCompact K → K.Nonempty → K = copies S K →
      ∀ s : ℝ, ∑ i, r i ^ s = 1 →
        0 < μH[s] K ∧ μH[s] K < ∞ ∧ dimH K = ENNReal.ofReal s := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨?_, exponent hr hc, fun K hK nK fix s hsum => ?_⟩
  · obtain ⟨K, _, _, cK, nK, fix, uniq⟩ := attractor S r hr hc hs V hv hb hin
    exact ⟨K, ⟨cK, nK, fix⟩, fun L ⟨cL, nL, fL⟩ => (uniq L cL nL fL).symm⟩
  · have s0 := exponent_pos hr hc hsum
    lift s to ℝ≥0 using s0.le
    have low := lower hr hc hs ho hv hb hin dis hK nK fix (by exact_mod_cast s0) hsum
    have up : μH[s] K < ∞ := (upper hr hc hs hK fix s0.le hsum).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg s0.le hK.isBounded.ediam_ne_top)
    exact ⟨low, up, by
      rw [dimH_of_hausdorffMeasure_ne_zero_ne_top low.ne' up.ne, ENNReal.ofReal_coe_nnreal]⟩

end dimension
end
end Arche.Lessons.Fractals.SelfSimilar
