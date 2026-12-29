import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Compact
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

variable {Λ : ℝ} {a : ℕ → ℝ} {U : ℕ → Field}

abbrev Ind := ℕ × ℕ
lemma fst_top : Tendsto (Prod.fst : Ind → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(n,n),fun _ h => h.1⟩
lemma snd_top : Tendsto (Prod.snd : Ind → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(n,n),fun _ h => h.2⟩

lemma tiny (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ A*d < ε := by
  have t : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have e : Tendsto (fun d => A*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using t.const_mul A
  suffices ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1 ∧ A*d < ε from this.exists
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    e.eventually (gt_mem_nhds hε)] with d h h' he using ⟨h,h'.le,he⟩

/-- Countably many times and spatial endpoints. The primitive at x
is bounded independently of the time and of the mesh. -/
lemma diagonal (h : ∀ n, Data M (U n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t x : ℚ,
      CauchySeq (fun n => prim (slice (U (σ n)) t) x) := by
  let val (n : ℕ) (p : ℚ × ℚ) := prim (slice (U n) p.1) p.2
  let obj := fun p : ℚ × ℚ => Icc (-(M*|(p.2:ℝ)|)) (M*|(p.2:ℝ)|)
  have he (n : ℕ) : val n ∈ univ.pi obj := by
    intro p _
    apply abs_le.mp
    have e := (prim_lip ((h n).slice p.1)).le (p.2:ℝ) 0
    simpa [val,prim] using e
  obtain ⟨y,_,σ,m,t⟩ := (isCompact_univ_pi (s := obj) (fun _ => isCompact_Icc)).tendsto_subseq he
  exact ⟨σ,m,fun t' x => (tendsto_pi_nhds.mp t (t',x)).cauchySeq⟩

lemma all_endpoints {v : ℕ → State} (h : ∀ n, Data M (v n))
    (lim : ∀ x : ℚ, CauchySeq fun n => prim (v n) x) (x : ℝ) :
    CauchySeq fun n => prim (v n) x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨d,hd,_,e⟩ := tiny M (by positivity : 0 < ε/3)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+d by linarith)
  have ax : |x - q| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
  have b (n : ℕ) : dist (prim (v n) x) (prim (v n) q) < ε/3 := by
    rw [Real.dist_eq]
    exact ((prim_lip (h n)).le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ax (h n).nonneg).trans_lt e)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (lim q) (ε/3) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (prim (v i) q) (prim (v j) q) _)
  rw [dist_comm (prim (v j) q) (prim (v j) x)]
  linarith [b i,b j,hN i hi j hj]

lemma avg_cauchy {v : ℕ → State} (h : ∀ n, Data M (v n))
    (lim : ∀ x : ℚ, CauchySeq fun n => prim (v n) x) (hd : 0 < τ) (R : ℝ) :
    Tendsto (fun p : Ind => D R (avg τ (v p.1)) (avg τ (v p.2))) atTop (𝓝 0) := by
  let F (p : Ind) (x : ℝ) := |avg τ (v p.1) x - avg τ (v p.2) x|
  have hF (p : Ind) : Data (M+M) (F p) :=
    (avg_data (h p.1) hd).gap (avg_data (h p.2) hd)
  have t (x : ℝ) : Tendsto (fun p : Ind => F p x) atTop (𝓝 0) := by
    obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete (all_endpoints h lim (x+τ))
    obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete (all_endpoints h lim x)
    have av : Tendsto (fun n => avg τ (v n) x) atTop (𝓝 ((r-s)/τ)) :=
      ((hr.sub hs).div_const τ).congr fun n => (avg_eq (h n) hd x).symm
    simpa only [Function.comp_def,sub_self,abs_zero,F] using
      ((av.comp fst_top).sub (av.comp snd_top)).abs
  have res := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (I R))
    (l := (atTop : Filter Ind)) (F := F) (f := fun _ => 0) (fun _ => M+M)
    (Eventually.of_forall fun p => (hF p).meas.aestronglyMeasurable)
    (Eventually.of_forall fun p => ae_of_all _ (hF p).bd)
    (integrableOn_const (by simp [I])) (ae_of_all _ t)
  simp only [integral_zero] at res
  exact res

lemma three (R : ℝ) (hw : Data M w) (hz : Data M z) {w' z' : State}
    (hw' : Data M w') (hz' : Data M z') :
    D R w z ≤ D R w w' + D R w' z' + D R z z' := by
  apply (D_tri hw hz' hz R).trans
  rw [D_symm R z' z]
  exact add_le_add_left (D_tri hw hw' hz' R) _

/-- At each rational time the cell means converge. Their distance to
the state itself is bounded by the translation estimate times the width. -/
lemma rational (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (ha : ∀ n, 0 < a n)
    (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t)
    (c : ∀ x : ℚ, CauchySeq fun n => prim (slice (game f L w (a n)) t) x) :
    Tendsto (fun p : Ind => D R (slice (game f L w (a p.1)) t) (slice (game f L w (a p.2)) t))
      atTop (𝓝 0) := by
  let v (n : ℕ) := slice (game f L w (a n)) t
  have data (n : ℕ) : Data M (v n) := (game_data H hw _).slice t
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := 2*(R+L*t)*Λ
  have a0 : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg hR (mul_nonneg H.pos.le ht))) lip.nn
  obtain ⟨d,hd,_,e⟩ := tiny A (by positivity : 0 < ε/3)
  have bd (n : ℕ) : D R (v n) (avg d (v n)) < ε/3 := by
    rw [D_symm]
    apply lt_of_le_of_lt (Means.error (data n) hd ?_) e
    intro y hy
    apply (space H hw lip (ha n) hR ht le_rfl y).trans
    rw [abs_of_pos hy.1]
    exact mul_le_mul_of_nonneg_left hy.2 a0
  filter_upwards [(avg_cauchy data c hd R).eventually (gt_mem_nhds
    (by positivity : 0 < ε/3))] with p hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (D_nn _ _ _)]
  apply lt_of_le_of_lt (three R (data p.1) (data p.2) (avg_data (data p.1) hd)
    (avg_data (data p.2) hd))
  linarith [bd p.1,bd p.2]

theorem all_times (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (ha : ∀ n, 0 < a n)
    (ta : Tendsto a atTop (𝓝 0)) (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t)
    (c : ∀ s x : ℚ, CauchySeq fun n => prim (slice (game f L w (a n)) s) x) :
    Tendsto (fun p : Ind => D R (slice (game f L w (a p.1)) t) (slice (game f L w (a p.2)) t))
      atTop (𝓝 0) := by
  let A := coeff R (t+1) Λ L
  have a0 := coeff_nn hR (show 0 ≤ t+1 by linarith) lip.nn H.pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd,d1,e⟩ := tiny A (by positivity : 0 < ε/6)
  obtain ⟨s,h,h'⟩ := exists_rat_btwn (show t < t+d by linarith)
  have ax : |t - s| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
  let v (n : ℕ) := game f L w (a n)
  have data (n : ℕ) : Data M (v n) := game_data H hw _
  have bd (n : ℕ) (hn : a n < d) : D R (slice (v n) t) (slice (v n) s) < ε/3 := by
    apply lt_of_le_of_lt (time H hw lip (ha n) hR (show (s:ℝ) ∈ Icc 0 (t+1) from
      ⟨by linarith,by linarith⟩) ⟨ht,by linarith⟩)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add ax hn.le) a0)
    change A * (d+d) < ε/3
    linarith
  have rn := rational H hw lip ha hR (ht.trans h.le) (c s)
  filter_upwards [(ta.comp fst_top).eventually (gt_mem_nhds hd),
    (ta.comp snd_top).eventually (gt_mem_nhds hd),rn.eventually (gt_mem_nhds
    (by positivity : 0 < ε/3))] with p hi hj hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (D_nn _ _ _)]
  apply lt_of_le_of_lt (three R ((data p.1).slice t) ((data p.2).slice t)
    ((data p.1).slice s) ((data p.2).slice s))
  change D R (slice (v p.1) s) (slice (v p.2) s) < ε/3 at hp
  linarith [bd p.1 hi,bd p.2 hj]

def Local (U : ℕ → Field) : Prop :=
  ∀ R > 0, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
    Tendsto (fun p : Ind => D R (slice (U p.1) t) (slice (U p.2) t)) atTop (𝓝 0)

lemma slice_int (hu : Data M u) (hv : Data B v) (R T : ℝ) :
    IntegrableOn (fun t => D R (slice u t) (slice v t)) (Ioc 0 T) := by
  have hi := (hu.gap hv).int (fin_box R T)
  rw [IntegrableOn,box,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact hi.integral_prod_right

lemma box_cauchy (hu : ∀ n, Data M (U n)) (c : Local U) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun p : Ind => distBox R T (U p.1) (U p.2)) atTop (𝓝 0) := by
  let F (p : Ind) (t : ℝ) := D R (slice (U p.1) t) (slice (U p.2) t)
  have bd (p : Ind) (t : ℝ) : ‖F p t‖ ≤ 2*R*(M+M) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (D_nn _ _ _)]
    exact D_bound hR.le (((hu _).slice t).sub ((hu _).slice t)).bd
  have res := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 T))
    (l := (atTop : Filter Ind)) (F := F) (f := fun _ => 0) (fun _ => 2*R*(M+M))
    (Eventually.of_forall fun p => (slice_int (hu p.1) (hu p.2) R T).aestronglyMeasurable)
    (Eventually.of_forall fun p => ae_of_all _ (bd p))
    (integrableOn_const (by simp)) (c R hR T hT)
  simp only [integral_zero] at res
  exact res.congr fun p => (distBox_eq (hu p.1) (hu p.2) R T).symm

lemma sub (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (ha : ∀ n, 0 < a n)
    (ta : Tendsto a atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Local (fun n => game f L w (a (σ n))) := by
  obtain ⟨σ,s,c⟩ := diagonal (fun n => game_data H hw (a n))
  refine ⟨σ,s,fun R hR T _ => ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with t ht
  exact all_times H hw lip (fun n => ha (σ n)) (ta.comp s.tendsto_atTop) hR.le ht.1.le c

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Compact
