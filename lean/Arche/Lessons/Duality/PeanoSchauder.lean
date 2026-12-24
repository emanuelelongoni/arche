import Arche.Lessons.Contractions.Peano
import Arche.Lessons.Duality.Schauder

noncomputable section
open Set Filter MeasureTheory Metric Topology
namespace Arche.Lessons.Duality.PeanoSchauder

open Contractions Contractions.Gronwall Contractions.Picard Contractions.Peano

/-- A closed set of functions with one bound and one Lipschitz constant is compact for the
maximum norm: the theorem of Arzelà and Ascoli gives convergent subsequences. -/
lemma compact_of_lipschitz {J V : Type*} [MetricSpace J] [CompactSpace J] [Nonempty J]
    [MetricSpace V] [ProperSpace V] {K : Set C(J,V)} (hK : IsClosed K) {o : V} {M r : ℝ}
    (hM : 0 ≤ M) (bd : ∀ x ∈ K, ∀ t, dist (x t) o ≤ r)
    (lip : ∀ x ∈ K, ∀ s t, dist (x s) (x t) ≤ M * dist s t) : IsCompact K := by
  apply IsSeqCompact.isCompact
  intro x hx
  obtain ⟨φ,g,hφ,lim⟩ := ArzelaAscoli.extract (fun n t => x n t) (fun n t => bd _ (hx n) t) (by
    intro ε he
    refine ⟨ε/(M+1), by positivity, fun n s t h => (lip _ (hx n) s t).trans ?_⟩
    have := (lt_div_iff₀ (by positivity)).mp h
    nlinarith [dist_nonneg (x := s) (y := t)])
  have lim' : Tendsto (x ∘ φ) atTop (𝓝 g) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr lim
  exact ⟨g, hK.mem_of_tendsto lim' (Eventually.of_forall fun n => hx _), φ, hφ, lim'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b r M : ℝ} {p : E} {F : ℝ × E → E}

/-- The set `K`: curves in the ball that start at `p` and have the Lipschitz constant `M`. -/
def curves (hab : a ≤ b) (p : E) (r M : ℝ) : Set C(Icc a b,E) :=
  {x | x ⟨a,left_mem_Icc.mpr hab⟩ = p ∧ (∀ t, dist (x t) p ≤ r) ∧
    ∀ s t, dist (x s) (x t) ≤ M * dist s t}

/-- Step 1. `K` is not empty, compact and convex. -/
lemma curves_props [ProperSpace E] (hab : a ≤ b) (hr : 0 < r) (hM : 0 < M) :
    (curves hab p r M).Nonempty ∧ IsCompact (curves hab p r M) ∧
      Convex ℝ (curves hab p r M) := by
  let : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab⟩⟩
  have ev (t : Icc a b) : Continuous fun x : C(Icc a b,E) => x t := continuous_eval_const t
  refine ⟨⟨ContinuousMap.const _ p, rfl, fun _ => by simpa using hr.le, fun s t => ?_⟩, ?_, ?_⟩
  · simpa using mul_nonneg hM.le dist_nonneg
  · refine compact_of_lipschitz (o := p) (r := r) (M := M) ?_ hM.le (fun x hx => hx.2.1)
      (fun x hx => hx.2.2)
    simp only [curves, ofPred_and, ofPred_forall]
    exact (isClosed_eq (ev _) continuous_const).inter
      ((isClosed_iInter fun t => isClosed_le ((ev t).dist continuous_const) continuous_const).inter
        (isClosed_iInter fun s => isClosed_iInter fun t =>
          isClosed_le ((ev s).dist (ev t)) continuous_const))
  · intro x hx y hy α β hα hβ sum
    refine ⟨?_, fun t => ?_, fun s t => ?_⟩
    · simp [hx.1, hy.1, ← add_smul, sum]
    · exact (convex_closedBall p r) (hx.2.1 t) (hy.2.1 t) hα hβ sum
    · have e : (α • x + β • y) s - (α • x + β • y) t = α • (x s - x t) + β • (y s - y t) := by
        simp only [add_apply, smul_apply]
        module
      rw [dist_eq_norm, e]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
        ← dist_eq_norm, ← dist_eq_norm]
      calc _ ≤ α * (M * dist s t) + β * (M * dist s t) := by
            gcongr
            · exact hx.2.2 s t
            · exact hy.2.2 s t
        _ = _ := by rw [← add_mul, sum, one_mul]

/-- A curve on `[a,b]`, read as a function on the line. -/
def ext (hab : a ≤ b) (x : C(Icc a b,E)) (t : ℝ) : E := x (projIcc a b hab t)

omit [NormedSpace ℝ E] in
lemma ext_good (hab : a ≤ b) {x : C(Icc a b,E)} (hx : x ∈ curves hab p r M) :
    good a b p r (ext hab x) :=
  ⟨(x.continuous.comp continuous_projIcc).continuousOn, fun _ _ => hx.2.1 _⟩

/-- Step 2, first half. The integral operator maps `K` into `K`. -/
lemma operator_maps (hab : a ≤ b) (size : M*(b-a) ≤ r) (hM : 0 < M)
    (cf : ContinuousOn F (Icc a b ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a b, ∀ z ∈ closedBall p r, ‖F (t,z)‖ ≤ M)
    (x : curves hab p r M) :
    ∃ y : curves hab p r M, ∀ t : Icc a b, y.1 t = update a p F (ext hab x) t := by
  have v (s t : Icc a b) : dist (update a p F (ext hab x) s) (update a p F (ext hab x) t) ≤
      M * dist s t := variation cf bd (ext_good hab x.2) s.2 t.2
  have start : update a p F (ext hab x) a = p := by simp [update]
  let y : C(Icc a b,E) := ⟨fun t => update a p F (ext hab x) t,
    (LipschitzWith.of_dist_le_mul (K := ⟨M,hM.le⟩) v).continuous⟩
  refine ⟨⟨y, start, fun t => ?_, v⟩, fun _ => rfl⟩
  have h := v t ⟨a,left_mem_Icc.mpr hab⟩
  change dist _ (update a p F (ext hab x) a) ≤ M * |t.1 - a| at h
  rw [start, abs_of_nonneg (sub_nonneg.mpr t.2.1)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hM.le).trans size)

/-- Step 2, second half. Uniformly near curves have uniformly near images. -/
lemma operator_near [ProperSpace E] (hab : a ≤ b) (cf : ContinuousOn F (Icc a b ×ˢ closedBall p r))
    {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ x ∈ curves hab p r M, ∀ y ∈ curves hab p r M,
      dist x y < δ → ∀ t ∈ Icc a b,
        dist (update a p F (ext hab x) t) (update a p F (ext hab y) t) ≤ ε := by
  have uc := (isCompact_Icc.prod (isCompact_closedBall p r)).uniformContinuousOn_of_continuous cf
  let η := ε / (b-a+1)
  have hd : 0 < b-a+1 := by linarith
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp uc η (div_pos he hd)
  refine ⟨δ, hδ, fun x hx y hy hxy t ht => ?_⟩
  have gx := ext_good hab hx
  have gy := ext_good hab hy
  unfold update
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
    (integ (integrand cf gx) ht) (integ (integrand cf gy) ht)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    calc η * (t-a) ≤ η * (b-a+1) := by
          apply mul_le_mul_of_nonneg_left _ (div_pos he hd).le
          linarith [ht.2]
      _ = ε := div_mul_cancel₀ _ hd.ne'
  · rw [uIoc_of_le ht.1]
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [← dist_eq_norm]
    apply (h _ ⟨hs', gx.2 hs'⟩ _ ⟨hs', gy.2 hs'⟩ _).le
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ ((ContinuousMap.dist_apply_le_dist _).trans_lt hxy)

/-- ana.contract.peano.proof-by-a-fixed-point. Schauder's theorem for the integral operator. -/
theorem peano [ProperSpace E] {c : ℝ} (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (cF : ContinuousOn F (Icc a (a+c) ×ˢ closedBall p r))
    (bF : ∀ t ∈ Icc a (a+c), ∀ z ∈ closedBall p r, ‖F (t,z)‖ ≤ M) :
    ∃ x : ℝ → E, MapsTo x (Icc a (a + min c (r/M))) (closedBall p r) ∧ x a = p ∧
      ∀ t ∈ Icc a (a + min c (r/M)),
        HasDerivWithinAt x (F (t,x t)) (Icc a (a + min c (r/M))) t := by
  set b := a + min c (r/M) with hb
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have size : M*(b-a) ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hM, hb, add_sub_cancel_left]
    exact min_le_right _ _
  have sub : Icc a b ⊆ Icc a (a+c) :=
    Icc_subset_Icc le_rfl (by rw [hb]; gcongr; exact min_le_left _ _)
  have cf := cF.mono (Set.prod_mono sub (Subset.refl _))
  have bd := fun t (ht : t ∈ Icc a b) => bF t (sub ht)
  obtain ⟨ne,cpt,cvx⟩ := curves_props (p := p) hab hr hM
  choose T hT using operator_maps hab size hM cf bd
  have cT : Continuous T := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    obtain ⟨δ,hδ,h⟩ := operator_near (M := M) hab cf (half_pos he)
    refine ⟨δ, hδ, fun y hy => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    apply (ContinuousMap.dist_le (half_pos he).le).mpr
    intro t
    rw [hT, hT]
    exact h _ y.2 _ x.2 hy t t.2
  obtain ⟨x,fix⟩ := Schauder.schauder ne cpt cvx T cT
  have gx := ext_good hab x.2
  refine ⟨ext hab x, (equation hab cf gx.2).mpr ⟨gx.1, fun t ht => ?_⟩⟩
  have h := hT x ⟨t,ht⟩
  rw [fix] at h
  rw [ext, projIcc_of_mem hab ht]
  exact h

end Arche.Lessons.Duality.PeanoSchauder
