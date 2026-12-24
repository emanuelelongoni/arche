import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.CompactOperators

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def CompactSeq (T : H →ₗ[𝕜] H) : Prop :=
  ∀ (u : ℕ → H) (C : ℝ), (∀ n, ‖u n‖ ≤ C) →
    ∃ z : H, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => T (u (d n))) atTop (𝓝 z)

/-- ana.hilbert.compact.proof, step 1. -/
theorem bounded (T : H →ₗ[𝕜] H) (hc : CompactSeq T) :
    ∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have ball : ∃ C : ℝ, ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ C := by
    by_contra! h
    choose u hu hb using fun n : ℕ => h n
    obtain ⟨z,d,hd,hz⟩ := hc u 1 hu
    obtain ⟨B,hB⟩ := hz.norm.bddAbove_range
    obtain ⟨n,hn⟩ := exists_nat_gt B
    exact (hn.trans_le (Nat.cast_le.mpr (hd.id_le n))).not_ge
      ((hb (d n)).le.trans (hB (Set.mem_range_self n)))
  obtain ⟨C,hC⟩ := ball
  refine ⟨C,fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have t := hC ((‖x‖⁻¹ : 𝕜) • x) (norm_smul_inv_norm hx).le
  rw [map_smul,norm_smul,norm_inv,RCLike.norm_ofReal,abs_norm,
    inv_mul_le_iff₀ (norm_pos_iff.mpr hx),mul_comm] at t
  exact t

private theorem approximate (T : H →L[𝕜] H) (hc : CompactSeq T.toLinearMap)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ F : H →L[𝕜] H, FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) ∧ ‖T-F‖ ≤ ε := by
  have net : ∃ s : Set H, s.Finite ∧ ∀ x : H, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖T x-y‖ ≤ ε := by
    by_contra! h
    obtain ⟨u,hu⟩ := Set.seq_of_forall_finite_exists
      (P := fun x s => ‖x‖ ≤ 1 ∧ ∀ y ∈ s, ε < ‖T x - T y‖) (by
        intro s hs
        obtain ⟨x,hx,hx'⟩ := h (T '' s) (hs.image T)
        exact ⟨x,hx,fun y hy => hx' _ ⟨y,hy,rfl⟩⟩)
    obtain ⟨z,d,hd,hz⟩ := hc u 1 (fun n => (hu n).1)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hp
    have t := hN (N+1) N.le_succ N le_rfl
    rw [dist_eq_norm_sub] at t
    exact (hu (d (N+1))).2 _ ⟨d N,hd N.lt_succ_self,rfl⟩ |>.not_ge t.le
  obtain ⟨s,hs,h⟩ := net
  let W := span 𝕜 s
  let : FiniteDimensional 𝕜 W := Module.Finite.span_of_finite 𝕜 hs
  let F := W.starProjection.comp T
  refine ⟨F,?_,ContinuousLinearMap.opNorm_le_of_unit_norm hp.le ?_⟩
  · have leW : LinearMap.range F.toLinearMap ≤ W := by
      rintro _ ⟨x,rfl⟩
      exact (W.orthogonalProjectionOnto (T x)).property
    exact Module.Finite.of_injective (inclusion leW) (inclusion_injective leW)
  · intro x hx
    obtain ⟨y,hy,b⟩ := h x hx.le
    change ‖T x - W.starProjection (T x)‖ ≤ ε
    rw [starProjection_minimal]
    exact (ciInf_le (show BddBelow (Set.range fun z : W => ‖T x - (z : H)‖) from ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨y,subset_span hy⟩ : W)).trans b

private theorem diagonal {E : Type*} [MetricSpace E] (a : ℕ → ℕ → E)
    (h : ∀ i (f : ℕ → ℕ), ∃ g : ℕ → ℕ, StrictMono g ∧ CauchySeq (a i ∘ f ∘ g)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ i, CauchySeq (a i ∘ d) := by
  choose g hg hc using h
  let f : ℕ → ℕ → ℕ := Nat.rec id (fun i r => r ∘ g i r)
  have mono : ∀ i, StrictMono (f i) := by
    intro i
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hg i _)
  have tail : ∀ i j, i ≤ j → ∀ k, ∃ l ≥ k, f j k = f i l := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun k => ⟨k,le_rfl,rfl⟩
    | succ j _ ih =>
      intro k
      obtain ⟨l,hl,e⟩ := ih (g j (f j) k)
      exact ⟨l, ((hg j _).id_le k).trans hl, e⟩
  refine ⟨fun n => f n n, ?_, fun i => Metric.cauchySeq_iff.mpr ?_⟩
  · intro i j hij
    obtain ⟨l,hl,e⟩ := tail i j hij.le j
    exact ((mono i) (hij.trans_le hl)).trans_eq e.symm
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc i (f i)) ε hε
    refine ⟨max (i+1) N, fun m hm n hn => ?_⟩
    obtain ⟨p,hp,ep⟩ := tail (i+1) m (le_of_max_le_left hm) m
    obtain ⟨q,hq,eq⟩ := tail (i+1) n (le_of_max_le_left hn) n
    change dist (a i (f m m)) (a i (f n n)) < ε
    rw [ep,eq]
    exact hN p ((le_of_max_le_right hm).trans hp) q ((le_of_max_le_right hn).trans hq)

private theorem approxCauchy {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (h : ∀ δ : ℝ, 0 < δ → ∃ v : ℕ → E, CauchySeq v ∧ ∀ n, ‖u n - v n‖ ≤ δ) :
    CauchySeq u := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨v,hv,b⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv (ε/4) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have t := dist_triangle (u m) (v m) (u n)
  have s := dist_triangle (v m) (v n) (u n)
  rw [dist_comm (v n),dist_eq_norm_sub (u n)] at s
  rw [dist_eq_norm_sub (u m) (v m)] at t
  linarith [b m,b n,hN m hm n hn]

/-- ana.hilbert.compact.proof, steps 2 and 3. -/
theorem characterization [CompleteSpace H] (T : H →L[𝕜] H) :
    CompactSeq T.toLinearMap ↔ ∀ ε : ℝ, 0 < ε →
      ∃ F : H →L[𝕜] H, FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) ∧ ‖T-F‖ ≤ ε := by
  refine ⟨approximate T,fun h u c b => ?_⟩
  choose F hf he using fun k : ℕ => h (1/(k+1 : ℝ)) (by positivity)
  obtain ⟨d,hd,hd'⟩ := diagonal (fun k n => F k (u n)) (by
    intro k f
    let W := LinearMap.range (F k).toLinearMap
    let : FiniteDimensional 𝕜 W := hf k
    let v := fun n => (⟨F k (u (f n)),⟨_,rfl⟩⟩ : W)
    obtain ⟨z,_,g,hg,hz⟩ := (isCompact_closedBall (0 : W) (‖F k‖*c)).tendsto_subseq
      (x := v) (fun n => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact ((F k).le_opNorm _).trans (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)))
    exact ⟨g,hg,(continuous_subtypeVal.continuousAt.tendsto.comp hz).cauchySeq⟩)
  have hc : CauchySeq (fun n => T (u (d n))) := by
    apply approxCauchy
    intro δ hδ
    have h0 := (norm_nonneg _).trans (b 0)
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < δ/(c+1) by positivity)
    rw [lt_div_iff₀ (by positivity)] at hk
    refine ⟨_,hd' k,fun n => ?_⟩
    apply ((T-F k).le_opNorm (u (d n))).trans
    exact (mul_le_mul (he k) ((b _).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _) (by positivity)).trans hk.le
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z,d,hd,hz⟩

end Arche.Lessons.HilbertSpaces.CompactOperators
