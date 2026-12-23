import Mathlib

open Filter Set Metric Topology BoundedContinuousFunction
noncomputable section
namespace Arche.Lessons.Conformal.Montel

variable {U : Set ℂ} {f : ℕ → ℂ → ℂ}

def BoundedDiscs (f : ℕ → ℂ → ℂ) (U : Set ℂ) :=
  ∀ c r, 0 < r → closedBall c r ⊆ U →
    ∃ M : ℝ, ∀ n, ∀ z ∈ closedBall c r, ‖f n z‖ ≤ M

set_option maxHeartbeats 600000 in
lemma oneDisc (o : IsOpen U) (d : ∀ i, DifferentiableOn ℂ (f i) U)
    (b : BoundedDiscs f U) (c : ℂ) (r : ℝ) (hr : 0 < r) (h : closedBall c r ⊆ U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformCauchySeqOn (f ∘ φ) atTop (closedBall c r) := by
  obtain ⟨δ, hδ, ht⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open o h
  have e := cthickening_closedBall hδ.le hr.le c
  obtain ⟨M, hm⟩ := b c (δ+r) (by positivity) (e ▸ ht)
  rw [← e] at hm
  have bound (n : ℕ) (z : ℂ) (hz : z ∈ closedBall c r) : ‖deriv (f n) z‖ ≤ M / δ := by
    have sub := closedBall_subset_cthickening hz δ
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    · exact ((d n).mono (closure_ball_subset_closedBall.trans (sub.trans ht))).diffContOnCl
    · exact fun w hw => hm n w (sub (sphere_subset_closedBall hw))
  let K := closedBall c r
  let g : ℕ → K →ᵇ ℂ := fun n => mkOfCompact
    ⟨fun x => f n x, ((d n).continuousOn.mono h).domRestrict⟩
  have compact : IsCompact (closure (range g)) := by
    refine arzela_ascoli (closedBall (0 : ℂ) M) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨n,rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact hm n x (self_subset_cthickening K x.property)
    · refine equicontinuous_of_continuity_modulus (fun t => M / δ * t) ?_ _ ?_
      · simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_mul (M/δ)
      · rintro x y ⟨_,n,rfl⟩
        change dist (f n x) (f n y) ≤ M / δ * dist (x : ℂ) (y : ℂ)
        rw [dist_eq_norm, dist_eq_norm]
        exact (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
          (fun z hz => (d n).differentiableAt (o.mem_nhds (h hz))) (bound n) y.property x.property
  obtain ⟨_,_,φ,hφ,t⟩ := compact.tendsto_subseq (x := g)
    (fun n => subset_closure (mem_range_self n))
  refine ⟨φ,hφ, Metric.uniformCauchySeqOn_iff.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp t.cauchySeq ε he
  exact ⟨N,fun m hm n hn x hx => lt_of_le_of_lt
    (dist_coe_le_dist (f := g (φ m)) (g := g (φ n)) ⟨x,hx⟩) (hN m hm n hn)⟩

abbrev Seq := {φ : ℕ → ℕ // StrictMono φ}

lemma diagonal (K : ℕ → Set ℂ)
    (h : ∀ n (φ : Seq), ∃ ψ : Seq, UniformCauchySeqOn (f ∘ φ.val ∘ ψ.val) atTop (K n)) :
    ∃ φ : Seq, ∀ n, UniformCauchySeqOn (f ∘ φ.val) atTop (K n) := by
  choose pick hp using h
  let row : ℕ → Seq := Nat.rec ⟨id,strictMono_id⟩ (fun n p =>
    ⟨p.val ∘ (pick n p).val,p.property.comp (pick n p).property⟩)
  have tail (n m : ℕ) (hn : n ≤ m) (k : ℕ) :
      ∃ j ≥ k, (row m).val k = (row n).val j := by
    induction hn generalizing k with
    | refl => exact ⟨k,le_rfl,rfl⟩
    | @step m _ ih =>
      obtain ⟨j,hj,ej⟩ := ih ((pick m (row m)).val k)
      exact ⟨j, ((pick m (row m)).property.id_le k).trans hj, ej⟩
  let φ := fun n => (row n).val n
  have mono : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨j,hj,ej⟩ := tail n (n+1) (by omega) (n+1)
    exact ((row n).property (show n < j by omega)).trans_eq ej.symm
  refine ⟨⟨φ,mono⟩, fun n => Metric.uniformCauchySeqOn_iff.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hp n (row n)) ε he
  refine ⟨max N (n+1), ?_⟩
  intro i hi j hj z hz
  obtain ⟨a,ha,ea⟩ := tail (n+1) i (by omega) i
  obtain ⟨b,hb,eb⟩ := tail (n+1) j (by omega) j
  change dist (f ((row i).val i) z) (f ((row j).val j) z) < ε
  rw [ea,eb]
  exact hN a (by omega) b (by omega) z hz

def center : ℚ × ℚ → ℂ := Complex.equivRealProdCLM.symm ∘ Prod.map Rat.cast Rat.cast

/-- ana.conformal.montel.proof. Diagonal selection on rational closed discs. -/
theorem montel (o : IsOpen U) (d : ∀ i, DifferentiableOn ℂ (f i) U)
    (b : BoundedDiscs f U) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      ∀ c r, closedBall c r ⊆ U → TendstoUniformlyOn (f ∘ φ) g atTop (closedBall c r) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ((ℚ × ℚ) × ℚ)
  let c := fun n => center (q n).1
  let r := fun n => ((q n).2 : ℝ)
  let good := fun n => 0 < r n ∧ closedBall (c n) (r n) ⊆ U
  classical
  let K := fun n => if good n then closedBall (c n) (r n) else ∅
  have sel (n : ℕ) (φ : Seq) : ∃ ψ : Seq,
      UniformCauchySeqOn (f ∘ φ.val ∘ ψ.val) atTop (K n) := by
    by_cases hn : good n
    · obtain ⟨ψ,hψ,H⟩ := oneDisc (f := f ∘ φ.val) o (fun i => d _)
        (fun x s hs hx => (b x s hs hx).imp fun _ h i => h (φ.val i)) _ _ hn.1 hn.2
      exact ⟨⟨ψ,hψ⟩,by simpa [K,hn,Function.comp_assoc] using H⟩
    · refine ⟨⟨id,strictMono_id⟩, Metric.uniformCauchySeqOn_iff.mpr ?_⟩
      simp [K,hn]
  obtain ⟨φ,H⟩ := diagonal K sel
  let g := fun z => atTop.limUnder fun i => f (φ.val i) z
  have loc : TendstoLocallyUniformlyOn (f ∘ φ.val) g atTop U := by
    intro u hu x hx
    obtain ⟨s,hs,h⟩ := Metric.isOpen_iff.mp o x hx
    have dense : DenseRange center := Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
    obtain ⟨p,hp⟩ := dense.exists_dist_lt x (show 0 < s/3 by positivity)
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show s/3 < s/2 by linarith)
    obtain ⟨n,hn⟩ := hq (p,t)
    have gn : good n := by
      simp only [good,c,r,hn]
      refine ⟨by linarith, fun y hy => h (mem_ball.mpr ?_)⟩
      rw [mem_closedBall] at hy
      linarith [dist_triangle_right y x (center p)]
    have kn : K n ∈ 𝓝 x := by
      simp only [K, ite_eq_left gn,c,r,hn]
      exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr (hp.trans ht))) ball_subset_closedBall
    have un : TendstoUniformlyOn (f ∘ φ.val) g atTop (K n) :=
      (H n).tendstoUniformlyOn_of_tendsto fun _ hz => ((H n).cauchySeq hz).tendsto_limUnder
    exact ⟨_,mem_nhdsWithin_of_mem_nhds kn,un u hu⟩
  exact ⟨φ.val,g,φ.property,loc.differentiableOn (Eventually.of_forall fun i => d _) o,
    fun x s h => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall x s)).mp (loc.mono h)⟩

end Arche.Lessons.Conformal.Montel
