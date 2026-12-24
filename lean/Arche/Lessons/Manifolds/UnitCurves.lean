import Arche.Lessons.Manifolds.UnitLength

/-! Curves of speed one on a manifold of dimension one: steps 2 and 3 of
`geo.manifolds.one-manifolds.proof`. -/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.UnitCurves
open UnitLength

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Step 2: unit curves -/

/-- The value of a curve together with its derivative. -/
noncomputable def jet (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : TangentBundle I M :=
  tangentMap 𝓘(ℝ, ℝ) I γ ⟨t, one t⟩

/-- A smooth curve on `J` whose derivative has length one. -/
structure UnitCurve (L : Len M I) (γ : ℝ → M) (J : Set ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J
  speed : ∀ t ∈ J, L.len (γ t) (jet I γ t).2 = 1

variable {L : Len M I} {γ δ : ℝ → M} {J J' D : Set ℝ}

theorem UnitCurve.mono (h : UnitCurve L γ J) (s : J' ⊆ J) : UnitCurve L γ J' :=
  ⟨h.smooth.mono s, fun t ht => h.speed t (s ht)⟩

theorem UnitCurve.diffAt (h : UnitCurve L γ J) (o : IsOpen J) {t : ℝ} (ht : t ∈ J) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
  ((h.smooth t ht).contMDiffAt (o.mem_nhds ht)).mdifferentiableAt (by simp)

theorem jet_congr (o : IsOpen D) (hγ : ∀ t ∈ D, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hδ : ∀ t ∈ D, MDifferentiableAt 𝓘(ℝ, ℝ) I δ t) (e : EqOn γ δ D) : EqOn (jet I γ) (jet I δ) D := by
  intro t ht
  have u : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D t := o.uniqueMDiffWithinAt ht
  rw [jet, jet, ← tangentMapWithin_eq_tangentMap (s := D) u (hγ t ht),
    ← tangentMapWithin_eq_tangentMap (s := D) u (hδ t ht)]
  exact tangentMapWithin_congr e _ ht

theorem jet_smul (s c t : ℝ) (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (s * t + c)) :
    jet I (fun u => γ (s * u + c)) t = ⟨γ (s * t + c), s • (jet I γ (s * t + c)).2⟩ := by
  have d : HasDerivAt (fun u : ℝ => s * u + c) s t := by
    simpa using ((hasDerivAt_id t).const_mul s).add_const c
  have := mfderiv_comp_apply t h d.differentiableAt.mdifferentiableAt (one t)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (this.trans ?_))
  rw [eq_smul_one (mfderiv _ _ (fun u : ℝ => s * u + c) t _), map_smul]
  have e : NormedSpace.fromTangentSpace (s * t + c)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => s * u + c) t (one t)) = s := by
    rw [mfderiv_eq_fderiv]
    simp [one]
  rw [e]
  rfl

theorem UnitCurve.affine (h : UnitCurve L γ J) (o : IsOpen J) {s : ℝ} (hs : s = 1 ∨ s = -1) (c : ℝ) :
    UnitCurve L (fun u => γ (s * u + c)) ((fun u => s * u + c) ⁻¹' J) := by
  refine ⟨h.smooth.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun _ h => h,
    fun t ht => ?_⟩
  rw [jet_smul s c t (h.diffAt o ht)]
  refine (L.len_smul _ _ _).trans ?_
  rw [h.speed _ ht]
  rcases hs with rfl | rfl <;> simp

theorem coord_jet {f : M → ℝ} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) :
    mvfderiv I f (γ t) (jet I γ t).2 = deriv (f ∘ γ) t := by
  have := mvfderiv_comp_apply t hf hγ (one t)
  rw [mvfderiv_eq_fderiv] at this
  exact this.symm.trans (by simp only [one, ContinuousLinearMap.comp_apply]; rfl)

theorem chart_diffAt (C : UnitChart L) {x : M} (hx : x ∈ C.U) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) C.σ x :=
  ((C.smooth x hx).contMDiffAt (C.openU.mem_nhds hx)).mdifferentiableAt (by simp)

/-- In a unit chart a unit curve has the form `± t + const`. -/
theorem form (C : UnitChart L) (o : IsOpen J) (h : UnitCurve L γ J) (oD : IsOpen D)
    (pD : IsPreconnected D) (DJ : D ⊆ J) (m : MapsTo γ D C.U) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ t ∈ D, mvfderiv I C.σ (γ t) (jet I γ t).2 = s) ∧
      ∃ c, ∀ t ∈ D, C.σ (γ t) = s * t + c := by
  have sm : ContDiffOn ℝ ∞ (C.σ ∘ γ) D := (C.smooth.comp (h.smooth.mono DJ) m).contDiffOn
  have dv : ∀ t ∈ D, mvfderiv I C.σ (γ t) (jet I γ t).2 = deriv (C.σ ∘ γ) t := fun t ht =>
    coord_jet (h.diffAt o (DJ ht)) (chart_diffAt C (m ht))
  have cd : ContinuousOn (deriv (C.σ ∘ γ)) D := sm.continuousOn_deriv_of_isOpen oD (by simp)
  have sq : EqOn (deriv (C.σ ∘ γ) ^ 2) 1 D := fun t ht => by
    have := C.length _ (m ht) (jet I γ t).2
    rw [h.speed t (DJ ht), dv t ht] at this
    simp only [Pi.pow_apply, Pi.one_apply]
    rw [← sq_abs, ← this, one_pow]
  have : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t ∈ D, deriv (C.σ ∘ γ) t = s := by
    rcases pD.eq_one_or_eq_neg_one_of_sq_eq cd sq with e | e
    · exact ⟨1, .inl rfl, e⟩
    · exact ⟨-1, .inr rfl, e⟩
  obtain ⟨s, hs, e⟩ := this
  refine ⟨s, hs, fun t ht => (dv t ht).trans (e t ht), ?_⟩
  have df : ∀ t ∈ D, DifferentiableAt ℝ (C.σ ∘ γ) t := fun t ht =>
    ((sm t ht).contDiffAt (oD.mem_nhds ht)).differentiableAt (by simp)
  obtain ⟨c, hc⟩ := oD.exists_is_const_of_deriv_eq_zero pD (f := fun t => C.σ (γ t) - s * t)
    (fun t ht => ((df t ht).sub (by fun_prop)).differentiableWithinAt) fun t ht => by
      have a := (df t ht).hasDerivAt.sub ((hasDerivAt_id t).const_mul s)
      rw [e t ht] at a
      exact a.deriv.trans (by simp)
  exact ⟨c, fun t ht => by linarith [hc t ht]⟩

/-- The curve with the coordinate `± t + const`. -/
theorem straight (C : UnitChart L) (oK : IsOpen C.K) {s : ℝ} (hs : s = 1 ∨ s = -1) (c : ℝ) :
    UnitCurve L (fun u => C.τ (s * u + c)) ((fun u => s * u + c) ⁻¹' C.K) := by
  refine UnitCurve.affine ⟨C.smooth_inv, fun t ht => ?_⟩ oK hs c
  have d : MDifferentiableAt 𝓘(ℝ, ℝ) I C.τ t :=
    ((C.smooth_inv t ht).contMDiffAt (oK.mem_nhds ht)).mdifferentiableAt (by simp)
  refine (C.length _ (C.maps_inv ht) _).trans ?_
  rw [coord_jet d (chart_diffAt C (C.maps_inv ht)),
    (Filter.eventuallyEq_of_mem (oK.mem_nhds ht) C.right : C.σ ∘ C.τ =ᶠ[𝓝 t] id).deriv_eq]
  simp

section
variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Near a common value two unit curves agree with their derivatives everywhere or nowhere. -/
theorem local_agree [T2Space M] (o : IsOpen J) (hγ : UnitCurve L γ J) (hδ : UnitCurve L δ J) {t : ℝ}
    (ht : t ∈ J) (e : γ t = δ t) : ∃ W, IsOpen W ∧ t ∈ W ∧ W ⊆ J ∧
      ∀ a ∈ W, jet I γ a = jet I δ a → EqOn (jet I γ) (jet I δ) W := by
  obtain ⟨C, hC, -, -⟩ := exists_unitChart L (γ t)
  have n1 := (hγ.diffAt o ht).continuousAt.preimage_mem_nhds (C.openU.mem_nhds hC)
  have n2 := (hδ.diffAt o ht).continuousAt.preimage_mem_nhds (C.openU.mem_nhds (e ▸ hC))
  obtain ⟨ε, he, hW⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds ht) (inter_mem n1 n2))
  have WJ : Metric.ball t ε ⊆ J := fun a ha => (hW ha).1
  have pW : IsPreconnected (Metric.ball t ε) := (convex_ball t ε).isPreconnected
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self he, WJ, fun a ha h => ?_⟩
  obtain ⟨s, -, hs, c, hc⟩ := form C o hγ Metric.isOpen_ball pW WJ fun a ha => (hW ha).2.1
  obtain ⟨s', -, hs', c', hc'⟩ := form C o hδ Metric.isOpen_ball pW WJ fun a ha => (hW ha).2.2
  have es : s = s' := by
    rw [← hs a ha, ← hs' a ha]
    exact congrArg (fun p : TangentBundle I M => mvfderiv I C.σ p.1 p.2) h
  have ev : γ a = δ a := congrArg Bundle.TotalSpace.proj h
  have ec : c = c' := by
    have := hc a ha
    rw [ev, hc' a ha, es] at this
    linarith
  refine jet_congr Metric.isOpen_ball (fun u hu => hγ.diffAt o (WJ hu))
    (fun u hu => hδ.diffAt o (WJ hu)) fun u hu => ?_
  rw [← C.left (hW hu).2.1, ← C.left (hW hu).2.2, hc u hu, hc' u hu, es, ec]

/-- Two unit curves with the same value and the same derivative at one point are equal. -/
theorem unique [T2Space M] (o : IsOpen J) (p : IsPreconnected J) (hγ : UnitCurve L γ J)
    (hδ : UnitCurve L δ J) {a : ℝ} (ha : a ∈ J) (e : jet I γ a = jet I δ a) :
    EqOn (jet I γ) (jet I δ) J := by
  let A := {t | t ∈ J ∧ jet I γ t = jet I δ t}
  have oA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, h⟩
    obtain ⟨W, oW, hW, WJ, al⟩ := local_agree o hγ hδ ht (congrArg Bundle.TotalSpace.proj h)
    exact mem_of_superset (oW.mem_nhds hW) fun u hu => ⟨WJ hu, al t hW h hu⟩
  have cA : closure A ∩ J ⊆ A := by
    rintro t ⟨hc, ht⟩
    have ev : γ t = δ t := by
      exact tendsto_nhds_unique_of_frequently_eq (hγ.diffAt o ht).continuousAt
        (hδ.diffAt o ht).continuousAt ((mem_closure_iff_frequently.mp hc).mono fun u hu =>
          congrArg Bundle.TotalSpace.proj hu.2)
    obtain ⟨W, oW, hW, -, al⟩ := local_agree o hγ hδ ht ev
    obtain ⟨u, hu, huA⟩ := mem_closure_iff.mp hc W oW hW
    exact ⟨ht, al u hu huA.2 hW⟩
  exact fun t ht => (p.subset_of_closure_inter_subset oA ⟨a, ha, ha, e⟩ cA ht).2

/-! ### Step 3: a unit curve that cannot be extended -/

/-- Two unit curves that agree at one point form one unit curve. -/
theorem glue [T2Space M] (o : IsOpen J) (p : J.OrdConnected) (o' : IsOpen J')
    (p' : J'.OrdConnected) (hγ : UnitCurve L γ J) (hδ : UnitCurve L δ J') {a : ℝ} (ha : a ∈ J)
    (ha' : a ∈ J') (e : jet I γ a = jet I δ a) :
    ∃ η, UnitCurve L η (J ∪ J') ∧ EqOn η γ J ∧ EqOn η δ J' := by
  classical
  have ag := unique (o.inter o') (p.inter p').isPreconnected (hγ.mono inter_subset_left)
    (hδ.mono inter_subset_right) ⟨ha, ha'⟩ e
  let η : ℝ → M := fun t => if t ∈ J then γ t else δ t
  have e1 : EqOn η γ J := fun t ht => ite_eq_left ht
  have e2 : EqOn η δ J' := fun t ht => by
    by_cases h : t ∈ J
    · exact (ite_eq_left h).trans (congrArg Bundle.TotalSpace.proj (ag ⟨h, ht⟩))
    · exact ite_eq_right h
  have sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ η (J ∪ J') := by
    rintro t (ht | ht)
    · exact (((hγ.smooth.congr e1) t ht).contMDiffAt (o.mem_nhds ht)).contMDiffWithinAt
    · exact (((hδ.smooth.congr e2) t ht).contMDiffAt (o'.mem_nhds ht)).contMDiffWithinAt
  have df : ∀ t ∈ J ∪ J', MDifferentiableAt 𝓘(ℝ, ℝ) I η t := fun t ht =>
    ((sm t ht).contMDiffAt ((o.union o').mem_nhds ht)).mdifferentiableAt (by simp)
  have key {γ : ℝ → M} {J₀ : Set ℝ} (o : IsOpen J₀) (h : UnitCurve L γ J₀) (s : J₀ ⊆ J ∪ J')
      (e : EqOn η γ J₀) : ∀ t ∈ J₀, L.len (η t) (jet I η t).2 = 1 := fun t ht =>
    (congrArg (fun p : TangentBundle I M => L.len p.1 p.2)
      (jet_congr o (fun t ht => df t (s ht)) (fun t ht => h.diffAt o ht) e ht)).trans
      (h.speed t ht)
  exact ⟨η, ⟨sm, fun t ht => ht.elim (key o hγ subset_union_left e1 t)
    (key o' hδ subset_union_right e2 t)⟩, e1, e2⟩

variable (L γ J) in
/-- A unit curve on an open interval that cannot be extended to a larger open interval. -/
structure Longest : Prop where
  isOpen : IsOpen J
  interval : J.OrdConnected
  nonempty : J.Nonempty
  unit : UnitCurve L γ J
  longest : ∀ J' γ', IsOpen J' → J'.OrdConnected → J ⊆ J' → UnitCurve L γ' J' → EqOn γ' γ J → J' ⊆ J

theorem union_interval (p : J.OrdConnected) (p' : J'.OrdConnected) {a : ℝ} (ha : a ∈ J)
    (ha' : a ∈ J') : (J ∪ J').OrdConnected :=
  (p.isPreconnected.union a ha ha' p'.isPreconnected).ordConnected

/-- A longest unit curve contains each unit curve that agrees with it at one point. -/
theorem Longest.absorb [T2Space M] (h : Longest L γ J) (o' : IsOpen J') (p' : J'.OrdConnected)
    (hδ : UnitCurve L δ J') {a : ℝ} (ha : a ∈ J) (ha' : a ∈ J') (e : jet I γ a = jet I δ a) :
    J' ⊆ J ∧ EqOn γ δ J' := by
  obtain ⟨η, hη, e1, e2⟩ := glue h.isOpen h.interval o' p' h.unit hδ ha ha' e
  have s := h.longest _ η (h.isOpen.union o') (union_interval h.interval p' ha ha')
    subset_union_left hη e1
  have s' : J' ⊆ J := subset_union_right.trans s
  exact ⟨s', fun t ht => (e1 (s' ht)).symm.trans (e2 ht)⟩

theorem exists_longest [T2Space M] [Nonempty M] (L : Len M I) : ∃ γ J, Longest L γ J := by
  classical
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨C, hp, oK, h0⟩ := exists_unitChart L p
  have o₀ := h0 ▸ C.maps hp
  have u₀ : UnitCurve L C.τ C.K := by simpa using straight C oK (.inl rfl) 0
  let F : Set (Set ℝ × (ℝ → M)) := {q | IsOpen q.1 ∧ q.1.OrdConnected ∧ (0:ℝ) ∈ q.1 ∧
    UnitCurve L q.2 q.1 ∧ jet I q.2 0 = jet I C.τ 0}
  let γ : ℝ → M := fun t => if h : ∃ q ∈ F, t ∈ q.1 then h.choose.2 t else p
  let J : Set ℝ := ⋃ q ∈ F, q.1
  have ag : ∀ q ∈ F, EqOn γ q.2 q.1 := by
    intro q hq t ht
    have ex : ∃ q ∈ F, t ∈ q.1 := ⟨q, hq, ht⟩
    obtain ⟨hr, htr⟩ := ex.choose_spec
    have := unique (hr.1.inter hq.1) (hr.2.1.inter hq.2.1).isPreconnected
      (hr.2.2.2.1.mono inter_subset_left) (hq.2.2.2.1.mono inter_subset_right)
      ⟨hr.2.2.1, hq.2.2.1⟩ (hr.2.2.2.2.trans hq.2.2.2.2.symm) ⟨htr, ht⟩
    exact (dite_eq_left ex).trans (congrArg Bundle.TotalSpace.proj this)
  have sub : ∀ q ∈ F, q.1 ⊆ J := fun q hq => subset_biUnion_of_mem (u := fun q => q.1) hq
  have oJ : IsOpen J := isOpen_biUnion fun q hq => hq.1
  have sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J := by
    intro t ht
    obtain ⟨q, hq, htq⟩ := mem_iUnion₂.mp ht
    exact (((hq.2.2.2.1.smooth.congr (ag q hq)) t htq).contMDiffAt
      (hq.1.mem_nhds htq)).contMDiffWithinAt
  have df : ∀ t ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t ht =>
    ((sm t ht).contMDiffAt (oJ.mem_nhds ht)).mdifferentiableAt (by simp)
  have je : ∀ q ∈ F, EqOn (jet I γ) (jet I q.2) q.1 := fun q hq =>
    jet_congr hq.1 (fun t ht => df t (sub q hq ht)) (fun t ht => hq.2.2.2.1.diffAt hq.1 ht)
      (ag q hq)
  have hF₀ : ((C.K, C.τ) : Set ℝ × (ℝ → M)) ∈ F := ⟨oK, C.ocK, o₀, u₀, rfl⟩
  refine ⟨γ, J, oJ, ?_, ⟨0, sub _ hF₀ o₀⟩, ⟨sm, fun t ht => ?_⟩, ?_⟩
  · refine IsPreconnected.ordConnected (isPreconnected_of_forall 0 fun t ht => ?_)
    obtain ⟨q, hq, htq⟩ := mem_iUnion₂.mp ht
    exact ⟨q.1, sub q hq, hq.2.2.1, htq, hq.2.1.isPreconnected⟩
  · obtain ⟨q, hq, htq⟩ := mem_iUnion₂.mp ht
    exact (congrArg (fun p : TangentBundle I M => L.len p.1 p.2) (je q hq htq)).trans
      (hq.2.2.2.1.speed t htq)
  · intro J' γ' o' p' s u' e
    have h0J : (0:ℝ) ∈ J := sub _ hF₀ o₀
    exact sub (J', γ') ⟨o', p', s h0J, u',
      (jet_congr oJ (fun t ht => u'.diffAt o' (s ht)) df e h0J).trans (je _ hF₀ o₀)⟩

/-- Near each point a unit curve is the inverse of a unit chart, up to `t ↦ ± t + const`. -/
theorem localDiffeo (o : IsOpen J) (h : UnitCurve L γ J) {t : ℝ} (ht : t ∈ J) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) I ∞ γ t := by
  obtain ⟨C, hC, -, -⟩ := exists_unitChart L (γ t)
  have n1 := (h.diffAt o ht).continuousAt.preimage_mem_nhds (C.openU.mem_nhds hC)
  obtain ⟨ε, he, hW⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds ht) n1)
  obtain ⟨s, hs, -, c, hc⟩ := form C o h Metric.isOpen_ball (convex_ball t ε).isPreconnected
    (fun a ha => (hW ha).1) fun a ha => (hW ha).2
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have back : ∀ a ∈ Metric.ball t ε, s * (C.σ (γ a) - c) = a := fun a ha => by
    rw [hc a ha]; linear_combination a * ss
  have sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => s * (C.σ x - c)) C.U :=
    (ContDiff.contMDiff (f := fun r : ℝ => s * (r - c)) (by fun_prop)).comp_contMDiffOn C.smooth
  have fwd : ∀ x ∈ C.U, s * (C.σ x - c) ∈ Metric.ball t ε → γ (s * (C.σ x - c)) = x := by
    intro x hx hb
    rw [← C.left (hW hb).2, hc _ hb, show s * (s * (C.σ x - c)) + c = C.σ x by
      linear_combination (C.σ x - c) * ss, C.left hx]
  refine ⟨{ toFun := γ, invFun := fun x => s * (C.σ x - c), source := Metric.ball t ε,
            target := C.U ∩ (fun x => s * (C.σ x - c)) ⁻¹' Metric.ball t ε,
            map_source' := fun a ha => ⟨(hW ha).2, by
              rw [mem_preimage, back a ha]; exact ha⟩
            map_target' := fun x hx => hx.2
            left_inv' := back
            right_inv' := fun x hx => fwd x hx.1 hx.2
            open_source := Metric.isOpen_ball
            open_target := sm.continuousOn.isOpen_inter_preimage C.openU Metric.isOpen_ball
            contMDiffOn_toFun := h.smooth.mono fun a ha => (hW ha).1
            contMDiffOn_invFun := sm.mono inter_subset_left }, Metric.mem_ball_self he,
          fun _ _ => rfl⟩

theorem Longest.isOpen_image (h : Longest L γ J) : IsOpen (γ '' J) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨Φ, hΦ, e⟩ := localDiffeo h.isOpen h.unit ht
  have e' : Φ.toOpenPartialHomeomorph '' (J ∩ Φ.source) = γ '' (J ∩ Φ.source) :=
    image_congr fun u hu => (e hu.2).symm
  have := Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ
    (inter_mem (h.isOpen.mem_nhds ht) (Φ.open_source.mem_nhds hΦ))
  rw [e'] at this
  rw [e hΦ]
  exact mem_of_superset this (image_mono inter_subset_left)

/-- A longest unit curve is surjective. -/
theorem Longest.surjective [T2Space M] [PreconnectedSpace M] (h : Longest L γ J) :
    γ '' J = univ := by
  refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun q hq => ?_, h.isOpen_image⟩
    (h.nonempty.image γ)
  obtain ⟨C, hC, oK, -⟩ := exists_unitChart L q
  obtain ⟨_, hx, t₀, ht₀, rfl⟩ := mem_closure_iff.mp hq C.U C.openU hC
  have n1 := (h.unit.diffAt h.isOpen ht₀).continuousAt.preimage_mem_nhds (C.openU.mem_nhds hx)
  obtain ⟨ε, he, hW⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.isOpen.mem_nhds ht₀) n1)
  have hb := Metric.mem_ball_self (x := t₀) he
  obtain ⟨s, hs, -, c, hc⟩ := form C h.isOpen h.unit Metric.isOpen_ball
    (convex_ball t₀ ε).isPreconnected (fun a ha => (hW ha).1) fun a ha => (hW ha).2
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the unit curve with the same coordinate, on the whole chart
  have uδ := straight C oK hs c
  set Q : Set ℝ := (fun u => s * u + c) ⁻¹' C.K with hQ
  have oQ : IsOpen Q := oK.preimage (by fun_prop)
  have iQ : Q.OrdConnected := by
    have e : Q = (AffineMap.lineMap c (s + c) : ℝ →ᵃ[ℝ] ℝ) ⁻¹' C.K := by
      ext u; simp [Q, AffineMap.lineMap_apply, mul_comm]
    exact e ▸ (C.ocK.convex.affine_preimage _).ordConnected
  have hQ₀ : t₀ ∈ Q := by
    rw [hQ, mem_preimage, ← hc t₀ hb]; exact C.maps hx
  have near : jet I γ t₀ = jet I (fun u => C.τ (s * u + c)) t₀ := by
    refine jet_congr (D := Metric.ball t₀ ε ∩ Q) (Metric.isOpen_ball.inter oQ)
      (fun t ht => h.unit.diffAt h.isOpen (hW ht.1).1) (fun t ht => uδ.diffAt oQ ht.2)
      (fun t ht => ?_) ⟨hb, hQ₀⟩
    change γ t = C.τ (s * t + c)
    rw [← hc t ht.1, C.left (hW ht.1).2]
  obtain ⟨sub, ag⟩ := h.absorb oQ iQ uδ ht₀ hQ₀ near
  -- the curve takes the value `q`
  have hr : s * (s * (C.σ q - c)) + c = C.σ q := by linear_combination (C.σ q - c) * ss
  have hr' : s * (C.σ q - c) ∈ Q := by
    rw [hQ, mem_preimage, hr]; exact C.maps hC
  exact ⟨_, sub hr', (ag hr').trans (by simp only [hr, C.left hC])⟩

end

end Arche.Lessons.Manifolds.UnitCurves
