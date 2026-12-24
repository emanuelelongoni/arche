import Arche.Lessons.Simplicial.Brouwer

noncomputable section
namespace Arche.Lessons.Degree.CompactMaps
open Set Metric Filter Topology Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K C : Set E}

/-- The weighted average uses only points strictly inside the given radius. -/
lemma average (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) (y : E → E) :
    ∃ t : Set E, t ⊆ K ∧ t.Finite ∧ ∃ P : E → E, ContinuousOn P K ∧
      ∀ x ∈ K, P x ∈ convexHull ℝ (y '' (t ∩ ball x ε)) := by
  obtain ⟨t,ht,fin,cov⟩ := hk.finite_cover_balls he
  let _ := fin.fintype
  let a := fun x (i : t) => max 0 (ε - dist i.val x)
  let D := fun x => ∑ i, a x i
  have pos : ∀ x ∈ K, 0 < D x := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cov hx)
    rw [mem_ball,dist_comm] at h
    exact Finset.sum_pos' (fun i _ => le_max_left _ _)
      ⟨⟨i,hi⟩,Finset.mem_univ _,lt_max_of_lt_right (sub_pos.mpr h)⟩
  let w := fun x i => a x i / D x
  refine ⟨t,ht,fin,fun x => ∑ i, w x i • y i.val,?_,?_⟩
  · have ca (i) : Continuous (fun x => a x i) := by unfold a; fun_prop
    have cd : Continuous D := by unfold D; fun_prop
    exact continuousOn_finsetSum _ (fun i _ =>
      ((ca i).continuousOn.div cd.continuousOn (fun x hx => (pos x hx).ne')).smul
        continuousOn_const)
  intro x hx
  let s := Finset.univ.filter (fun i : t => dist i.val x < ε)
  have cut {V : Type} [AddCommGroup V] [Module ℝ V] (f : t → V) :
      ∑ i ∈ s, w x i • f i = ∑ i, w x i • f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi h
    have l : ε ≤ dist i.val x := le_of_not_gt (fun e => h (Finset.mem_filter.mpr ⟨hi,e⟩))
    simp [w,a,max_eq_left (sub_nonpos.mpr l)]
  dsimp only
  rw [← cut (fun i => y i.val)]
  apply (convex_convexHull ℝ _).sum_mem
  · exact fun i _ => div_nonneg (le_max_left _ _) (pos x hx).le
  · simpa only [smul_eq_mul,mul_one] using
      (cut (fun _ => (1:ℝ))).trans (by
        simp only [smul_eq_mul,mul_one,w,← Finset.sum_div]
        exact div_self (pos x hx).ne')
  · intro i hi
    exact subset_convexHull ℝ _ ⟨_,⟨i.property,(Finset.mem_filter.mp hi).2⟩,rfl⟩

lemma finiteHull {t : Set E} (ft : t.Finite) (nt : t.Nonempty)
    {f : E → E} (cf : ContinuousOn f (convexHull ℝ t))
    (mf : MapsTo f (convexHull ℝ t) (convexHull ℝ t)) :
    ∃ x ∈ convexHull ℝ t, f x = x := by
  let V := Submodule.span ℝ t
  let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ ft
  let F := convexHull ℝ t
  have sub : F ⊆ (V : Set E) := convexHull_min Submodule.subset_span V.convex
  let B := V.subtype ⁻¹' F
  let lift (x) (hx : x ∈ F) : B := ⟨⟨x,sub hx⟩,hx⟩
  let g : B → B := fun x => lift _ (mf x.property)
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact cf.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
      (fun x : B => x.property)
  obtain ⟨x,hx⟩ := nt
  have hc : IsCompact B := (Topology.IsClosedEmbedding.subtypeVal
    V.isClosed_of_finiteDimensional).isCompact_preimage (ft.isCompact_convexHull ℝ)
  obtain ⟨z,hz⟩ := Arche.Lessons.Simplicial.Brouwer.brouwer
    (C := B) ⟨(lift x (subset_convexHull ℝ _ hx)).val,(lift x (subset_convexHull ℝ _ hx)).property⟩ hc
    ((convex_convexHull ℝ t).linear_preimage V.subtype) g cg
  exact ⟨_,z.property,congrArg (fun u : B => u.val.val) hz⟩

omit [NormedSpace ℝ E] in
lemma closeLimit {x y : ℕ → E} {a : E} {e : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, dist (x i) (y i) < e i) : Tendsto x atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ (y i) _).trans (add_le_add_left (h i).le _))
  simpa using he.add (tendsto_iff_dist_tendsto_zero.mp hy)

/-- top.degree.compact-maps.proof (a), finite hulls followed by a compact limit. -/
theorem schauder (ne : C.Nonempty) (_cl : IsClosed C) (cv : Convex ℝ C)
    (hk : IsCompact K) (sub : K ⊆ C) {T : E → E} (ct : ContinuousOn T C)
    (mt : MapsTo T C K) : ∃ x ∈ C, T x = x := by
  have approx (ε : ℝ) (he : 0 < ε) : ∃ x ∈ C, dist x (T x) < ε := by
    obtain ⟨t,ht,fin,P,cp,hp⟩ := average hk he id
    simp only [image_id] at hp
    have inc := convexHull_min (ht.trans sub) cv
    have map (x) (hx : x ∈ C) : P (T x) ∈ convexHull ℝ t :=
      convexHull_mono inter_subset_left (hp _ (mt hx))
    obtain ⟨a,ha⟩ := ne
    have nt : t.Nonempty := by
      by_contra! h
      simpa [h] using map a ha
    obtain ⟨x,hx,eq⟩ := finiteHull fin nt ((cp.comp ct mt).mono inc)
      (fun x hx => map x (inc hx))
    have hb := convexHull_min inter_subset_right (convex_ball (T x) ε) (hp _ (mt (inc hx)))
    change P (T x) = x at eq
    rw [eq] at hb
    exact ⟨_,inc hx,hb⟩
  obtain ⟨e,_,ep,el⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x hx hd using fun i => approx _ (ep i)
  obtain ⟨a,ha,φ,hφ,lim⟩ := hk.tendsto_subseq (x := T ∘ x) (fun i => mt (hx i))
  have xl := closeLimit (x := x ∘ φ) lim (el.comp hφ.tendsto_atTop) (fun i => hd (φ i))
  exact ⟨a,sub ha,tendsto_nhds_unique
    ((ct a (sub ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨xl,Eventually.of_forall (fun i => hx (φ i))⟩)) lim⟩

omit [NormedSpace ℝ E] in
lemma cutoff {A B : Set E} (ca : IsClosed A) (cb : IsClosed B)
    (na : A.Nonempty) (sep : ∀ x ∈ A, x ∉ B) :
    ∃ η : E → ℝ, Continuous η ∧ (∀ x, η x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ A, η x = 1) ∧ ∀ x ∈ B, η x = 0 := by
  by_cases nb : B.Nonempty
  · have pos (x : E) : 0 < infDist x B + infDist x A := by
      by_cases hx : x ∈ A
      · exact add_pos_of_pos_of_nonneg ((cb.notMem_iff_infDist_pos nb).mp (sep x hx)) infDist_nonneg
      · exact add_pos_of_nonneg_of_pos infDist_nonneg ((ca.notMem_iff_infDist_pos na).mp hx)
    refine ⟨fun x => infDist x B / (infDist x B + infDist x A),
      (continuous_infDist_pt B).div ((continuous_infDist_pt B).add (continuous_infDist_pt A))
        (fun x => (pos x).ne'),fun x => ⟨div_nonneg infDist_nonneg (pos x).le,
          (div_le_one (pos x)).mpr (le_add_of_nonneg_right infDist_nonneg)⟩,?_,?_⟩
    · intro x hx
      dsimp only
      rw [infDist_zero_of_mem hx,add_zero,div_self ((cb.notMem_iff_infDist_pos nb).mp (sep x hx)).ne']
    · intro x hx
      dsimp only
      rw [infDist_zero_of_mem hx,zero_div]
  exact ⟨fun _ => 1,continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => rfl,
    fun x hx => (nb ⟨x,hx⟩).elim⟩

/-- top.degree.compact-maps.proof (b), cutting off at the frontier. -/
theorem alternative {U : Set E} (_bd : Bornology.IsBounded U) (op : IsOpen U)
    (o : (0:E) ∈ U) (hk : IsCompact K) {T : E → E} (ct : ContinuousOn T (closure U))
    (mt : MapsTo T (closure U) K) :
    (∃ x ∈ closure U, T x = x) ∨ ∃ x ∈ frontier U, ∃ t ∈ Ioo (0:ℝ) 1, x = t • T x := by
  by_contra! h
  let A := {x | x ∈ closure U ∧ ∃ t : unitInterval, x = t.val • T x}
  have ca : IsClosed A := by
    let D : Set (E × unitInterval) := Prod.fst ⁻¹' closure U
    have cl : IsClosed D := isClosed_closure.preimage continuous_fst
    have eq := cl.isClosed_eq continuous_fst.continuousOn
      ((continuous_subtypeVal.comp continuous_snd).continuousOn.smul
        (ct.comp continuous_fst.continuousOn (fun _ hx => hx)))
    convert isClosedMap_fst_of_compactSpace _ eq using 1
    ext x
    simp [A,D]
  have oa : (0:E) ∈ A := ⟨subset_closure o,0,by simp⟩
  have sep : ∀ x ∈ A, x ∉ frontier U := by
    rintro x ⟨hx,t,eq⟩ hb
    rcases t.property.1.eq_or_lt with l|l
    · rw [← l,zero_smul] at eq
      exact hb.2 (op.interior_eq.symm ▸ (eq.symm ▸ o) : x ∈ interior U)
    rcases t.property.2.eq_or_lt with r|r
    · rw [r,one_smul] at eq
      exact h.1 x hx eq.symm
    exact h.2 x hb t ⟨l,r⟩ eq
  obtain ⟨η,cη,mη,one,zero⟩ := cutoff ca isClosed_frontier ⟨_,oa⟩ sep
  let R := U.piecewise (fun x => η x • T x) (fun _ => 0)
  have cr : Continuous R := continuous_piecewise
    (fun x hx => by rw [zero x hx,zero_smul]) (cη.continuousOn.smul ct) continuousOn_const
  let L := (fun p : ℝ × E => p.1 • p.2) '' (Icc 0 1 ×ˢ K)
  have ck : IsCompact (insert (0:E) L) :=
    ((isCompact_Icc.prod hk).image (continuous_fst.smul continuous_snd)).insert _
  have mr : MapsTo R univ (insert (0:E) L) := by
    intro x _
    by_cases hx : x ∈ U
    · rw [show R x = η x • T x from piecewise_eq_of_mem _ _ _ hx]
      exact Or.inr ⟨(η x,T x),⟨mη x,mt (subset_closure hx)⟩,rfl⟩
    · simp [R,hx]
  obtain ⟨x,_,eq⟩ := schauder univ_nonempty isClosed_univ convex_univ ck (subset_univ _)
    cr.continuousOn mr
  have hx : x ∈ U := by
    by_contra n
    have z : (0:E) = x := by simpa [R,n] using eq
    exact n (z ▸ o)
  have e : η x • T x = x := by simpa [R,hx] using eq
  have ha : x ∈ A := ⟨subset_closure hx,⟨η x,mη x⟩,e.symm⟩
  rw [one x ha,one_smul] at e
  exact h.1 _ (subset_closure hx) e


/-- top.degree.compact-maps.proof. Schauder's theorem and the alternative of Leray and Schauder. -/
theorem compact_maps (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∀ C : Set X, C.Nonempty → IsClosed C → Convex ℝ C → ∀ T : X → X, ContinuousOn T C →
      (∃ K ⊆ C, IsCompact K ∧ MapsTo T C K) → ∃ x ∈ C, T x = x) ∧
    ∀ U : Set X, Bornology.IsBounded U → IsOpen U → (0:X) ∈ U → ∀ T : X → X,
      ContinuousOn T (closure U) → (∃ K, IsCompact K ∧ MapsTo T (closure U) K) →
      (∃ x ∈ closure U, T x = x) ∨ ∃ x ∈ frontier U, ∃ t ∈ Ioo (0:ℝ) 1, x = t • T x :=
  ⟨fun _ ne cl cv _ ct ⟨_,sub,hk,mt⟩ => schauder ne cl cv hk sub ct mt,
    fun _ bd op o _ ct ⟨_,hk,mt⟩ => alternative bd op o hk ct mt⟩

end Arche.Lessons.Degree.CompactMaps
