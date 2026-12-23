import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

open Module.End


private theorem extreme (T : H →L[𝕜] H) (hs : T.toLinearMap.IsSymmetric)
    (hc : ∀ u : ℕ → H, (∀ n, ‖u n‖ = 1) →
      ∃ z, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => T (u (d n))) atTop (𝓝 z))
    (ne : T ≠ 0) :
    ∃ r : ℝ, |r| = ‖T‖ ∧ ∃ x : H, x ≠ 0 ∧ T x = (r : 𝕜) • x := by
  let m := ‖T‖
  have hm : 0 < m := norm_pos_iff.mpr ne
  have pick (n : ℕ) : ∃ x : H, ‖x‖ = 1 ∧ m - 1/(n+1 : ℝ) < ‖T x‖ := by
    by_contra! h
    exact (max_lt hm (sub_lt_self m (by positivity : 0 < 1/(n+1 : ℝ)))).not_ge
      (ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_left ..)
        fun x hx => (h x hx).trans (le_max_right ..) : ‖T‖ ≤ _)
  choose u hu lo using pick
  have lim : Tendsto (fun n => ‖T (u n)‖) atTop (𝓝 m) := by
    have l := (tendsto_const_nhds (x := m)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun n => (lo n).le) (fun n => by simpa [hu] using T.le_opNorm (u n))
  let a := (m : 𝕜)^2
  have ha : a ≠ 0 := pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr hm.ne')
  have est (n : ℕ) : ‖T (T (u n)) - a • u n‖^2 ≤ m^4 - m^2 * ‖T (u n)‖^2 := by
    have sym : ⟪T (T (u n)),u n⟫_𝕜 = ⟪T (u n),T (u n)⟫_𝕜 := hs _ _
    rw [norm_sub_sq (𝕜 := 𝕜),inner_smul_right,sym,norm_smul,hu,mul_one]
    unfold a
    rw [← RCLike.ofReal_pow,RCLike.re_ofReal_mul,inner_self_eq_norm_sq,
      RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (show ‖T (T (u n))‖ ≤ m * ‖T (u n)‖ from
      T.le_opNorm _) 2]
  have err : Tendsto (fun n => T (T (u n)) - a • u n) atTop (𝓝 0) := by
    have l := (tendsto_const_nhds (x := m^4)).sub ((lim.pow 2).const_mul (m^2))
    rw [show m^4 - m^2*m^2 = 0 by ring] at l
    have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun n => sq_nonneg _) est
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq,norm_nonneg] using t.sqrt
  obtain ⟨z,d,hd,hz⟩ := hc u hu
  let x := a⁻¹ • T z
  have tx : Tendsto (fun n => u (d n)) atTop (𝓝 x) := by
    have t := ((T.continuous.continuousAt.tendsto.comp hz).sub
      (err.comp hd.tendsto_atTop)).const_smul a⁻¹
    simpa [Function.comp_def,inv_smul_smul₀ ha,x] using t
  have nx : ‖x‖ = 1 := tendsto_nhds_unique tx.norm (by simp [hu])
  have sqx : T (T x) = a • x := by
    have eq : T x = z := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp tx) hz
    rw [eq]
    exact (smul_inv_smul₀ ha (T z)).symm
  by_cases e : T x + (m : 𝕜) • x = 0
  · exact ⟨-m,by rw [abs_neg,abs_of_pos hm],x,norm_ne_zero_iff.mp (by rw [nx]; norm_num),
      by rw [RCLike.ofReal_neg,neg_smul]; exact eq_neg_of_add_eq_zero_left e⟩
  · refine ⟨m,abs_of_pos hm,_,e,?_⟩
    rw [map_add,map_smul T (m : 𝕜),sqx,smul_add,add_comm]
    exact congrArg (fun y => (m : 𝕜) • T x + y) (by unfold a; rw [pow_two,mul_smul])

variable {ι : Type*}

private theorem finiteLarge (T : H →L[𝕜] H)
    (hc : ∀ u : ℕ → H, (∀ n, ‖u n‖ = 1) →
      ∃ z, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => T (u (d n))) atTop (𝓝 z))
    {e : ι → H} (he : Orthonormal 𝕜 e) (r : ι → ℝ)
    (eig : ∀ i, T (e i) = (r i : 𝕜) • e i) (ε : ℝ) (hp : 0 < ε) :
    {i | ε ≤ |r i|}.Finite := by
  by_contra h
  let s := {i | ε ≤ |r i|}
  have inf : Infinite s := Set.infinite_coe_iff.mpr h
  let f := Infinite.natEmbedding s
  obtain ⟨z,d,hd,hz⟩ := hc (fun n => e (f n)) (fun n => he.1 _)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hp
  let i := f (d N)
  let j := f (d (N+1))
  have ne : i.val ≠ j.val := fun eq =>
    N.lt_succ_self.ne (hd.injective (f.injective (Subtype.ext eq)))
  have t : dist (T (e i)) (T (e j)) < ε := hN N le_rfl (N+1) N.le_succ
  rw [dist_eq_norm_sub,eig,eig] at t
  have sq := pow_lt_pow_left₀ t (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [norm_sub_sq (𝕜 := 𝕜),inner_smul_left,inner_smul_right,he.2 ne,
    norm_smul,norm_smul,he.1,he.1,RCLike.norm_ofReal,RCLike.norm_ofReal] at sq
  simp only [mul_zero,map_zero,sub_zero,mul_one] at sq
  nlinarith [show ε ≤ |r i| from i.property,sq_nonneg |r j|]

private theorem ordered (r : ι → ℝ) (nz : ∀ i, r i ≠ 0)
    (fin : ∀ ε : ℝ, 0 < ε → {i | ε ≤ |r i|}.Finite) :
    Countable ι ∧ Tendsto r cofinite (𝓝 0) ∧
      ∃ k : ι ↪ ℕ, ∀ i j, k i < k j → |r j| ≤ |r i| := by
  have cnt : Countable ι := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion (fun n : ℕ => (fin (1/(n+1 : ℝ)) (by positivity)).countable)).mono
    intro i _
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (nz i))
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  refine ⟨cnt,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hp
    change {i | ¬dist (r i) 0 < ε}.Finite
    simpa [Real.dist_eq] using fin ε hp
  · obtain ⟨p,hp⟩ := cnt.exists_injective_nat
    let a : ι → ℝ ×ₗ ℕ := fun i => toLex (-|r i|,p i)
    let s (i : ι) := {j | a j < a i}
    have fs (i : ι) : (s i).Finite := by
      apply (fin _ (abs_pos.mpr (nz i))).subset
      intro j hj
      change |r i| ≤ |r j|
      rcases Prod.Lex.lt_iff.mp hj with h|h
      · exact (neg_lt_neg_iff.mp h).le
      · exact (neg_inj.mp h.1).symm.le
    let k (i : ι) := (s i).ncard
    have lt (i j) (h : a i < a j) : k i < k j :=
      Set.ncard_lt_ncard ⟨fun _ h' => lt_trans h' h, fun h' => lt_irrefl (a i) (h' h)⟩ (fs j)
    have inj : Function.Injective k := by
      intro i j eq
      rcases lt_trichotomy (a i) (a j) with h|h|h
      · exact ((lt i j h).ne eq).elim
      · exact hp (congrArg (fun z => (ofLex z).2) h)
      · exact ((lt j i h).ne eq.symm).elim
    refine ⟨⟨k,inj⟩,fun i j hij => le_of_not_gt fun h => ?_⟩
    exact (lt j i (Prod.Lex.left _ _ (neg_lt_neg h))).not_ge hij.le

variable [CompleteSpace H]


variable {e : ι → H}
private theorem synthesize (he : Orthonormal 𝕜 e) (a : ι → 𝕜)
    (ha : Summable fun i => ‖a i‖^2) :
    ∃ z : H, HasSum (fun i => a i • e i) z ∧ ∀ i, ⟪e i,z⟫_𝕜 = a i := by
  have h : Summable fun i => a i • e i :=
    (he.orthogonalFamily.summable_iff_norm_sq_summable a).mpr ha
  refine ⟨_,h.hasSum,fun i => ?_⟩
  have t := (tendsto_const_nhds (x := e i)).inner (𝕜 := 𝕜) h.hasSum
  apply tendsto_nhds_unique t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  exact (he.inner_right_sum a (hs (Finset.mem_singleton_self i))).symm

omit [CompleteSpace H] in
private theorem perp_iff (e : ι → H) (x : H) :
    x ∈ (span 𝕜 (Set.range e)).topologicalClosureᗮ ↔ ∀ i, ⟪e i,x⟫_𝕜 = 0 := by
  rw [orthogonal_closure,mem_orthogonal]
  refine ⟨fun h i => h _ (subset_span (Set.mem_range_self i)),fun h y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul r x _ hx => rw [inner_smul_left,hx,mul_zero]


private theorem expansion (T : H →L[𝕜] H) (hs : T.toLinearMap.IsSymmetric)
    (hc : ∀ u : ℕ → H, (∀ n, ‖u n‖ = 1) →
      ∃ z, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => T (u (d n))) atTop (𝓝 z))
    (e : ι → H) (he : Orthonormal 𝕜 e) (r : ι → ℝ) (nz : ∀ i, r i ≠ 0)
    (eig : ∀ i, T (e i) = (r i : 𝕜) • e i)
    (full : ∀ t : ℝ, t ≠ 0 → eigenspace T.toLinearMap (t : 𝕜) ≤
      (span 𝕜 (Set.range e)).topologicalClosure) :
    (∀ x, HasSum (fun i => (r i : 𝕜) • ⟪e i,x⟫_𝕜 • e i) (T x)) ∧
    (∀ x, T x = 0 ↔ ∀ i, ⟪e i,x⟫_𝕜 = 0) := by
  let M := (span 𝕜 (Set.range e)).topologicalClosure
  have coeff (i : ι) (x : H) : ⟪e i,T x⟫_𝕜 = (r i : 𝕜) * ⟪e i,x⟫_𝕜 := by
    rw [show ⟪e i,T x⟫_𝕜 = ⟪T (e i),x⟫_𝕜 from (hs _ _).symm,eig,inner_smul_left,
      RCLike.conj_ofReal]
  have stable : ∀ x ∈ Mᗮ, T x ∈ Mᗮ := fun x hx => (perp_iff e _).mpr
    fun i => by rw [coeff,(perp_iff e x).mp hx i,mul_zero]
  let S : Mᗮ →L[𝕜] Mᗮ := T.restrict stable
  have zero : S = 0 := by
    by_contra hn
    have sym : S.toLinearMap.IsSymmetric := fun x y => hs x y
    have comp : ∀ u : ℕ → Mᗮ, (∀ n, ‖u n‖ = 1) →
        ∃ z, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => S (u (d n))) atTop (𝓝 z) := by
      intro u hu
      obtain ⟨z,d,hd,hz⟩ := hc (fun n => u n) hu
      have hz' : z ∈ Mᗮ := M.isClosed_orthogonal.mem_of_tendsto hz
        (Eventually.of_forall fun n => stable _ (u (d n)).property)
      exact ⟨⟨z,hz'⟩,d,hd,tendsto_subtype_rng.mpr hz⟩
    obtain ⟨t,ht,x,hx,eq⟩ := extreme S sym comp hn
    have tn : t ≠ 0 := abs_pos.mp (ht.symm ▸ norm_pos_iff.mpr hn)
    have mem : (x : H) ∈ M := full t tn (mem_eigenspace_iff.mpr (congrArg Subtype.val eq))
    exact hx (Subtype.ext (Submodule.disjoint_def.mp M.orthogonal_disjoint _ mem x.property))
  have kill (x : H) (h : ∀ i, ⟪e i,x⟫_𝕜 = 0) : T x = 0 :=
    by
      let y : Mᗮ := ⟨x,(perp_iff e x).mpr h⟩
      have eq : S y = 0 := by rw [zero]; rfl
      exact congrArg (fun w : Mᗮ => (w : H)) eq
  constructor
  · intro x
    obtain ⟨z,hz,eq⟩ := synthesize he _ (he.inner_products_summable x)
    have t := kill (x-z) (fun i => by rw [inner_sub_right,eq,sub_self])
    rw [map_sub,sub_eq_zero] at t
    rw [t]
    simpa only [map_smul,eig,smul_comm (r _ : 𝕜)] using hz.mapL T
  · intro x
    refine ⟨fun h i => ?_,kill x⟩
    have t := (coeff i x).symm
    rw [h,inner_zero_right] at t
    exact (mul_eq_zero.mp t).resolve_left (RCLike.ofReal_ne_zero.mpr (nz i))

universe u

/-- ana.hilbert.spectral.proof. The embedding numbers the family in decreasing
absolute value. Cofinite convergence is convergence along any infinite listing. -/
theorem spectral {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E) (hs : T.toLinearMap.IsSymmetric)
    (hc : ∀ (v : ℕ → E) (C : ℝ), (∀ n, ‖v n‖ ≤ C) →
      ∃ z, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => T (v (d n))) atTop (𝓝 z)) :
    (∀ z : 𝕜, HasEigenvalue T.toLinearMap z → ∃ t : ℝ, z = (t : 𝕜)) ∧
    (∀ z : 𝕜, z ≠ 0 → FiniteDimensional 𝕜 (eigenspace T.toLinearMap z)) ∧
    ∃ (I : Type u) (e : I → E) (r : I → ℝ), Orthonormal 𝕜 e ∧
      (∀ i, r i ≠ 0) ∧ (∀ i, T (e i) = (r i : 𝕜) • e i) ∧
      (Countable I ∧ Tendsto r cofinite (𝓝 0) ∧
        ∃ k : I ↪ ℕ, ∀ i j, k i < k j → |r j| ≤ |r i|) ∧
      (∀ x, HasSum (fun i => (r i : 𝕜) • ⟪e i,x⟫_𝕜 • e i) (T x)) ∧
      (∀ x, T x = 0 ↔ ∀ i, ⟪e i,x⟫_𝕜 = 0) := by
  have comp := fun (v : ℕ → E) (h : ∀ n, ‖v n‖ = 1) => hc v 1 (fun n => (h n).le)
  have realEig (z : 𝕜) (h : HasEigenvalue T.toLinearMap z) :=
    RCLike.conj_eq_iff_real.mp (hs.conj_eigenvalue_eq_self h)
  let J := {r : ℝ // r ≠ 0}
  let W := fun t : J => eigenspace T.toLinearMap (t.val : 𝕜)
  have complete (t : J) : CompleteSpace (W t) := by
    exact (T.isClosed_eigenspace (t.val : 𝕜)).completeSpace_coe
  choose s b _ using fun t : J => exists_hilbertBasis 𝕜 (W t)
  let I := Σ t : J, ↥(s t)
  let e : I → E := fun i => (b i.1 i.2 : E)
  let r : I → ℝ := fun i => i.1.val
  have nz (i : I) : r i ≠ 0 := i.1.property
  have eig (i : I) : T (e i) = (r i : 𝕜) • e i :=
    mem_eigenspace_iff.mp (b i.1 i.2).property
  have he : Orthonormal 𝕜 e := by
    refine ⟨fun i => (b i.1).orthonormal.1 i.2,?_⟩
    rintro ⟨a,i⟩ ⟨c,j⟩ h
    by_cases eq : a = c
    · subst c
      exact (b a).orthonormal.2 (show i ≠ j from fun h' => h (by rw [h']))
    · have diff : (a.val : 𝕜) ≠ (c.val : 𝕜) :=
        fun q => eq (Subtype.ext (RCLike.ofReal_inj.mp q))
      exact hs.orthogonalFamily_eigenspaces diff (b a i) (b c j)
  have fin := finiteLarge T comp he r eig
  have cover (t : J) (V : Submodule 𝕜 E) (closed : IsClosed (V : Set E))
      (mem : ∀ i : s t, e ⟨t,i⟩ ∈ V) : W t ≤ V := by
    intro x hx
    have h := ((b t).hasSum_repr ⟨x,hx⟩).mapL (W t).subtypeL
    apply closed.mem_of_tendsto h
    exact Eventually.of_forall fun f => V.sum_mem fun i _ => by
      rw [map_smul]
      exact V.smul_mem _ (mem i)
  have large (ε : ℝ) (hp : 0 < ε) : ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
      ∀ t : J, ε ≤ |t.val| → W t ≤ V := by
    let V := span 𝕜 (e '' {i | ε ≤ |r i|})
    have fv : FiniteDimensional 𝕜 V := Module.Finite.span_of_finite _ ((fin ε hp).image e)
    exact ⟨V,fv,fun t ht => cover t V V.isClosed_of_finiteDimensional
      (fun i => subset_span ⟨⟨t,i⟩,ht,rfl⟩)⟩
  refine ⟨realEig,?_,I,e,r,he,nz,eig,ordered r nz fin,expansion T hs comp e he r nz eig ?_⟩
  · intro z hz
    by_cases h : HasEigenvalue T.toLinearMap z
    · obtain ⟨t,rfl⟩ := realEig z h
      have ht := RCLike.ofReal_ne_zero.mp hz
      obtain ⟨V,hV,hsub⟩ := large |t| (abs_pos.mpr ht)
      have le := hsub ⟨t,ht⟩ le_rfl
      exact FiniteDimensional.of_injective (inclusion le) (inclusion_injective le)
    · have eq : eigenspace T.toLinearMap z = ⊥ := not_ne_iff.mp h
      rw [eq]
      infer_instance
  · intro t ht
    exact cover ⟨t,ht⟩ _ (isClosed_topologicalClosure _) fun i =>
      le_topologicalClosure _ (subset_span (Set.mem_range_self (f := e) (⟨⟨t,ht⟩,i⟩ : I)))

end Arche.Lessons.HilbertSpaces.Spectral
