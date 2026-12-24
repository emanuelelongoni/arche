import Arche.Lessons.Manifolds.BoundaryParameter

/-! Connected manifolds with boundary of dimension one: the end of step 3, and step 4. Steps 1 and 2
are in `BoundaryEnds`, the continuation to the ends is in `BoundaryParameter`. -/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.OneManifoldsBoundary
open UnitLength OneManifolds BoundaryEnds BoundaryParameter

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M]

/-- The shape of `M`: with the parameter `s (t - e)`, which starts at a boundary point, `M` is
`[0, c]` with two boundary points, or `[0, c)`, or `[0, ∞)`. -/
theorem shape [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hb : ((𝓡∂ 1).boundary M).Nonempty) :
    (∃ c > 0, Nonempty (Param M (Icc 0 c)) ∧ ((𝓡∂ 1).boundary M).ncard = 2) ∨
      (∃ c > 0, Nonempty (Param M (Ico 0 c))) ∨ Nonempty (Param M (Ici 0)) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 1)
  obtain ⟨L⟩ := Len.exist (I := 𝓡∂ 1) (M := M) (by simp)
  obtain ⟨C₀, hU, oK⟩ := innerChart L hb
  let X (p : M) (hp : p ∈ (𝓡∂ 1).boundary M) : EndAt C₀ p := (ends hU oK hp).some
  obtain ⟨P, hP⟩ := whole_param (X := X) hU oK
  obtain ⟨p, hp⟩ := hb
  let Y := X p hp
  let A : Set ℝ := (fun r => Y.s * r + Y.e) ⁻¹' C₀.K
  have ocA : A.OrdConnected := affine_interval C₀.ocK _ _
  have oA : IsOpen A := oK.preimage (by fun_prop)
  let J : Set ℝ := (fun r => Y.s * r + Y.e) ⁻¹' range (whole X)
  have i1 (t : ℝ) : Y.s * (Y.s * (t - Y.e)) + Y.e = t := by linear_combination (t - Y.e) * Y.ss
  have i2 (r : ℝ) : Y.s * (Y.s * r + Y.e - Y.e) = r := by linear_combination r * Y.ss
  let Q : Param M J := P.change (fun t => Y.s * (t - Y.e)) (fun r => Y.s * r + Y.e)
    (by fun_prop) (by fun_prop) (fun t ht => by
      change Y.s * (Y.s * (t - Y.e)) + Y.e ∈ range (whole X); rwa [i1]) (fun r hr => hr)
    (fun t _ => i1 t) (fun r _ => i2 r)
  have AJ : A ⊆ J := fun r hr => ⟨C₀.τ (Y.s * r + Y.e), by
    rw [whole_inner (hU ▸ C₀.maps_inv hr), C₀.right hr]⟩
  have J0 : (0 : ℝ) ∈ J := ⟨p, by
    change whole X p = Y.s * 0 + Y.e
    rw [whole_boundary hp, mul_zero, zero_add]⟩
  have Jn : ∀ r ∈ J, 0 ≤ r := by
    rintro r ⟨x, hx⟩
    have := whole_side (X := X) hU Y x
    rwa [hx, i2] at this
  have Apos : ∀ r ∈ A, 0 < r := fun r hr => by simpa only [i2] using Y.side _ hr
  have small : Ioo 0 Y.δ ⊆ A := fun r hr => (Y.near r hr).1
  by_cases two : ∃ q, q ∈ (𝓡∂ 1).boundary M ∧ q ≠ p
  · obtain ⟨q, hq, ne⟩ := two
    let Z := X q hq
    have opp : ∀ z (hz : z ∈ (𝓡∂ 1).boundary M), z ≠ p → (X z hz).s = -Y.s := fun z hz n => by
      have : (X z hz).s ≠ Y.s := fun h => n ((X z hz).unique Y h)
      rcases (X z hz).sign with a | a <;> rcases Y.sign with b | b <;> rw [a, b] at this ⊢ <;>
        first | exact (this rfl).elim | norm_num
    have sZ : Z.s = -Y.s := opp q hq ne
    let c := Y.s * (Z.e - Y.e)
    have ec : Y.s * c + Y.e = Z.e := i1 Z.e
    have cJ : c ∈ J := ⟨q, by rw [whole_boundary hq]; exact ec.symm⟩
    have c0 : 0 < c := (Jn c cJ).lt_of_ne fun h => ne (whole_injective (X := X) hU (by
      rw [whole_boundary hq, whole_boundary hp]
      change Z.e = Y.e
      rw [← ec, ← h, mul_zero, zero_add]))
    have near_c : ∀ ρ ∈ Ioo 0 Z.δ, c - ρ ∈ A := fun ρ hρ => by
      have := (Z.near ρ hρ).1
      rw [sZ, ← ec] at this
      change Y.s * (c - ρ) + Y.e ∈ C₀.K
      convert this using 1
      ring
    have mid : Ioo 0 c ⊆ A := by
      intro r hr
      obtain ⟨a, a0, a1⟩ := exists_between (lt_min hr.1 Y.pos)
      obtain ⟨b, b0, b1⟩ := exists_between (lt_min (sub_pos.mpr hr.2) Z.pos)
      rw [lt_min_iff] at a1 b1
      exact ocA.out (small ⟨a0, a1.2⟩) (near_c b ⟨b0, b1.2⟩) ⟨a1.1.le, by linarith⟩
    have eJ : J = Icc 0 c := by
      refine Subset.antisymm (fun r hr => ⟨Jn r hr, ?_⟩) fun r hr => ?_
      · obtain ⟨x, hx⟩ := hr
        have := whole_side (X := X) hU Z x
        rw [hx, sZ, ← ec] at this
        nlinarith [Y.ss]
      · rcases hr.1.eq_or_lt with h | h
        · exact h ▸ J0
        rcases hr.2.eq_or_lt with h' | h'
        · exact h' ▸ cJ
        · exact AJ (mid ⟨h, h'⟩)
    refine .inl ⟨c, c0, ⟨eJ ▸ Q⟩, ?_⟩
    have : (𝓡∂ 1).boundary M = {p, q} := by
      ext z
      constructor
      · intro hz
        by_cases h : z = p
        · exact .inl h
        · exact .inr ((X z hz).unique Z ((opp z hz h).trans sZ.symm))
      · rintro (rfl | rfl)
        · exact hp
        · exact hq
    rw [this, ncard_pair ne.symm]
  · push Not at two
    have eJ : J = insert 0 A := by
      refine Subset.antisymm ?_ (insert_subset J0 AJ)
      rintro r ⟨x, hx⟩
      rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with h | h
      · right
        change Y.s * r + Y.e ∈ C₀.K
        change whole X x = Y.s * r + Y.e at hx
        rw [← hx, whole_inner h]
        exact C₀.maps (hU ▸ h)
      · left
        obtain rfl := two x h
        rw [← i2 r]
        change whole X x = Y.s * r + Y.e at hx
        rw [← hx, whole_boundary h, sub_self, mul_zero]
    right
    have nA : A.Nonempty := (nonempty_Ioo.mpr Y.pos).mono small
    have fill {r b : ℝ} (hr : 0 < r) (hb : b ∈ A) (h : r ≤ b) : r ∈ A := by
      obtain ⟨a, a0, a1⟩ := exists_between (lt_min hr Y.pos)
      rw [lt_min_iff] at a1
      exact ocA.out (small ⟨a0, a1.2⟩) hb ⟨a1.1.le, h⟩
    by_cases bd : BddAbove A
    · left
      have lt : ∀ r ∈ A, r < sSup A := fun r hr => by
        obtain ⟨r', h, h'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
          (oA.mem_nhds hr)).and (self_mem_nhdsWithin : Ioi r ∈ 𝓝[>] r)).exists
        exact lt_of_lt_of_le h' (le_csSup bd h)
      obtain ⟨a, ha⟩ := nA
      have c0 := (Apos a ha).trans (lt a ha)
      refine ⟨sSup A, c0, ⟨?_⟩⟩
      have : J = Ico 0 (sSup A) := by
        rw [eJ]
        refine Subset.antisymm (insert_subset ⟨le_rfl, c0⟩ fun r hr => ⟨(Apos r hr).le, lt r hr⟩) ?_
        intro r hr
        rcases hr.1.eq_or_lt with h | h
        · exact .inl h.symm
        · obtain ⟨b, hb, h'⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ hr.2
          exact .inr (fill h hb h'.le)
      exact this ▸ Q
    · right
      have : J = Ici 0 := by
        rw [eJ]
        refine Subset.antisymm (insert_subset self_mem_Ici fun r hr => (Apos r hr).le) ?_
        intro r hr
        rcases (mem_Ici.mp hr).eq_or_lt with h | h
        · exact .inl h.symm
        · obtain ⟨b, hb, h'⟩ := not_bddAbove_iff.mp bd r
          exact .inr (fill h hb h'.le)
      exact ⟨this ▸ Q⟩

/-- Step 3: `M` is diffeomorphic to `[0, 1]` or to `[0, 1)`. -/
theorem connected [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hb : ((𝓡∂ 1).boundary M).Nonempty) :
    (CompactSpace M → Nonempty (M ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1) ∧
      ((𝓡∂ 1).boundary M).ncard = 2) ∧
    (¬ CompactSpace M → Nonempty (M ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ halfOpen)) := by
  rcases shape hb with ⟨c, hc, ⟨P⟩, two⟩ | ⟨c, hc, ⟨P⟩⟩ | ⟨⟨P⟩⟩
  · refine ⟨fun _ => ⟨⟨(P.change (J' := Icc 0 1) (fun t => t / c) (fun t => t * c) (by fun_prop)
      (by fun_prop) (fun t ht => ⟨div_nonneg ht.1 hc.le, (div_le_one hc).mpr ht.2⟩)
      (fun t ht => ⟨mul_nonneg ht.1 hc.le, by nlinarith [ht.2]⟩)
      (fun t _ => div_mul_cancel₀ t hc.ne') (fun t _ => mul_div_cancel_right₀ t hc.ne')).closed⟩,
      two⟩, fun n => (n (P.compactSpace isCompact_Icc)).elim⟩
  · refine ⟨fun _ => absurd (isCompact_Ico_iff.mp P.compact) (not_le.mpr hc), fun _ =>
      ⟨(P.change (J' := Ico 0 1) (fun t => t / c) (fun t => t * c) (by fun_prop)
      (by fun_prop) (fun t ht => ⟨div_nonneg ht.1 hc.le, (div_lt_one hc).mpr ht.2⟩)
      (fun t ht => ⟨mul_nonneg ht.1 hc.le, by nlinarith [ht.2]⟩)
      (fun t _ => div_mul_cancel₀ t hc.ne') (fun t _ => mul_div_cancel_right₀ t hc.ne')).half⟩⟩
  · refine ⟨fun _ => absurd P.compact.bddAbove (not_bddAbove_Ici 0), fun _ =>
      ⟨(P.change (J' := Ico 0 1) (fun t => t / (1 + t)) (fun t => t / (1 - t)) ?_ ?_ ?_ ?_ ?_
        ?_).half⟩⟩
    · exact contDiffOn_id.div (by fun_prop) fun t ht => by
        have := mem_Ici.mp ht; linarith
    · exact contDiffOn_id.div (by fun_prop) fun t ht => by linarith [ht.2]
    · intro t ht
      have := mem_Ici.mp ht
      exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
    · exact fun t ht => div_nonneg ht.1 (by linarith [ht.2])
    · intro t ht
      have h := mem_Ici.mp ht
      have : 1 + t ≠ 0 := by linarith
      field_simp
      ring
    · intro t ht
      have : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp
      ring

/-! ### Step 4: the parity -/

/-- In a compact manifold with boundary of dimension one each component has two boundary points or
none. -/
theorem component [T2Space M] [SecondCountableTopology M] [CompactSpace M] (x : M) :
    ((𝓡∂ 1).boundary M ∩ connectedComponent x).ncard = 2 ∨
      (𝓡∂ 1).boundary M ∩ connectedComponent x = ∅ := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) M
  let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have cU : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have e : (𝓡∂ 1).boundary M ∩ connectedComponent x = Subtype.val '' (𝓡∂ 1).boundary U := by
    rw [(𝓡∂ 1).boundary_open, inter_comm]
    exact (Subtype.image_preimage_coe (U : Set M) _).symm
  rw [e]
  rcases ((𝓡∂ 1).boundary U).eq_empty_or_nonempty with h | h
  · exact .inr (by rw [h, image_empty])
  · exact .inl (by rw [ncard_image_of_injective _ Subtype.val_injective]; exact ((connected h).1 cU).2)

/-- A set that meets each of finitely many components in two points or none has an even number of
elements. -/
theorem even_of_components {T : Type*} [TopologicalSpace T] [Finite (ConnectedComponents T)]
    {B : Set T} (h : ∀ x, (B ∩ connectedComponent x).ncard = 2 ∨ B ∩ connectedComponent x = ∅) :
    B.Finite ∧ Even B.ncard := by
  classical
  have := Fintype.ofFinite (ConnectedComponents T)
  have fib (x : T) : B ∩ ((↑) : T → ConnectedComponents T) ⁻¹' {(x : ConnectedComponents T)} =
      B ∩ connectedComponent x := by rw [connectedComponents_preimage_singleton]
  have fin : B.Finite := by
    have : B = ⋃ c : ConnectedComponents T, B ∩ ((↑) : T → ConnectedComponents T) ⁻¹' {c} := by
      ext x; simp
    rw [this]
    refine finite_iUnion fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [fib]
    rcases h x with h | h
    · exact finite_of_ncard_ne_zero (by omega)
    · exact h ▸ finite_empty
  refine ⟨fin, ?_⟩
  rw [ncard_eq_toFinset_card B fin, Finset.card_eq_sum_card_fiberwise
    (f := ((↑) : T → ConnectedComponents T)) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.even_sum _ fun c _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [← ncard_coe_finset, Finset.coe_filter]
  have e : {a | a ∈ fin.toFinset ∧ (a : ConnectedComponents T) = x} = B ∩ connectedComponent x := by
    rw [← fib]
    ext a
    simp
  rw [e]
  rcases h x with h | h
  · exact h ▸ even_two
  · rw [h, ncard_empty]; exact Even.zero

/-- geo.manifolds.one-manifolds-boundary.proof. A connected manifold with nonempty boundary of
dimension one is diffeomorphic to `[0, 1]` if it is compact, and to `[0, 1)` if not. A compact
manifold with boundary of dimension one has finitely many components, each with two boundary points
or none, and so an even number of boundary points. -/
theorem oneManifoldsBoundary [T2Space M] [SecondCountableTopology M] :
    (ConnectedSpace M → ((𝓡∂ 1).boundary M).Nonempty →
      (CompactSpace M → Nonempty (M ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1)) ∧
      (¬ CompactSpace M → Nonempty (M ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ halfOpen))) ∧
    (CompactSpace M → Finite (ConnectedComponents M) ∧
      (∀ x : M, ((𝓡∂ 1).boundary M ∩ connectedComponent x).ncard = 2 ∨
        (𝓡∂ 1).boundary M ∩ connectedComponent x = ∅) ∧
      ((𝓡∂ 1).boundary M).Finite ∧ Even ((𝓡∂ 1).boundary M).ncard) := by
  refine ⟨fun _ hb => ⟨fun h => ((connected hb).1 h).1, (connected hb).2⟩, fun _ => ?_⟩
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) M
  exact ⟨inferInstance, component, even_of_components component⟩

end Arche.Lessons.Manifolds.OneManifoldsBoundary
