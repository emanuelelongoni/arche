import Arche.Lessons.RiemannSurfaces.MonodromyLists

/-! Steps 2 and 3 of `geo.riemann-surfaces.monodromy.proof`: every list belongs to a map, the
cycles are the points over `s i`, and the Euler number. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyCycles
noncomputable section
open Set Topology FundamentalGroup Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesUnique Arche.Lessons.RiemannSurfaces.PuncturesDisc
  Arche.Lessons.RiemannSurfaces.PuncturesSheets Arche.Lessons.RiemannSurfaces.PuncturesChart
  Arche.Lessons.RiemannSurfaces.Punctures Arche.Lessons.RiemannSurfaces.Canonical
  Arche.Lessons.Coverings.Classification MonodromyPlace MonodromyStandard MonodromyAction
  MonodromyRestrict MonodromyLists RiemannHurwitz RiemannHurwitzTriangles RiemannHurwitzInvariance
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

section Filled
variable {Y E X : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace E]
  {S : Set Y} {p : E → ↥Sᶜ} {ι : E → X} {f : X → Y} {d : ℕ}

/-- If a covering with `d` sheets is filled in to a map of degree `d`, then the map is ramified only
over `S`, and `E` is all that lies over the complement of `S`. -/
lemma Filled.ramified (h : Filled p ι f) (hd : IsDegree f d)
    (card : ∀ y, Nat.card (p ⁻¹' {y}) = d) : Ramified S d f ∧ range ι = f ⁻¹' Sᶜ := by
  classical
  have hn := not_constant hd
  have key (y : ↥Sᶜ) : (f ⁻¹' {y.1}) = ι '' (p ⁻¹' {y}) ∧ ∀ x ∈ f ⁻¹' {y.1}, ram f x = 1 := by
    obtain ⟨fi, e⟩ := hd y.1
    have sub : ι '' (p ⁻¹' {y}) ⊆ f ⁻¹' {y.1} := by
      rintro _ ⟨e, he, rfl⟩
      exact (h.agrees e).trans (congrArg Subtype.val he)
    have c1 : (ι '' (p ⁻¹' {y})).ncard = d := by
      rw [ncard_image_of_injective _ h.emb.injective, ← Nat.card_coe_set_eq, card]
    have c2 := ncard_le_ncard sub fi
    rw [finsum_mem_eq_finite_toFinset_sum _ fi] at e
    have pos (x) (_ : x ∈ fi.toFinset) : 1 ≤ ram f x := ram_pos h.holo hn x
    have c3 := Finset.sum_le_sum pos
    rw [e, Finset.sum_const, smul_eq_mul, mul_one, ← ncard_eq_toFinset_card _ fi] at c3
    refine ⟨(eq_of_subset_of_ncard_le sub (by omega) fi).symm, fun x hx => ?_⟩
    have c4 : ∑ x ∈ fi.toFinset, 1 = ∑ x ∈ fi.toFinset, ram f x := by
      rw [e, Finset.sum_const, smul_eq_mul, mul_one, ← ncard_eq_toFinset_card _ fi]; omega
    exact ((Finset.sum_eq_sum_iff_of_le pos).mp c4 x (by simpa using hx)).symm
  refine ⟨⟨h.holo, hd, fun x hx => ?_⟩, ?_⟩
  · by_contra hS
    exact hx.ne' ((key ⟨f x, hS⟩).2 x rfl)
  · ext x
    constructor
    · rintro ⟨e, rfl⟩; rw [mem_preimage, h.agrees]; exact (p e).2
    · intro hx
      have : x ∈ f ⁻¹' {f x} := rfl
      rw [(key ⟨f x, hx⟩).1] at this
      exact image_subset_range _ _ this

/-- The points over `s` are the cycles also for a filled covering that was not constructed. -/
lemma cyclesOver (hS : S.Finite) [ConnectedSpace E] (hp : IsCoveringMap p)
    (fin : ∀ y, Finite (p ⁻¹' {y})) (card : ∀ y, Nat.card (p ⁻¹' {y}) = d) (h : Filled p ι f)
    {t : Y} (ht : t ∈ S) {c : OpenPartialHomeomorph Y ℂ} (hc : IsDisc S t c) (u : DS) :
    ∃ B : Cycles (turnPerm hp hc ht u) ≃ ↥(f ⁻¹' {t}),
      ∀ e, ram f (B ⟦e⟧).1 = {e' | (turnPerm hp hc ht u).SameCycle e e'}.ncard := by
  obtain ⟨X₀, _, _, _, _, _, _, ι₀, f₀, ⟨fil, -⟩, uni, cyc⟩ := punctures hS hp d fin card
  obtain ⟨⟨φ, ⟨h1, h2, h3⟩, -⟩, h4⟩ := uni X ι f h
  obtain rfl := h4 φ h3
  obtain ⟨B, hB⟩ := (cyc t ht).2 c hc u
  let Φ : ↥((f ∘ φ) ⁻¹' {t}) ≃ ↥(f ⁻¹' {t}) := φ.toEquiv.subtypeEquiv fun x => Iff.rfl
  refine ⟨B.trans Φ, fun e => ?_⟩
  rw [← (hB e).1, ram_comp (h.holo _) (h1 _), ram_iso φ h1 h2, mul_one]
  rfl
end Filled

variable {k d : ℕ} {s : Fin (k + 1) → Sph} {b : ↥(range s)ᶜ}
  {γ : Fin (k + 1) → FundamentalGroup ↥(range s)ᶜ b} {σ : Fin (k + 1) → Equiv.Perm (Fin d)}

/-- Every admissible list belongs to a map: the homomorphism given by the list has a stabiliser, this
belongs to a covering, and the covering is filled in. -/
theorem realised (hd : 1 ≤ d) (hγ : Standard s b γ) (hσ : Admissible σ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
      (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (f : X → Sph),
      Ramified (range s) d f ∧ Describes γ f σ := by
  have fs := finite_range s
  obtain ⟨R, hR⟩ := exists_hom hγ.prod hγ.free hσ.prod
  let z : Fin d := ⟨0, hd⟩
  let H := (MulAction.stabilizer (Equiv.Perm (Fin d)) z).comap R
  have hH (g) : g ∈ H ↔ R g z = z := Iff.rfl
  obtain ⟨lp, sm⟩ := complement_local fs
  have : PathConnectedSpace ↥(range s)ᶜ := by
    have := complement_connected fs
    exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨E, _, _, p, hp, e, he, -⟩ := realize H sm
  have tz (y) : ∃ g, R g z = y := by
    obtain ⟨g, hg, h⟩ := hσ.transitive z y
    have : Subgroup.closure (range σ) ≤ R.range := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact ⟨_, hR i⟩
    obtain ⟨g, rfl⟩ := this hg
    exact ⟨g, h⟩
  obtain ⟨ν, -, hν⟩ := matching (hp.monodromyPerm b) R e z (transit hp e) tz fun g => by
    rw [← fixed, he, hH]
  have fc (y : ↥(range s)ᶜ) : Finite (p ⁻¹' {y}) ∧ Nat.card (p ⁻¹' {y}) = d := by
    let q := PathConnectedSpace.somePath b y
    let T : p ⁻¹' {b} ≃ p ⁻¹' {y} := 
      { toFun := hp.monodromy (.mk q)
        invFun := hp.monodromy (Path.Homotopic.Quotient.mk q).symm
        left_inv := fun x => by
          rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl]; rfl
        right_inv := fun x => by
          rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl]; rfl }
    exact ⟨.of_equiv _ (ν.symm.trans T), by rw [← Nat.card_congr (ν.symm.trans T), Nat.card_fin]⟩
  obtain ⟨X, _, _, _, _, _, _, ι, f, ⟨fil, deg⟩, -⟩ :=
    punctures.{0, 0, 0} fs hp d (fun y => (fc y).1) fun y => (fc y).2
  obtain ⟨ra, rg⟩ := Filled.ramified fil deg fun y => (fc y).2
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, ra, ?_⟩
  have hp' := cov fs ra
  let F : C(E, f ⁻¹' (range s)ᶜ) := ⟨fun e => ⟨ι e, rg ▸ mem_range_self e⟩, by
    have := fil.emb.continuous; fun_prop⟩
  have bij : Function.Bijective F := by
    refine ⟨fun x y h => fil.emb.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨e, he⟩ : y.1 ∈ range ι := by rw [rg]; exact y.2
    exact ⟨e, Subtype.ext he⟩
  obtain ⟨T, -, hT⟩ := fibres hp hp' F (by ext e; exact fil.agrees e) bij b
  refine ⟨hp', T.symm.trans ν, fun i x => ?_⟩
  obtain ⟨x, rfl⟩ := T.surjective x
  rw [← hT]
  simp only [Equiv.trans_apply, T.symm_apply_apply, hν, hR]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {f : X → Sph}

/-- The points over `s i` are the cycles of `σ i`, and the ramification index is the length. -/
theorem lengths (hγ : Standard s b γ) (hf : Ramified (range s) d f) (h : Describes γ f σ)
    (i : Fin (k + 1)) : ∃ B : Cycles (σ i) ≃ ↥(f ⁻¹' {s i}),
      ∀ x, ram f (B ⟦x⟧).1 = {y | (σ i).SameCycle x y}.ncard := by
  have fs := finite_range s
  obtain ⟨hp, ν, hν⟩ := h
  obtain ⟨c, hc, u, α, e⟩ := hγ.around i
  have := path_connected fs hf
  obtain ⟨B, hB⟩ := cyclesOver fs hp (fun y => (fin_card fs hf y).1) (fun y => (fin_card fs hf y).2)
    (filled fs hf) (mem_range_self i) hc u
  let A : (range s)ᶜ.restrictPreimage f ⁻¹' {b} ≃
      (range s)ᶜ.restrictPreimage f ⁻¹' {pt hc (mem_range_self i) u} :=
    { toFun := hp.monodromy α
      invFun := hp.monodromy α.symm
      left_inv := fun x => by
        rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl]; rfl
      right_inv := fun x => by
        rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl]; rfl }
  have hA (x) : A (hp.monodromyPerm b (γ i) x) = turnPerm hp hc (mem_range_self i) u (A x) := by
    rw [e]
    have (q : Path.Homotopic.Quotient b b) : hp.monodromyPerm b (fromPath q) x = hp.monodromy q x := by
      rw [IsCoveringMap.coe_monodromyPerm]
    rw [this, hp.monodromy_trans_apply, hp.monodromy_trans_apply]
    refine (A.apply_symm_apply _).trans ?_
    rw [turnPerm, IsCoveringMap.coe_monodromyPerm]
    rfl
  obtain ⟨C, hC, nC⟩ := cycles_transfer (σ := σ i)
      (τ := turnPerm hp hc (mem_range_self i) u) (ν.symm.trans A) fun x => by
    obtain ⟨x, rfl⟩ := ν.surjective x
    rw [← hν]
    simp only [Equiv.trans_apply, ν.symm_apply_apply, hA]
  refine ⟨C.trans B, fun x => ?_⟩
  rw [nC, ← hB, Equiv.trans_apply, hC]

/-- Step 3: the Euler number. -/
theorem euler (hs : Function.Injective s) (hγ : Standard s b γ) (hf : Ramified (range s) d f)
    (h : Describes γ f σ) : Nonempty (Triangulation X) ∧ ∀ 𝒯 : Triangulation X,
      𝒯.χ = 2 * d - ∑ i, ((d : ℤ) - Nat.card (Cycles (σ i))) := by
  classical
  have hn := not_constant hf.degree
  obtain ⟨𝒯₀, e⟩ := from_sphere hf.holo hn hf.degree
  refine ⟨⟨𝒯₀⟩, fun 𝒯 => ?_⟩
  rw [invariant 𝒯 𝒯₀, e]
  congr 1
  have fin (i) : (f ⁻¹' {s i}).Finite := (hf.degree (s i)).1
  have one (i) : ∑ p ∈ (fin i).toFinset, ((ram f p : ℤ) - 1) = d - Nat.card (Cycles (σ i)) := by
    obtain ⟨B, -⟩ := lengths hγ hf h i
    have := (hf.degree (s i)).2
    rw [finsum_mem_eq_finite_toFinset_sum _ (fin i)] at this
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, this, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← ncard_eq_toFinset_card _ (fin i), Nat.card_congr B, Nat.card_coe_set_eq]
  rw [← Finset.sum_congr rfl fun i _ => one i, ← Finset.sum_biUnion]
  · refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    have := ram_pos hf.holo hn p
    have h : (ram f p : ℤ) - 1 ≠ 0 := hp
    obtain ⟨i, hi⟩ := hf.vals p (by omega)
    simp only [Finset.coe_biUnion, mem_iUnion]
    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), by simp [hi]⟩
  · intro i _ j _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    exact ne (hs (by simp at hi hj; exact hi.symm.trans hj))

end
end Arche.Lessons.RiemannSurfaces.MonodromyCycles
