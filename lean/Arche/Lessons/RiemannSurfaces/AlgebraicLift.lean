import Arche.Lessons.RiemannSurfaces.AlgebraicModel

/-! A map from a surface without a finite set to the curve `F(x, y) = 0` extends to a holomorphic
map to the compact Riemann surface of `F`. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicLift
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicModel
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

variable {Z X : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z] [TopologicalSpace X] [T2Space X]
  [CompactSpace X]

/-- If a map is continuous on small punctured discs around `t₀` and has only finitely many
possible limits at `t₀`, then it has a limit: the image of a small punctured disc is connected,
so it stays near one of them. -/
lemma limit {g : Z → X} {t₀ : Z} (hg : ∀ᶠ t in 𝓝[≠] t₀, ContinuousAt g t) {T : Set X}
    (hT : T.Finite) (cl : ∀ p, MapClusterPt p (𝓝[≠] t₀) g → p ∈ T) :
    ∃ a ∈ T, Tendsto g (𝓝[≠] t₀) (𝓝 a) := by
  have := punctured t₀
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map g (𝓝[≠] t₀))
  refine ⟨a, cl a ha, fun U₀ hU₀ => ?_⟩
  obtain ⟨U₁, W, oU₁, oW, aU₁, PW, dis⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := a)) (hT.sdiff (t := {a})).isCompact (by simp)
  let U := U₁ ∩ interior U₀
  have oU : IsOpen U := oU₁.inter isOpen_interior
  have aU : a ∈ U := ⟨aU₁ rfl, mem_interior_iff_mem_nhds.mpr hU₀⟩
  have ev : ∀ᶠ t in 𝓝[≠] t₀, g t ∈ U ∪ W := by
    by_contra hn
    obtain ⟨b, hb2, hb⟩ := (oU.union oW).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently
      (not_eventually.mp hn)
    by_cases e : b = a
    · exact hb2 (.inl (e ▸ aU))
    · exact hb2 (.inr (PW ⟨cl b hb, e⟩))
  obtain ⟨N, hN, sN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ev.and hg)
  obtain ⟨M, hM, sM, cM⟩ := PuncturesUnique.punctured_nhd t₀ hN
  have pre := cM.image g fun t ht => (sN ⟨sM ht.1, ht.2⟩).2.continuousWithinAt
  have sub : g '' (M \ {t₀}) ⊆ U ∪ W := by
    rintro _ ⟨e, he, rfl⟩
    exact (sN ⟨sM he.1, he.2⟩).1
  have M' : M \ {t₀} ∈ 𝓝[≠] t₀ := inter_mem (mem_nhdsWithin_of_mem_nhds hM) self_mem_nhdsWithin
  have meets : (g '' (M \ {t₀}) ∩ U).Nonempty := by
    rw [inter_comm]
    exact clusterPt_iff_nonempty.mp ha (oU.mem_nhds aU) (image_mem_map M')
  have := pre.subset_left_of_subset_union oU oW (dis.mono_left inter_subset_left) sub meets
  exact mem_map.mpr (mem_of_superset M' fun e he =>
    (interior_subset (s := U₀) (this ⟨e, he, rfl⟩).2 : g e ∈ U₀))

variable [T2Space Z] [ConnectedSpace Z] [CompactSpace Z] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {F : ℂ[X][X]} {x y : X → OnePoint ℂ}

theorem lift (M : Model F x y) (nx : ¬ ∃ q, ∀ p, x p = q) {U V : Z → OnePoint ℂ} (hU : Holo U)
    (hV : Holo V) (nU : ¬ ∃ q, ∀ t, U t = q) {S : Set Z} (hS : S.Finite)
    (h : ∀ t ∉ S, U t ≠ OnePoint.infty ∧ V t ≠ OnePoint.infty ∧
      F.evalEval (toC (U t)) (toC (V t)) = 0) :
    ∃ φ : Z → X, Holo φ ∧ (¬ ∃ q, ∀ t, φ t = q) ∧ x ∘ φ = U ∧ y ∘ φ = V := by
  obtain ⟨A, B, fA, fB, fin, bij⟩ := M.bij
  -- the points of `Z` where the map to `X` is not given by the bijection
  let S' : Set Z := S ∪ (⋃ q ∈ x '' A, U ⁻¹' {q}) ∪ ⋃ b ∈ Prod.fst '' B, U ⁻¹' {(b : OnePoint ℂ)}
  have fS' : S'.Finite := (hS.union ((fA.image _).biUnion fun q _ => fibre hU nU q)).union
    ((fB.image _).biUnion fun b _ => fibre hU nU _)
  have ex (t) (ht : t ∉ S') : ∃ p, x p = U t ∧ y p = V t ∧ ∀ p', x p' = U t → y p' = V t → p' = p := by
    simp only [S', mem_union, not_or, mem_iUnion, not_exists] at ht
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    obtain ⟨a, b, c⟩ := h t h1
    have mem : ((toC (U t), toC (V t)) : ℂ × ℂ) ∈ {c : ℂ × ℂ | F.evalEval c.1 c.2 = 0} \ B :=
      ⟨c, fun hB => h3 (toC (U t)) ⟨_, hB, rfl⟩ (coe_toC a).symm⟩
    obtain ⟨p, hp, e⟩ := bij.surjOn mem
    have e1 : toC (x p) = toC (U t) := congrArg Prod.fst e
    have e2 : toC (y p) = toC (V t) := congrArg Prod.snd e
    have e1 : x p = U t := by rw [← coe_toC (fin p hp).1, e1, coe_toC a]
    have e2 : y p = V t := by rw [← coe_toC (fin p hp).2, e2, coe_toC b]
    refine ⟨p, e1, e2, fun p' h1 h2' => ?_⟩
    have hp' : p' ∉ A := fun hA => h2 (x p') ⟨p', hA, rfl⟩ h1.symm
    exact bij.injOn hp' hp (Prod.ext (congrArg toC (h1.trans e1.symm)) (congrArg toC (h2'.trans e2.symm)))
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  choose! g g1 g2 g3 using ex
  -- limit points lie on the curve
  have lies (t : Z) (L : Filter Z) (hL : L ≤ 𝓝 t) (hL' : ∀ᶠ t in L, t ∉ S') (p : X)
      (hp : MapClusterPt p L g) : x p = U t ∧ y p = V t := by
    have aux {f : X → OnePoint ℂ} {W : Z → OnePoint ℂ} (hf : Continuous f) (hW : Continuous W)
        (e : ∀ t ∉ S', f (g t) = W t) : f p = W t := by
      have c1 : MapClusterPt (f p) L (f ∘ g) := hp.continuousAt_comp hf.continuousAt
      have c2 : Tendsto (f ∘ g) L (𝓝 (W t)) :=
        (hW.continuousAt.tendsto.mono_left hL).congr' (hL'.mono fun t ht => (e t ht).symm)
      exact eq_of_nhds_neBot (c1.clusterPt.mono c2).neBot
    exact ⟨aux M.hx.continuous hU.continuous g1, aux M.hy.continuous hV.continuous g2⟩
  have near (t : Z) (ht : t ∉ S') : ∀ᶠ t in 𝓝 t, t ∉ S' := fS'.isClosed.isOpen_compl.mem_nhds ht
  have cg (t) (ht : t ∉ S') : ContinuousAt g t := by
    refine le_nhds_of_unique_clusterPt fun p hp => ?_
    obtain ⟨a, b⟩ := lies t _ le_rfl (near t ht) p hp
    exact g3 t ht p a b
  have lim (t : Z) : ∃ a, Tendsto g (𝓝[≠] t) (𝓝 a) := by
    have o : ∀ᶠ t in 𝓝[≠] t, t ∉ S' := off_finite fS' t
    obtain ⟨a, -, ha⟩ := limit (o.mono cg) (fibre M.hx nx (U t))
      fun p hp => (lies t _ nhdsWithin_le_nhds o p hp).1
    exact ⟨a, ha⟩
  choose φ hφ using lim
  have comm (t) : x (φ t) = U t ∧ y (φ t) = V t := by
    have := punctured t
    exact lies t _ nhdsWithin_le_nhds (off_finite fS' t) _ (hφ t).mapClusterPt
  have eφ (t) (ht : t ∉ S') : φ t = g t := g3 t ht _ (comm t).1 (comm t).2
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => by
    refine continuousAt_iff_punctured_nhds.mpr ((hφ t).congr' ?_)
    exact (off_finite fS' t).mono fun t ht => (eφ t ht).symm
  have ex : x ∘ φ = U := funext fun t => (comm t).1
  refine ⟨φ, PuncturesChart.holo_of_comp cφ M.hx (ex ▸ hU) fun t => ?_, ?_, ex,
    funext fun t => (comm t).2⟩
  · filter_upwards [eventually_ne hU nU t (U t)] with s hs
    rwa [(comm s).1, (comm t).1]
  · rintro ⟨q, hq⟩
    exact nU ⟨x q, fun t => by rw [← (comm t).1, hq]⟩

end
end Arche.Lessons.RiemannSurfaces.AlgebraicLift
