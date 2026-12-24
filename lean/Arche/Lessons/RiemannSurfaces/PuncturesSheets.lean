import Arche.Lessons.RiemannSurfaces.PuncturesDisc
import Arche.Lessons.RiemannSurfaces.PuncturesChart

/-! The part of a covering over a punctured disc of the surface below, used in
`geo.riemann-surfaces.punctures.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.PuncturesSheets
noncomputable section
set_option linter.unusedSectionVars false
open Set Topology Metric FundamentalGroup Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesDisc Arche.Lessons.RiemannSurfaces.PuncturesChart
open scoped Manifold ContDiff unitInterval

variable {Y E : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace E] {S : Set Y}

/-- The chart `c` maps a neighbourhood of `s` onto the unit disc, and `s` goes to `0` and is
the only point of `S` in it. -/
structure IsDisc (S : Set Y) (s : Y) (c : OpenPartialHomeomorph Y ℂ) : Prop where
  chart : c ∈ Charts Y
  mem : s ∈ c.source
  zero : c s = 0
  target : c.target = ball 0 1
  only : ∀ y ∈ c.source, y ∈ S → y = s

lemma exists_disc [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] (hS : S.Finite) (s : Y) :
    ∃ c, IsDisc S s c := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := unit_chart s
    ((hS.sdiff (t := {s})).isClosed.isOpen_compl.mem_nhds (x := s) (by simp))
  exact ⟨c, h1, h2, h3, h4, fun y hy hs => by_contra fun ne => h5 hy ⟨hs, ne⟩⟩

variable {s : Y} {c : OpenPartialHomeomorph Y ℂ} (hc : IsDisc S s c)

/-- The point of the surface with the coordinate `u`. -/
def pt (_ : s ∈ S) (u : DS) : ↥Sᶜ := ⟨c.symm u, fun h => u.2.1 (by
  have ht : u.1 ∈ c.target := by rw [hc.target]; simpa using u.2.2
  rw [← c.right_inv ht, hc.only _ (c.map_target ht) h, hc.zero])⟩

include hc in
lemma tgt (u : DS) : u.1 ∈ c.target := by rw [hc.target]; simpa using u.2.2

lemma pt_mem (hs : s ∈ S) (u : DS) : (pt hc hs u).1 ∈ c.source := c.map_target (tgt hc u)

lemma pt_coord (hs : s ∈ S) (u : DS) : c (pt hc hs u).1 = u := c.right_inv (tgt hc u)

/-- The coordinate of a point of the disc different from `s`. -/
def coord (hs : s ∈ S) (y : ↥Sᶜ) (hy : y.1 ∈ c.source) : DS :=
  ⟨c y, fun h => y.2 (c.injOn hy hc.mem (h.trans hc.zero.symm) ▸ hs), by
    simpa [hc.target] using c.map_source hy⟩

lemma pt_of_coord (hs : s ∈ S) (y : ↥Sᶜ) (hy : y.1 ∈ c.source) :
    pt hc hs (coord hc hs y hy) = y := Subtype.ext (c.left_inv hy)

lemma continuous_pt (hs : s ∈ S) : Continuous (pt hc hs) := by
  refine Continuous.subtype_mk ?_ _
  exact c.continuousOn_symm.comp_continuous continuous_subtypeVal fun u => tgt hc u

/-- The punctured disc of the surface is the punctured disc of the plane. -/
def homeo (hs : s ∈ S) : {y : ↥Sᶜ | y.1 ∈ c.source} ≃ₜ DS where
  toFun y := coord hc hs y.1 y.2
  invFun u := ⟨pt hc hs u, pt_mem hc hs u⟩
  left_inv y := Subtype.ext (pt_of_coord hc hs y.1 y.2)
  right_inv u := Subtype.ext (pt_coord hc hs u)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact c.continuousOn.comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal) fun y => y.2
  continuous_invFun := (continuous_pt hc hs).subtype_mk _

/-- The part of `E` over the disc. -/
abbrev Above (p : E → ↥Sᶜ) (c : OpenPartialHomeomorph Y ℂ) := {e : E // (p e).1 ∈ c.source}

/-- The covering of the punctured disc. -/
def down (hs : s ∈ S) (p : E → ↥Sᶜ) (a : Above p c) : DS := coord hc hs (p a.1) a.2

variable {p : E → ↥Sᶜ} (hp : IsCoveringMap p) (hs : s ∈ S)

include hp in
lemma down_cov : IsCoveringMap (down hc hs p) :=
  (hp.restrictPreimage {y : ↥Sᶜ | y.1 ∈ c.source}).homeomorph_comp (homeo hc hs)

lemma pt_down (a : Above p c) : pt hc hs (down hc hs p a) = p a.1 := pt_of_coord hc hs _ _

/-- The fibre over a point of the disc. -/
def fib (b : DS) : p ⁻¹' {pt hc hs b} ≃ down hc hs p ⁻¹' {b} where
  toFun e := ⟨⟨e.1, by rw [show p e.1 = _ from e.2]; exact pt_mem hc hs b⟩, by
    apply Subtype.ext
    change c (p e.1).1 = b
    rw [show p e.1 = _ from e.2, pt_coord]⟩
  invFun a := ⟨a.1.1, by
    have := pt_down hc hs a.1
    rw [show down hc hs p a.1 = b from a.2] at this
    exact this.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma down_fin (fin : ∀ y, Finite (p ⁻¹' {y})) (b : DS) : Finite (down hc hs p ⁻¹' {b}) :=
  Finite.of_equiv _ (fib hc hs b)

/-- The loop around `s` through the point with the coordinate `b`. -/
def small (b : DS) : Path (pt hc hs b) (pt hc hs b) := (loop b).map (continuous_pt hc hs)

/-- The small loop acts on the fibre in `E` as the loop of the plane acts above the disc. -/
lemma small_acts (b : DS) (e : p ⁻¹' {pt hc hs b}) :
    fib hc hs b (hp.monodromyPerm _ (fromPath (.mk (small hc hs b))) e) =
      (down_cov hc hp hs).monodromyPerm b (gam b) (fib hc hs b e) := by
  let a := fib hc hs b e
  have h0 : loop b 0 = down hc hs p a := (loop b).source.trans a.2.symm
  let Γ := (down_cov hc hp hs).liftPath (loop b).toContinuousMap a h0
  have l : down hc hs p ∘ Γ = loop b := (down_cov hc hp hs).liftPath_lifts _ _ _
  have z : Γ 0 = a := (down_cov hc hp hs).liftPath_zero _ _ _
  have := hp.monodromy_eq_apply_one (γ := small hc hs b) (e := e)
    (Γ := ⟨fun t => (Γ t).1, by fun_prop⟩) (by
      ext t
      have := congrArg (pt hc hs) (congrFun l t)
      simp only [Function.comp, pt_down] at this
      simp [small, this]) (by simp [z, a, fib])
  exact Subtype.ext (Subtype.ext this)

lemma same_iff (b : DS) (e e' : p ⁻¹' {pt hc hs b}) :
    (hp.monodromyPerm _ (fromPath (.mk (small hc hs b)))).SameCycle e e' ↔
      Joined (fib hc hs b e).1 (fib hc hs b e').1 := by
  rw [joined_iff (down_cov hc hp hs)]
  have : (down_cov hc hp hs).monodromyPerm b (gam b) = (fib hc hs b).permCongr
      (hp.monodromyPerm _ (fromPath (.mk (small hc hs b)))) := by
    ext1 a
    rw [Equiv.permCongr_apply, small_acts, Equiv.apply_symm_apply]
  rw [this]
  have pw (k : ℤ) (T : Equiv.Perm (p ⁻¹' {pt hc hs b})) :
      (fib hc hs b).permCongr T ^ k = (fib hc hs b).permCongr (T ^ k) :=
    (map_zpow (fib (p := p) hc hs b).permCongrHom T k).symm
  refine exists_congr fun k => ?_
  rw [pw, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

include hp in
/-- The preimage of a compact set under a finite covering is compact. -/
lemma compact_preimage [T2Space Y] [LocallyCompactSpace ↥Sᶜ] (fin : ∀ y, Finite (p ⁻¹' {y}))
    {K : Set ↥Sᶜ} (hK : IsCompact K) : IsCompact (p ⁻¹' K) := by
  suffices ∃ L, p ⁻¹' K ⊆ L ∧ IsCompact L by
    obtain ⟨L, h, hL⟩ := this
    exact hL.of_isClosed_subset (hK.isClosed.preimage hp.continuous) h
  refine hK.induction_on (p := fun K => ∃ L, p ⁻¹' K ⊆ L ∧ IsCompact L)
    ⟨∅, by simp, isCompact_empty⟩ (fun K K' h ⟨L, a, b⟩ => ⟨L, (preimage_mono h).trans a, b⟩)
    (fun K K' ⟨L, a, b⟩ ⟨L', a', b'⟩ => ⟨L ∪ L', by
      rw [preimage_union]; exact union_subset_union a a', b.union b'⟩) fun y _ => ?_
  obtain ⟨hd, U, hy, oU, oV, H, hH⟩ := hp y
  obtain ⟨C, hC, sC, cC⟩ := local_compact_nhds (oU.mem_nhds hy)
  have := fin y
  have cC' : IsCompact (Subtype.val ⁻¹' C : Set U) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr sC]
    exact cC
  refine ⟨C, mem_nhdsWithin_of_mem_nhds hC, _, ?_,
    (((cC'.prod isCompact_univ).image H.symm.continuous).image continuous_subtypeVal)⟩
  intro e he
  have hu : e ∈ p ⁻¹' U := sC he
  refine ⟨⟨e, hu⟩, ⟨H ⟨e, hu⟩, ⟨?_, trivial⟩, H.symm_apply_apply _⟩, rfl⟩
  change ((H ⟨e, hu⟩).1 : ↥Sᶜ) ∈ C
  rw [hH]; exact he

end
end Arche.Lessons.RiemannSurfaces.PuncturesSheets
