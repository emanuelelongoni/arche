import Arche.Lessons.RiemannSurfaces.PuncturesSheets
import Arche.Lessons.RiemannSurfaces.PuncturesUnique
import Arche.Lessons.RiemannSurfaces.PuncturesGlue

/-! The surface with the missing points, step 2 of `geo.riemann-surfaces.punctures.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.PuncturesSurface
noncomputable section
open Set Topology Metric Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesDisc Arche.Lessons.RiemannSurfaces.PuncturesChart
  Arche.Lessons.RiemannSurfaces.PuncturesSheets Arche.Lessons.RiemannSurfaces.PuncturesGlue
  Arche.Lessons.RiemannSurfaces.PuncturesUnique
open scoped Manifold ContDiff unitInterval
set_option linter.unusedSectionVars false

variable {Y E : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace E] {S : Set Y}
  {p : E → ↥Sᶜ} {c : Y → OpenPartialHomeomorph Y ℂ}

/-- The missing points: one for each component over each of the discs. -/
abbrev Missing (p : E → ↥Sᶜ) (c : Y → OpenPartialHomeomorph Y ℂ) :=
  Σ s : S, ZerothHomotopy (Above p (c s))

/-- For each component a power map onto it, as found in step 1. -/
structure Pieces (p : E → ↥Sᶜ) (hc : ∀ s ∈ S, IsDisc S s (c s)) where
  n : Missing p c → ℕ
  pos : ∀ j, n j ≠ 0
  F : ∀ j : Missing p c, C(DS, Above p (c j.1))
  comp : ∀ j, down (hc j.1 j.1.2) j.1.2 p ∘ F j = pw (n j) (pos j)
  emb : ∀ j, IsOpenEmbedding (F j)
  image : ∀ j a, a ∈ range (F j) ↔ (⟦a⟧ : ZerothHomotopy _) = j.2

lemma exists_pieces (hp : IsCoveringMap p) (fin : ∀ y, Finite (p ⁻¹' {y}))
    (hc : ∀ s ∈ S, IsDisc S s (c s)) : Nonempty (Pieces p hc) := by
  have h (j : Missing p c) := piece (down_cov (hc j.1 j.1.2) hp j.1.2)
    (down_fin (hc j.1 j.1.2) j.1.2 fin) j.2.out
  choose n hn F hF emb rg using h
  refine ⟨⟨n, hn, F, hF, emb, fun j a => ?_⟩⟩
  rw [rg]
  constructor
  · intro h
    rw [← Quotient.out_eq j.2]
    exact Quotient.sound h.symm
  · intro h
    rw [← Quotient.out_eq j.2] at h
    exact (Quotient.exact h).symm

variable {hc : ∀ s ∈ S, IsDisc S s (c s)} (D : Pieces p hc)

namespace Pieces

/-- The punctured disc in `E` that belongs to a missing point. -/
def G (j : Missing p c) (u : DS) : E := (D.F j u).1

/-- The space with the missing points. -/
abbrev X := Glue D.G

/-- The map to the surface below. -/
def f : D.X → Y := Sum.elim (fun e => (p e).1) (fun j => j.1.1)

lemma f_old (e : E) : D.f (old e) = p e := rfl
lemma f_new (j : Missing p c) : D.f (new j) = j.1.1 := rfl

lemma f_disc (j : Missing p c) (z : Disc) : D.f (disc D.G j z) = (c j.1).symm (z.1 ^ D.n j) := by
  rcases disc_cases z with h | ⟨u, rfl⟩
  · rw [disc_zero j z h, f_new, h, zero_pow (D.pos j), ← (hc j.1 j.1.2).zero,
      (c j.1).left_inv (hc j.1 j.1.2).mem]
  · rw [disc_inc, f_old, G, ← pt_down (hc j.1 j.1.2) j.1.2 (D.F j u)]
    have := congrFun (D.comp j) u
    simp only [Function.comp] at this
    rw [this]; rfl

lemma pow_tgt (j : Missing p c) (z : Disc) : z.1 ^ D.n j ∈ (c j.1).target := by
  rw [(hc j.1 j.1.2).target, mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) z.2 (D.pos j)

lemma coord_disc (j : Missing p c) (z : Disc) :
    D.f (disc D.G j z) ∈ (c j.1).source ∧ c j.1 (D.f (disc D.G j z)) = z.1 ^ D.n j := by
  rw [f_disc]
  exact ⟨(c j.1).map_target (D.pow_tgt j z), (c j.1).right_inv (D.pow_tgt j z)⟩

variable (hp : IsCoveringMap p)

include hp in
lemma continuous_f : Continuous D.f := by
  refine continuous_glue (continuous_subtypeVal.comp hp.continuous) fun j => ?_
  have : D.f ∘ disc D.G j = fun z => (c j.1).symm (z.1 ^ D.n j) := funext (D.f_disc j)
  rw [this]
  exact (c j.1).continuousOn_symm.comp_continuous (by fun_prop) (D.pow_tgt j)

lemma f_mem (x : D.X) : D.f x ∈ S ↔ ∃ j, x = new j := by
  rcases x with e | j
  · exact ⟨fun h => absurd h (p e).2, fun ⟨j, h⟩ => absurd h (old_ne_new e j)⟩
  · exact ⟨fun _ => ⟨j, rfl⟩, fun _ => j.1.2⟩

section Closed
variable (hS : IsClosed S)

include hp hS in
lemma above_open (s : S) : IsOpen {e : E | (p e).1 ∈ (c s).source} :=
  (c s).open_source.preimage (continuous_subtypeVal.comp hp.continuous)

include hp hS in
lemma G_emb (j : Missing p c) : IsOpenEmbedding (D.G j) :=
  (above_open hp hS j.1).isOpenEmbedding_subtypeVal.comp (D.emb j)

lemma G_disjoint (j k : Missing p c) (ne : j ≠ k) (h : j.1.1 = k.1.1) :
    Disjoint (range (D.G j)) (range (D.G k)) := by
  obtain ⟨s, C⟩ := j
  obtain ⟨t, C'⟩ := k
  obtain rfl : s = t := Subtype.ext h
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, e⟩
  have h1 := (D.image ⟨s, C⟩ _).mp ⟨u, rfl⟩
  have h2 := (D.image ⟨s, C'⟩ _).mp ⟨v, rfl⟩
  have e' : D.F ⟨s, C'⟩ v = D.F ⟨s, C⟩ u := Subtype.ext e
  rw [e'] at h2
  exact ne (by rw [show C = C' from h1.symm.trans h2])

include hp hS in
lemma t2 [T2Space Y] [T2Space E] : T2Space D.X :=
  PuncturesGlue.t2 (D.G_emb hp hS) (D.continuous_f hp)
    (fun e j h => (p e).2 (by rw [← D.f_old, h]; exact j.1.2)) (D.G_disjoint)

instance : Nonempty Disc := ⟨⟨0, by simp⟩⟩

/-- The disc as an open part of the plane. -/
def val : OpenPartialHomeomorph Disc ℂ :=
  (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Disc → ℂ)

lemma val_source : val.source = univ := rfl
lemma val_apply (z : Disc) : val z = z.1 := rfl

/-- The chart at a missing point. -/
def chartNew (j : Missing p c) : OpenPartialHomeomorph D.X ℂ :=
  ((disc_emb (D.G_emb hp hS) j).toOpenPartialHomeomorph _).symm.trans val

lemma chartNew_source (j : Missing p c) : (D.chartNew hp hS j).source = range (disc D.G j) := by
  simp [chartNew, val_source]

lemma chartNew_disc (j : Missing p c) (z : Disc) : D.chartNew hp hS j (disc D.G j z) = z.1 := by
  have := ((disc_emb (D.G_emb hp hS) j).toOpenPartialHomeomorph _).left_inv (x := z) (by simp)
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  simp [chartNew, this, val_apply]

lemma pow_new (j : Missing p c) :
    Pow D.f (new j) (D.n j) (D.chartNew hp hS j) (c j.1) := by
  have h0 : new j = disc D.G j ⟨0, by simp⟩ := (disc_zero _ _ rfl).symm
  refine ⟨D.pos j, (hc j.1 j.1.2).chart, ?_, ?_, ?_, ?_⟩
  · rw [chartNew_source, h0]; exact ⟨_, rfl⟩
  · rw [h0, chartNew_disc]
  · intro y hy
    rw [chartNew_source] at hy
    obtain ⟨z, rfl⟩ := hy
    exact (D.coord_disc j z).1
  · intro y hy
    rw [chartNew_source] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [chartNew_disc]
    exact (D.coord_disc j z).2

include hp hS in
lemma pow_old [IsManifold 𝓘(ℂ) ω Y] (e : E) :
    ∃ ψ c', Pow D.f (old e) 1 ψ c' := by
  obtain ⟨h, he, hh⟩ := hp.isLocalHomeomorph e
  obtain ⟨c', hc', m, c0⟩ := centred (p e).1
  have : Nonempty E := ⟨e⟩
  have : Nonempty ↥Sᶜ := ⟨p e⟩
  let i := (old_emb (D.G_emb hp hS)).toOpenPartialHomeomorph (old : E → D.X)
  let k := (hS.isOpen_compl.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
    (Subtype.val : ↥Sᶜ → Y)
  have li (e : E) : i.symm (old e) = e := i.left_inv (x := e) (by simp [i])
  refine ⟨i.symm.trans (h.trans (k.trans c')), c', one_ne_zero, hc', ?_, ?_, ?_, ?_⟩
  · simp [li, he, ← hh, k, m, i]
  · simp [li, ← hh, k, c0]
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
    obtain ⟨⟨e', rfl⟩, hy⟩ : y ∈ range (old : E → D.X) ∧ _ := by simpa [i] using hy
    simp [← hh, k] at hy
    have h2 : (p (i.symm (old e'))).1 ∈ c'.source := hy.2
    rwa [li] at h2
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
    obtain ⟨⟨e', rfl⟩, hy⟩ : y ∈ range (old : E → D.X) ∧ _ := by simpa [i] using hy
    simp [li, ← hh, k, f_old]
end Closed

include D in
/-- Every point over a disc can be joined to a given fibre. -/
lemma exists_fibre (j : Missing p c) (b : DS) :
    ∃ e : p ⁻¹' {pt (hc j.1 j.1.2) j.1.2 b},
      (⟦(fib (hc j.1 j.1.2) j.1.2 b e).1⟧ : ZerothHomotopy (Above p (c j.1))) = j.2 := by
  obtain ⟨u, hu⟩ := pw_surj (D.n j) (D.pos j) b
  have h : down (hc j.1 j.1.2) j.1.2 p (D.F j u) = b := (congrFun (D.comp j) u).trans hu
  refine ⟨(fib (hc j.1 j.1.2) j.1.2 b).symm ⟨D.F j u, h⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (D.image j _).mp ⟨u, rfl⟩

include D in
lemma finite_missing (hS : S.Finite) (fin : ∀ y, Finite (p ⁻¹' {y})) : Finite (Missing p c) := by
  have := hS.to_subtype
  have (s : S) : Finite (ZerothHomotopy (Above p (c s))) := by
    obtain ⟨b⟩ : Nonempty DS := inferInstance
    have := fin (pt (hc s s.2) s.2 b)
    refine Finite.of_surjective
      (fun e : p ⁻¹' {pt (hc s s.2) s.2 b} => (⟦(fib (hc s s.2) s.2 b e).1⟧ : ZerothHomotopy _)) ?_
    intro C
    exact exists_fibre D ⟨s, C⟩ b
  infer_instance

include hp in
lemma compact [T2Space Y] [CompactSpace Y] (hS : S.Finite) (fin : ∀ y, Finite (p ⁻¹' {y})) :
    CompactSpace D.X := by
  have := D.finite_missing hS fin
  have := hS.to_subtype
  have : LocallyCompactSpace ↥Sᶜ := hS.isClosed.isOpen_compl.locallyCompactSpace
  let V : Set Y := ⋃ s : S, (c s).source ∩ (c s) ⁻¹' ball 0 (1 / 2)
  have oV : IsOpen V := isOpen_iUnion fun s => (c s).isOpen_inter_preimage isOpen_ball
  have SV : S ⊆ V := fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, (hc s hs).mem, by
    simp [(hc s hs).zero]⟩
  have cK : IsCompact (Subtype.val ⁻¹' Vᶜ : Set ↥Sᶜ) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr (compl_subset_compl.mpr SV)]
    exact oV.isClosed_compl.isCompact
  refine PuncturesGlue.compact (D.G_emb hp hS.isClosed) (compact_preimage hp fin cK)
    (fun j => {z : ℂ | ‖z‖ ^ D.n j ≤ 1 / 2}) (fun j => ?_) (fun j z hz => ?_) (fun j => ?_)
    fun e => ?_
  · refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    have := one_le_pow₀ (n := D.n j) (not_le.mp h).le
    have hz' : ‖z‖ ^ D.n j ≤ 1 / 2 := hz
    linarith
  · by_contra h
    have := one_le_pow₀ (n := D.n j) (not_lt.mp h)
    have hz' : ‖z‖ ^ D.n j ≤ 1 / 2 := hz
    linarith
  · change ‖(0 : ℂ)‖ ^ D.n j ≤ 1 / 2
    rw [norm_zero, zero_pow (D.pos j)]; norm_num
  · by_cases h : (p e).1 ∈ V
    · right
      obtain ⟨s, h1, h2⟩ := mem_iUnion.mp h
      let a : Above p (c s) := ⟨e, h1⟩
      obtain ⟨u, hu⟩ := (D.image ⟨s, ⟦a⟧⟩ a).mpr rfl
      refine ⟨⟨s, ⟦a⟧⟩, u, congrArg Subtype.val hu, ?_⟩
      have h3 := congrArg Subtype.val (congrFun (D.comp ⟨s, ⟦a⟧⟩) u)
      simp only [Function.comp, hu] at h3
      have h4 : ‖c s (p e).1‖ < 1 / 2 := by simpa using h2
      change ‖u.1‖ ^ _ ≤ 1 / 2
      rw [← norm_pow]
      exact ((congrArg norm h3).symm.trans_lt h4).le
    · exact .inl h

lemma cofinite (hS : S.Finite) (fin : ∀ y, Finite (p ⁻¹' {y})) :
    (range (old : E → D.X))ᶜ.Finite := by
  have := D.finite_missing hS fin
  refine (finite_range (new : Missing p c → D.X)).subset ?_
  rintro (e | j) h
  · exact absurd ⟨e, rfl⟩ h
  · exact ⟨j, rfl⟩

end Pieces
end
end Arche.Lessons.RiemannSurfaces.PuncturesSurface
