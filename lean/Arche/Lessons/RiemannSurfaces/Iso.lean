import Arche.Lessons.RiemannSurfaces.Degree

/-!
Isomorphisms of Riemann surfaces: bijective holomorphic maps. Their inverses are holomorphic, and
on compact surfaces they are the maps of degree `1`.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Iso
open Shared Functions Degree
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [T2Space X] [T2Space Y] [ConnectedSpace X] [ConnectedSpace Y] {f : X → Y}

/-- An isomorphism of Riemann surfaces. -/
def IsIso (f : X → Y) : Prop := Holo f ∧ Bijective f

lemma nonconstant (hf : Injective f) : ¬ ∃ q, ∀ x, f x = q := by
  rintro ⟨q, hq⟩
  obtain ⟨p⟩ : Nonempty X := inferInstance
  have := punctured p
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : ({p}ᶜ : Set X) ∈ 𝓝[≠] p)
  exact hx (hf ((hq x).trans (hq p).symm))

/-- An injective holomorphic map has no ramification. -/
lemma ram_injective (hf : Holo f) (hi : Injective f) (p : X) : ram f p = 1 := by
  have hn := nonconstant hi
  obtain ⟨c, hc, hq, c0⟩ := centred (f p)
  obtain ⟨u, r, hr, h, -, tu⟩ := powerAt hf hn hc hq c0 univ_mem
  have := punctured p
  obtain ⟨x, hx, ne⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
    (u.open_source.mem_nhds h.2.2.1)) (self_mem_nhdsWithin : ({p}ᶜ : Set X) ∈ 𝓝[≠] p))
  have k := h.2.2.2.2.2.2 x hx
  have small : ‖c (f x)‖ < r ^ ram f p := by
    have : u x ∈ ball 0 r := tu ▸ u.map_source hx
    rw [k.2, norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp this) (norm_nonneg _) (ram_pos hf hn p).ne'
  have := (localCount h hf (ram_pos hf hn p) hr tu k.1 small).2
  have s : u.source ∩ f ⁻¹' {f x} = {x} := by
    ext y
    exact ⟨fun hy => hi hy.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
  rw [s, finsum_mem_singleton, h.other hf (ram_pos hf hn p).ne' hx ne] at this
  exact this.symm

/-- The inverse of an isomorphism is holomorphic. -/
lemma inverse (h : IsIso f) : IsIso (Equiv.ofBijective f h.2).symm := by
  refine ⟨fun y => ?_, Equiv.bijective _⟩
  obtain ⟨hf, hb⟩ := h
  obtain ⟨p, rfl⟩ := hb.2 y
  have hn := nonconstant hb.1
  obtain ⟨c, hc, hq, c0⟩ := centred (f p)
  obtain ⟨u, r, hr, ⟨hu, -, pu, -, u0, -, k⟩, -, tu⟩ := powerAt hf hn hc hq c0 univ_mem
  have m : c (f p) ∈ u.target := by rw [tu, c0]; exact mem_ball_self hr
  have a : HoloAt (fun y => u.symm (c y)) (f p) :=
    ContMDiffAt.comp (f p) (contMDiffAt_symm_of_mem_maximalAtlas hu m)
      (contMDiffAt_of_mem_maximalAtlas hc hq)
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hq,
    c.continuousAt hq (u.open_target.mem_nhds m)] with y hy hm
  have hm : c y ∈ u.target := hm
  rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
  obtain ⟨h1, h2⟩ := k _ (u.map_target hm)
  rw [ram_injective hf hb.1, pow_one, u.right_inv hm] at h2
  exact c.injOn hy h1 h2.symm

lemma IsIso.comp {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] {g : Y → Z}
    (hg : Holo g ∧ Bijective g) (hf : IsIso f) : Holo (g ∘ f) ∧ Bijective (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- An isomorphism has the degree `1`. -/
lemma degree_one (h : IsIso f) : IsDegree f 1 := by
  intro q
  obtain ⟨p, rfl⟩ := h.2.2 q
  have : f ⁻¹' {f p} = {p} := by
    ext y; exact ⟨fun hy => h.2.1 hy, by rintro rfl; rfl⟩
  rw [this]
  exact ⟨finite_singleton p, by rw [finsum_mem_singleton, ram_injective h.1 h.2.1]⟩

/-- A nonconstant map of degree `1` is bijective. -/
lemma of_degree_one (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hd : IsDegree f 1) : IsIso f := by
  refine ⟨hf, fun x y e => ?_, fun q => ?_⟩
  · classical
    by_contra ne
    obtain ⟨fi, hs⟩ := hd (f y)
    rw [finsum_mem_eq_finite_toFinset_sum _ fi] at hs
    have sub : ({x, y} : Finset X) ⊆ fi.toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa using e
      · rw [Finset.mem_singleton.mp hz]; simp
    have := Finset.sum_le_sum_of_subset (f := ram f) sub
    rw [hs, Finset.sum_pair ne] at this
    have := ram_pos hf hn x
    have := ram_pos hf hn y
    omega
  · by_contra he
    have : f ⁻¹' {q} = ∅ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h => he ⟨x, h⟩
    have h := (hd q).2
    rw [this, finsum_mem_empty] at h
    exact zero_ne_one h

/-- The degree is determined by the map. -/
lemma degree_unique {d d' : ℕ} (h : IsDegree f d) (h' : IsDegree f d') : d = d' := by
  obtain ⟨q⟩ : Nonempty Y := inferInstance
  exact (h q).2.symm.trans (h' q).2

end Arche.Lessons.RiemannSurfaces.Iso
