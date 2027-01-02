import Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

namespace Arche.Lessons.Astra.SeriesChainConditions1.Endos

open Arche.Lessons.GroupSeries.Defs

variable {G : Type*} [Group G]

private def power (f : G →* G) (n : ℕ) : G →* G where
  toFun := f^[n]
  map_one' := Function.iterate_fixed (map_one f) n
  map_mul' x y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]

private theorem kernels (mx : MaxOn G Subgroup.Normal) (f : G →* G)
    (hs : Function.Surjective f) : Function.Injective f := by
  have inc : Monotone fun n => (power f n).ker := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change f^[n+1] x = 1
    rw [Function.iterate_succ_apply', show f^[n] x = 1 from hx, map_one]
  obtain ⟨n,h⟩ := mx _ (fun _ => inferInstance) inc
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := hs.iterate n x
  have hy : y ∈ (power f (n+1)).ker := by
    change f^[n+1] y = 1
    rw [Function.iterate_succ_apply',hx]
  rw [h _ n.le_succ] at hy
  exact hy

private theorem images (mn : MinOn G (fun _ => True)) (f : G →* G)
    (hi : Function.Injective f) : Function.Surjective f := by
  have dec : Antitone fun n => (power f n).range := by
    apply antitone_nat_of_succ_le
    rintro n _ ⟨y,rfl⟩
    exact ⟨f y,(Function.iterate_succ_apply f n y).symm⟩
  obtain ⟨n,h⟩ := mn _ (fun _ => trivial) dec
  intro x
  have hx : f^[n] x ∈ (power f n).range := ⟨x,rfl⟩
  rw [← h _ n.le_succ] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,hi.iterate n ((Function.iterate_succ_apply f n y).symm.trans hy)⟩

def HopfianResult (G : Type*) [Group G] :=
  (∀ f : G →* G, Function.Surjective f →
    Function.Injective f ∧ ∃ α : MulAut G, α.toMonoidHom = f) ∧
  (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ¬ Nonempty (G ≃* (G ⧸ N)))

private theorem assemble
    (h : ∀ f : G →* G, Function.Surjective f → Function.Injective f) : HopfianResult G := by
  refine ⟨fun f hs => ⟨h f hs, MulEquiv.ofBijective f ⟨h f hs,hs⟩,rfl⟩, ?_⟩
  rintro N _ hn ⟨e⟩
  let f := e.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  have hi := h f (e.symm.surjective.comp (QuotientGroup.mk'_surjective N))
  apply hn
  apply bot_unique
  intro x hx
  exact hi (congrArg e.symm (show QuotientGroup.mk' N x = QuotientGroup.mk' N 1 by
    rw [map_one]; exact (QuotientGroup.eq_one_iff x).mpr hx))

theorem powers (G : Type*) [Group G] :
    (MaxOn G Subgroup.Normal → HopfianResult G) ∧
    (MinOn G (fun _ => True) →
      (∀ f : G →* G, Function.Injective f →
        Function.Surjective f ∧ ∃ α : MulAut G, α.toMonoidHom = f) ∧
      (∀ H : Subgroup G, H ≠ ⊤ → ¬ Nonempty (G ≃* H))) := by
  refine ⟨fun mx => assemble (kernels mx), fun mn =>
    ⟨fun f hi => ⟨images mn f hi, MulEquiv.ofBijective f ⟨hi,images mn f hi⟩,rfl⟩, ?_⟩⟩
  rintro H hH ⟨e⟩
  have hs := images mn (H.subtype.comp e.toMonoidHom) (H.subtype_injective.comp e.injective)
  apply hH
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hs x
  exact (e y).property

open Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

theorem largest (mx : MaxOn G Subgroup.Normal) : HopfianResult G := by
  apply assemble
  intro f hf
  let S := {K : Subgroup G | ∃ _ : K.Normal, Nonempty ((G ⧸ K) ≃* G)}
  obtain ⟨K,⟨hK,⟨θ⟩⟩,maxK⟩ := exists_maximal_member mx (F := S) (fun _ h => h.choose)
    ⟨⊥, inferInstance, ⟨QuotientGroup.quotientBot⟩⟩
  let π := QuotientGroup.mk' K
  let q := f.comp (θ.toMonoidHom.comp π)
  have onto := θ.surjective.comp (QuotientGroup.mk'_surjective K)
  have hM : q.ker ∈ S := ⟨inferInstance,
    ⟨QuotientGroup.quotientKerEquivOfSurjective q (hf.comp onto)⟩⟩
  have eq : q.ker = K := by
    apply Eq.symm
    apply eq_of_le_of_not_lt _ (maxK q.ker hM)
    intro x hx
    change f (θ (π x)) = 1
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx, map_one, map_one]
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  obtain ⟨g,rfl⟩ := onto x
  have hg : g ∈ q.ker := hx
  rw [eq] at hg
  change θ (π g) = 1
  rw [show π g = 1 from (QuotientGroup.eq_one_iff g).mpr hg, map_one]

end Arche.Lessons.Astra.SeriesChainConditions1.Endos
