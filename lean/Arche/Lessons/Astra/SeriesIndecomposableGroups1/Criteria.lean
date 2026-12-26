import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Homomorphisms.SimpleGroups

namespace Arche.Lessons.Astra.SeriesIndecomposableGroups1.Criteria

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- Pull the simple quotient of K back along the projection with kernel H. -/
lemma maximal [Finite G] (d : IsDirectProduct H K) (hk : K ≠ ⊥) :
    ∃ L : Subgroup G, MaximalNormal L ∧ H ≤ L ∧ ¬ K ≤ L := by
  have := K.nontrivial_iff_ne_bot.mpr hk
  obtain ⟨_,_,s,m⟩ := d
  have full : (H : Set G) * (K : Set G) = Set.univ := by
    rw [← Subgroup.mul_normal,s,Subgroup.coe_top]
  let p := projectionOntoSecondFactor H K m full
  have e (k : K) : p k = k := by
    simpa [p] using projectionOntoSecondFactorOnProduct H K m full 1 k
  obtain ⟨M,_,hm⟩ := Arche.Lessons.Homomorphisms.SimpleGroups.existsMaximalNormalByLargestOrder (⊥ : Subgroup K) bot_ne_top
  have := hm.1
  let q := (QuotientGroup.mk' M).comp p
  have onto : Function.Surjective q := fun x => by
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective M x
    exact ⟨k,by rw [show q k = QuotientGroup.mk' M (p k) from rfl, e]⟩
  refine ⟨q.ker,(Arche.Lessons.Homomorphisms.SimpleGroups.maximalNormalIffSimpleQuotient _).mpr
    (Arche.Lessons.Homomorphisms.SimpleGroups.simpleByNormalsOfIso (firstIsoOntoTarget q onto) ((Arche.Lessons.Homomorphisms.SimpleGroups.maximalNormalIffSimpleQuotient M).mp hm)),?_,?_⟩
  · intro x hx
    have h : p x = 1 := MonoidHom.mem_ker.mp (by
      change x ∈ (projectionOntoSecondFactor H K m full).ker
      rwa [projectionOntoSecondFactorKernel])
    exact MonoidHom.mem_ker.mpr (by simp [q,h])
  · intro h
    apply hm.2.1
    apply top_unique
    intro k _
    have t : QuotientGroup.mk' M (p k) = 1 := MonoidHom.mem_ker.mp (h k.property)
    rw [e] at t
    exact (QuotientGroup.eq_one_iff _).mp t

def Least (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → M ≤ L

lemma uniq {M : Subgroup G} (h : Least M) : MinimalNormal M ∧ ∀ L, MinimalNormal L → L = M := by
  refine ⟨⟨h.1,h.2.1,fun L n i => or_iff_not_imp_left.mpr fun b =>
    le_antisymm i (h.2.2 L n b)⟩,fun L l => ?_⟩
  exact ((l.2.2 M h.1 (h.2.2 L l.1 l.2.1)).resolve_left h.2.1).symm

lemma meets [Nontrivial G] (h : ∀ H K : Subgroup G, H.Normal → K.Normal →
    H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) : Indecomposable G := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨H,K,a,b,d⟩
  exact h H K d.1 d.2.1 a b d.2.2.2

theorem certificate (G : Type*) [Group G] [Nontrivial G] :
    ((∀ H K : Subgroup G, H.Normal → K.Normal → H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) →
      Indecomposable G) ∧
    (∀ M : Subgroup G, Least M → Indecomposable G ∧ MinimalNormal M ∧
      ∀ L, MinimalNormal L → L = M) ∧
    (Finite G → ((∃ M : Subgroup G, Least M) ↔ ∃! M : Subgroup G, MinimalNormal M)) ∧
    (Finite G → (∃! M : Subgroup G, MaximalNormal M) → Indecomposable G) ∧
    (Finite G → (∃! M : Subgroup G, MaximalNormal M) →
      ∀ H K : Subgroup G, H.Normal → K.Normal → H ≠ ⊤ → K ≠ ⊤ → H ⊔ K ≠ ⊤) := by
  refine ⟨meets,fun M h => ⟨meets ?_,uniq h⟩,?_,?_,?_⟩
  · intro H K a b u v e
    exact h.2.1 (bot_unique ((le_inf (h.2.2 H a u) (h.2.2 K b v)).trans e.le))
  · intro fin
    constructor
    · rintro ⟨M,h⟩
      exact ⟨M,(uniq h).1,(uniq h).2⟩
    · rintro ⟨M,h,u⟩
      refine ⟨M,h.1,h.2.1,?_⟩
      intro L n b
      obtain ⟨N,i,t⟩ := (Set.toFinite {N : Subgroup G | N.Normal ∧ N ≠ ⊥}).exists_le_minimal
        (show L ∈ _ from ⟨n,b⟩)
      have mn : MinimalNormal N := ⟨t.prop.1,t.prop.2,fun X nx ix =>
        or_iff_not_imp_left.mpr fun bx => le_antisymm ix (t.le_of_le ⟨nx,bx⟩ ix)⟩
      rwa [u N mn] at i
  · rintro fin ⟨M,_,u⟩
    refine ⟨inferInstance,?_⟩
    rintro ⟨H,K,a,b,d⟩
    obtain ⟨X,hx,i,_⟩ := maximal d b
    have rev : IsDirectProduct K H := ⟨d.2.1,d.1,(sup_comm _ _).trans d.2.2.1,
      (inf_comm _ _).trans d.2.2.2⟩
    obtain ⟨Y,hy,_,j⟩ := maximal rev a
    exact j (((u X hx).trans (u Y hy).symm) ▸ i)
  · rintro fin ⟨M,hm,u⟩ H K hn kn h k eq
    obtain ⟨X,i,hx⟩ := Arche.Lessons.Homomorphisms.SimpleGroups.existsMaximalNormalByLargestOrder H h
    obtain ⟨Y,j,hy⟩ := Arche.Lessons.Homomorphisms.SimpleGroups.existsMaximalNormalByLargestOrder K k
    rw [u X hx] at i
    rw [u Y hy] at j
    exact hm.2.1 (top_unique (eq.ge.trans (sup_le i j)))

end Arche.Lessons.Astra.SeriesIndecomposableGroups1.Criteria
