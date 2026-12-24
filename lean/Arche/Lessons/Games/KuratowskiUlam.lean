import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Tactic

namespace Arche.Lessons.Games.KuratowskiUlam
open Set TopologicalSpace
open scoped symmDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The slice `A_x`. -/
def slice (A : Set (X × Y)) (x : X) : Set Y := {y | (x,y) ∈ A}

/-- Step 1. The slices of a closed nowhere dense set are nowhere dense outside a meagre set. -/
lemma step1 [SecondCountableTopology Y] {F : Set (X × Y)} (cl : IsClosed F)
    (nd : IsNowhereDense F) : ∃ M : Set X, IsMeagre M ∧ ∀ x ∉ M, IsNowhereDense (slice F x) := by
  obtain ⟨B,hB,no,base⟩ := exists_countable_basis Y
  let G := fun V : Set Y => {x : X | ∃ y ∈ V, (x,y) ∉ F}
  have op (V) (hV : V ∈ B) : IsOpen (G V) := by
    have e : G V = Prod.fst '' (Fᶜ ∩ Prod.snd ⁻¹' V) := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        exact ⟨(x,y),⟨h,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨h,hy⟩,rfl⟩
        exact ⟨y,hy,h⟩
    rw [e]
    exact isOpenMap_fst _ (cl.isOpen_compl.inter ((base.isOpen hV).preimage continuous_snd))
  have dense (V) (hV : V ∈ B) : Dense (G V) := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨x,hx⟩
    have ne : V.Nonempty := ne_empty_iff_nonempty.mp fun e => no (e ▸ hV)
    obtain ⟨y,hy⟩ := ne
    by_contra empty
    have sub : U ×ˢ V ⊆ F := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      by_contra h
      exact empty ⟨a,ha,b,hb,h⟩
    have h := interior_maximal sub (hU.prod (base.isOpen hV)) (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)
    rw [cl.isNowhereDense_iff.mp nd] at h
    exact h
  refine ⟨⋃ V ∈ B, (G V)ᶜ,isMeagre_biUnion hB fun V hV => ?_,fun x hx => ?_⟩
  · exact (isClosed_isNowhereDense_iff_compl.mpr (by
      rw [compl_compl]; exact ⟨op V hV,dense V hV⟩)).2.isMeagre
  · have cs : IsClosed (slice F x) := cl.preimage (by fun_prop : Continuous fun y : Y => (x,y))
    rw [cs.isNowhereDense_iff,eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨V,hV,hyV,sub⟩ := base.isOpen_iff.mp isOpen_interior y hy
    apply hx
    refine mem_biUnion hV ?_
    rintro ⟨b,hb,h⟩
    exact h (show b ∈ slice F x from interior_subset (sub hb))

/-- Step 2. The slices of a meagre set are meagre outside a meagre set. -/
lemma step2 [SecondCountableTopology Y] {A : Set (X × Y)} (hA : IsMeagre A) :
    ∃ M : Set X, IsMeagre M ∧ ∀ x ∉ M, IsMeagre (slice A x) := by
  obtain ⟨S,nd,hc,cov⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hA
  have h (F : S) := step1 isClosed_closure (nd F.val F.property).closure
  choose M hM slices using h
  have := hc.to_subtype
  refine ⟨⋃ F, M F,isMeagre_iUnion hM,fun x hx => ?_⟩
  refine (isMeagre_iUnion fun F : S => (slices F x fun h => hx (mem_iUnion.mpr ⟨F,h⟩)).isMeagre).mono
    fun y hy => ?_
  obtain ⟨F,hF,h⟩ := cov hy
  exact mem_iUnion.mpr ⟨⟨F,hF⟩,subset_closure h⟩

/-- If `U` or `V` is meagre, `U × V` is meagre. -/
lemma rectangle {U : Set X} {V : Set Y} (h : IsMeagre U ∨ IsMeagre V) : IsMeagre (U ×ˢ V) := by
  rcases h with h|h
  · exact (h.preimage_of_isOpenMap continuous_fst isOpenMap_fst).mono fun p hp => hp.1
  · exact (h.preimage_of_isOpenMap continuous_snd isOpenMap_snd).mono fun p hp => hp.2

/-- Step 3. If `A` is not meagre, the set of the `x` with `A_x` not meagre is not meagre. -/
lemma step3 [SecondCountableTopology X] [SecondCountableTopology Y] {A O : Set (X × Y)}
    (hO : IsOpen O) (hM : IsMeagre (A ∆ O)) (hA : ¬ IsMeagre A) :
    ¬ IsMeagre {x | ¬ IsMeagre (slice A x)} := by
  have big : ¬ IsMeagre O := fun h => hA ((h.union hM).mono fun p hp => by
    by_cases q : p ∈ O
    · exact .inl q
    · exact .inr (.inl ⟨hp,q⟩))
  obtain ⟨B,hB,-,bx⟩ := exists_countable_basis X
  obtain ⟨C,hC,-,by'⟩ := exists_countable_basis Y
  let R := {r ∈ B ×ˢ C | r.1 ×ˢ r.2 ⊆ O}
  have cov : O ⊆ ⋃ r ∈ R, r.1 ×ˢ r.2 := by
    intro p hp
    obtain ⟨_,⟨U,hU,V,hV,rfl⟩,hr,sub⟩ := (bx.prod by').isOpen_iff.mp hO p hp
    exact mem_biUnion (show (U,V) ∈ R from ⟨⟨hU,hV⟩,sub⟩) hr
  obtain ⟨⟨U,V⟩,⟨-,sub⟩,fat⟩ := exists_of_not_isMeagre_biUnion
    ((hB.prod hC).mono (sep_subset _ _)) fun h => big (h.mono cov)
  have hU : ¬ IsMeagre U := fun h => fat (rectangle (.inl h))
  have hV : ¬ IsMeagre V := fun h => fat (rectangle (.inr h))
  obtain ⟨M,mM,slices⟩ := step2 hM
  refine fun h => hU ((h.union mM).mono fun x hx => ?_)
  by_cases m : x ∈ M
  · exact .inr m
  refine .inl fun small => hV ((small.union (slices x m)).mono fun y hy => ?_)
  by_cases a : (x,y) ∈ A
  · exact .inl a
  · exact .inr (.inr ⟨sub ⟨hx,hy⟩,a⟩)

/-- `logic.games.kuratowski-ulam.proof`. -/
theorem kuratowskiUlam (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] (A : Set (X × Y))
    (hA : ∃ O, IsOpen O ∧ IsMeagre (A ∆ O)) :
    IsMeagre A ↔ IsMeagre {x : X | ¬ IsMeagre {y : Y | (x,y) ∈ A}} := by
  constructor
  · intro h
    obtain ⟨M,hM,slices⟩ := step2 h
    exact hM.mono fun x hx => by_contra fun m => hx (slices x m)
  · obtain ⟨O,hO,hM⟩ := hA
    exact fun h => by_contra fun k => step3 hO hM k h

end Arche.Lessons.Games.KuratowskiUlam
