import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.Ultrafilters
variable {X : Type*}

structure Proper (U : Set (Set X)) : Prop where
  full : univ ∈ U
  empty : ∅ ∉ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  up : ∀ A ∈ U, ∀ B, A ⊆ B → B ∈ U

def Ultra (U : Set (Set X)) := Proper U ∧ ∀ A, A ∈ U ∨ Aᶜ ∈ U

/-- top.compact.ultrafilter.proof (a). Generate, take a chain union and test maximality. -/
theorem extendFamily (F : Set (Set X))
    (fip : ∀ B ⊆ F, B.Finite → (⋂₀ B).Nonempty) : ∃ U, F ⊆ U ∧ Ultra U := by
  let G := {A : Set X | ∃ B ⊆ F, B.Finite ∧ ⋂₀ B ⊆ A}
  have gen : Proper G := by
    refine ⟨⟨∅,empty_subset _,finite_empty,subset_univ _⟩, ?_, ?_, ?_⟩
    · rintro ⟨B,hb,fb,be⟩
      exact (fip _ hb fb).ne_empty (subset_empty_iff.mp be)
    · rintro _ ⟨B,hb,fb,b⟩ _ ⟨C,hc,fc,c⟩
      exact ⟨B ∪ C,union_subset hb hc,fb.union fc,by rw [sInter_union]; exact inter_subset_inter b c⟩
    · rintro _ ⟨B,hb,fb,b⟩ _ h
      exact ⟨B,hb,fb,b.trans h⟩
  have chain : ∀ c ⊆ {U : Set (Set X) | Proper U}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ U ∈ {U | Proper U}, ∀ V ∈ c, V ⊆ U := by
    rintro c hc ch ⟨V,hv⟩
    refine ⟨⋃₀ c, ⟨⟨V,hv,(hc hv).full⟩, ?_, ?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    · rintro ⟨W,hw,e⟩
      exact (hc hw).empty e
    · rintro A ⟨W,hw,a⟩ B ⟨Z,hz,b⟩
      obtain ⟨P,hp,w,z⟩ := ch.directedOn W hw Z hz
      exact ⟨P,hp,(hc hp).inter _ (w a) _ (z b)⟩
    · rintro A ⟨W,hw,a⟩ B h
      exact ⟨W,hw,(hc hw).up A a B h⟩
  obtain ⟨U,gu,maxU⟩ := zorn_subset_nonempty _ chain G gen
  have p : Proper U := maxU.1
  refine ⟨U,fun A ha => gu ⟨{A},singleton_subset_iff.mpr ha,finite_singleton _,by simp⟩,p,?_⟩
  intro A
  by_cases meet : ∀ B ∈ U, (A ∩ B).Nonempty
  · left
    let V := {C : Set X | ∃ B ∈ U, A ∩ B ⊆ C}
    have pv : Proper V := by
      refine ⟨⟨_,p.full,subset_univ _⟩, ?_, ?_, ?_⟩
      · rintro ⟨B,b,e⟩
        exact (meet B b).ne_empty (subset_empty_iff.mp e)
      · rintro _ ⟨B,b,h⟩ _ ⟨C,c,k⟩
        exact ⟨_,p.inter _ b _ c,fun x hx =>
          ⟨h ⟨hx.1,hx.2.1⟩,k ⟨hx.1,hx.2.2⟩⟩⟩
      · rintro _ ⟨B,b,h⟩ _ k
        exact ⟨B,b,h.trans k⟩
    exact maxU.2 (y := V) pv (fun B b => ⟨B,b,inter_subset_right⟩) ⟨_,p.full,inter_subset_left⟩
  · right
    push Not at meet
    obtain ⟨B,b,h⟩ := meet
    exact p.up _ b _ fun x hx ax => by have : x ∈ A ∩ B := ⟨ax,hx⟩; rw [h] at this; exact this

variable [TopologicalSpace X]

def Limits (U : Set (Set X)) (x : X) := ∀ A : Set X, IsOpen A → x ∈ A → A ∈ U

/-- top.compact.ultrafilter.proof (b). Use finite covers and their complements. -/
theorem criterion : CompactSpace X ↔ ∀ U : Set (Set X), Ultra U → ∃ x, Limits U x := by
  classical
  constructor
  · intro _ U hu
    by_contra! h
    unfold Limits at h
    push Not at h
    choose V ho hv small using h
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho
      (fun x _ => mem_iUnion.mpr ⟨x,hv x⟩)
    have large (s : Finset X) : (⋂ i ∈ s, (V i)ᶜ) ∈ U := by
      induction s using Finset.induction_on with
      | empty => simpa using hu.1.full
      | insert i s _ ih =>
        rw [Finset.set_biInter_insert]
        exact hu.1.inter _ ((hu.2 _).resolve_left (small i)) _ ih
    apply hu.1.empty
    apply hu.1.up _ (large t)
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact (mem_iInter₂.mp hx i hi xi).elim
  · intro all
    apply isCompact_univ_iff.mp
    apply isCompact_iff_finite_subcover.mpr
    intro I V ho cover
    by_contra no
    let F := range fun i => (V i)ᶜ
    have fip (B : Set (Set X)) (hb : B ⊆ F) (fb : B.Finite) : (⋂₀ B).Nonempty := by
      choose i hi using fun b : B => hb b.property
      let _ := fb.fintype
      obtain ⟨x,_,hx⟩ := not_subset.mp (show ¬ univ ⊆ ⋃ j ∈ Finset.univ.image i, V j
        from fun c => no ⟨_,c⟩)
      refine ⟨x,mem_sInter.mpr fun A a => ?_⟩
      have e : (V (i ⟨A,a⟩))ᶜ = A := hi _
      rw [← e]
      exact fun ha => hx (mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ _),ha⟩)
    obtain ⟨U,fu,hu⟩ := extendFamily F fip
    obtain ⟨x,hx⟩ := all U hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover (mem_univ x))
    exact hu.1.empty (by simpa using hu.1.inter _ (hx _ (ho j) hj) _ (fu ⟨j,rfl⟩))

/-- top.compact.ultrafilter.proof. Parts (a) and (b) on independent carriers. -/
theorem ultrafilterTheorem (A : Type*) (Y : Type*) [TopologicalSpace Y] :
    (∀ F : Set (Set A), (∀ B ⊆ F, B.Finite → (⋂₀ B).Nonempty) →
      ∃ U, F ⊆ U ∧ Ultra U) ∧
    (CompactSpace Y ↔ ∀ U : Set (Set Y), Ultra U → ∃ y, Limits U y) :=
  ⟨extendFamily, criterion⟩
end Arche.Lessons.CompactSpaces.Ultrafilters
