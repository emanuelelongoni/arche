import Mathlib

namespace Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Chain
open Cardinal Subgroup
universe u
variable (G : Type u) [Group G]

def properUnions : Prop :=
  ∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C →
    (∀ H ∈ C, H ≠ ⊤) → sSup C ≠ ⊤

theorem criterion : Group.FG G ↔ properUnions G := by
  classical
  constructor
  · intro h C ne hc hp eq
    obtain ⟨_, S, _, gen⟩ := Group.fg_iff'.mp h
    have cover (T : Finset G) : ∃ H ∈ C, (T : Set G) ⊆ H := by
      induction T using Finset.induction_on with
      | empty => obtain ⟨H,hH⟩ := ne; exact ⟨H,hH,by simp⟩
      | @insert x T _ ih =>
        obtain ⟨H,hH,hT⟩ := ih
        have hx : x ∈ sSup C := by rw [eq]; trivial
        obtain ⟨J,hJ,hx⟩ := (mem_sSup_of_directedOn ne hc.directedOn).mp hx
        obtain ⟨K,hK,hle,hje⟩ := hc.directedOn H hH J hJ
        refine ⟨K,hK,?_⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset (hje hx) (fun _ hy => hle (hT hy))
    obtain ⟨H,hH,hs⟩ := cover S
    exact hp H hH (top_unique (gen ▸ (Subgroup.closure_le _).mpr hs))
  · intro hc
    by_contra h
    let D : Set Cardinal.{u} := {κ | ∃ X : Set G, closure X = ⊤ ∧ #X = κ}
    have hd : D.Nonempty := ⟨_,Set.univ,by simp,rfl⟩
    obtain ⟨X,hX,hmin⟩ := wellFounded_lt.min_mem D hd
    have : Infinite X := by
      by_contra! hf
      exact h (Group.fg_iff.mpr ⟨X,hX,hf⟩)
    obtain ⟨ordX, wfX, hOrd⟩ := exists_ord_eq_type_lt X
    let H := fun x : X => closure (Subtype.val '' Set.Iic x : Set G)
    have mono : Monotone H := fun _ _ le =>
      Subgroup.closure_mono (Set.image_mono (Set.Iic_subset_Iic.mpr le))
    apply hc (Set.range H) (Set.range_nonempty _) mono.isChain_range
    · rintro _ ⟨x,rfl⟩ hx
      have hlt : #(Subtype.val '' Set.Iic x : Set G) < #X :=
        mk_image_le.trans_lt (mk_Iic_lt x hOrd (aleph0_le_mk X))
      rw [hmin] at hlt
      exact wellFounded_lt.not_lt_min D ⟨_,hx,rfl⟩ hlt
    · apply top_unique
      rw [← hX, Subgroup.closure_le]
      intro x hx
      let i : X := ⟨x,hx⟩
      exact (show H i ≤ sSup (Set.range H) from le_sSup (Set.mem_range_self i))
        (subset_closure ⟨i,le_rfl,rfl⟩)

theorem certificate :
    (∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C →
      (↑(sSup C : Subgroup G) : Set G) = ⋃ H ∈ C, (H : Set G)) ∧
    (Group.FG G ↔ properUnions G) ∧
    (Group.FG G → ∀ K : Subgroup G, K ≠ ⊤ → ∃ M, K ≤ M ∧ IsCoatom M) ∧
    (Group.FG G → Nontrivial G → ∃ M : Subgroup G, IsCoatom M) := by
  have extend (h : Group.FG G) (K : Subgroup G) (hk : K ≠ ⊤) :
      ∃ M, K ≤ M ∧ IsCoatom M := by
    have hbound : ∀ c ⊆ {H : Subgroup G | H ≠ ⊤}, IsChain (· ≤ ·) c →
        ∀ y ∈ c, ∃ ub ∈ {H : Subgroup G | H ≠ ⊤}, ∀ z ∈ c, z ≤ ub :=
      fun c sub hc y hy => ⟨sSup c,(criterion G).mp h c ⟨y,hy⟩ hc (fun _ ha => sub ha),
        fun _ hz => le_sSup hz⟩
    obtain ⟨M,hle,hm,hmax⟩ := zorn_le_nonempty₀ _ hbound K hk
    exact ⟨M, hle, hm, fun _ gt => by_contra fun hn => gt.not_ge (hmax hn gt.le)⟩
  refine ⟨?_, criterion G, extend, ?_⟩
  · intro C ne hc
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, mem_sSup_of_directedOn ne hc.directedOn,
      exists_prop]
  · intro h hn
    obtain ⟨M,_,hm⟩ := extend h ⊥ bot_ne_top
    exact ⟨M,hm⟩

end Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Chain
